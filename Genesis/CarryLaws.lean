import Genesis.Core.Substrate

-- Released under MIT + No Capture License (MITNC-1.1) as described in the file LICENSE.

/-! An exact positive-pedestal sector for the reduced twelve-rail update.
A pair has two signs and two identical copies. No assertion of lossless
evolution off the encoded sector, or of how the pedestal is prepared. -/
noncomputable section
namespace Genesis.CarryLaws
open Genesis.Core.Substrate

def τ : ℝ := 1/2^20
def U : ℝ := (10-16/11-10*τ)/36
def R : ℝ := U/2 + 5*τ/2
def load (u r l k : ℝ) := 16/11 + 18*u + 4*r + 8*(l+k)
def base (u r : ℝ) := 8*u + 4*r

theorem fixed : load U R U U = 10 ∧ base U R = 10*(U+τ) ∧
    1/10 < U ∧ 0 < R ∧ R < U ∧ 2*U < 1 := by
  norm_num [load,base,U,R,τ]

theorem old_fails :
    let u := (10-16/11)/34
    let r := u/2 + 5*τ/2
    10 < load u r u u := by norm_num [load,τ]

def xout (a b : ℝ) := (3*a-4*b)/5
def yout (a b : ℝ) := (4*a+3*b)/5

theorem local_square (a b : ℝ) :
    xout a b ^ 2 + yout a b ^ 2 = a^2+b^2 := by unfold xout yout; ring

variable {I : Type} [Fintype I]
abbrev Wave (I : Type) := (I → ℝ) × (I → ℝ)
def energy (z : Wave I) := ∑ i, (z.1 i ^ 2 + z.2 i ^ 2)
def transport (l k : Equiv.Perm I) (z : Wave I) : Wave I :=
  (fun i => xout (z.1 (l i)) (z.2 (k i)), fun i => yout (z.1 (l i)) (z.2 (k i)))

theorem conserved (l k : Equiv.Perm I) (z : Wave I) :
    energy (transport l k z) = energy z := by
  unfold energy transport
  simp only [local_square,Finset.sum_add_distrib]
  rw [Equiv.sum_comp l (fun i => z.1 i ^ 2),Equiv.sum_comp k (fun i => z.2 i ^ 2)]

theorem small (z : Wave I) (h : energy z ≤ 1/100) (i : I) :
    |z.1 i| ≤ 1/10 ∧ |z.2 i| ≤ 1/10 := by
  have e : z.1 i ^ 2 + z.2 i ^ 2 ≤ energy z :=
    Finset.single_le_sum (f := fun j => z.1 j ^ 2 + z.2 j ^ 2)
      (fun j _ => by positivity) (Finset.mem_univ i)
  constructor <;> apply abs_le.mpr <;> constructor <;>
    nlinarith [sq_nonneg (z.1 i),sq_nonneg (z.2 i)]

abbrev Rails (I : Type) := I → Fin 3 → Bool → Bool → ℝ
def rail (u v : ℝ) (s : Bool) := if s then u+v else u-v
def coordinates (r x y : ℝ) : Fin 3 → ℝ := ![r,x,y]
def encode (z : Wave I) : Rails I := fun i j s _ => rail U (coordinates R (z.1 i) (z.2 i) j) s
def center (w : Rails I) (i : I) := (w i 0 true false + w i 0 false false)/2
def delta (w : Rails I) (i : I) (j : Fin 3) := (w i j true false - w i j false false)/2

def step (l k : Equiv.Perm I) (w : Rails I) : Rails I := fun i j s _ =>
  let u := center w i
  let r := delta w i 0
  let a := delta w (l i) 1
  let b := delta w (k i) 2
  let v := coordinates (10*r) (6*a-8*b) (8*a+6*b) j
  shrinkTau τ (rail (base u r) v s / load u r (center w (l i)) (center w (k i)))

omit [Fintype I] in
theorem decode (z : Wave I) (i : I) :
    center (encode z) i = U ∧ delta (encode z) i 0 = R ∧
    delta (encode z) i 1 = z.1 i ∧ delta (encode z) i 2 = z.2 i := by
  simp [center,encode,rail,delta,coordinates]

theorem guard (z : Wave I) (h : energy z ≤ 1/100) (i : I) (j : Fin 3) :
    |coordinates R (z.1 i) (z.2 i) j| < U := by
  obtain ⟨_,_,m,a,b,_⟩ := fixed
  fin_cases j
  · exact (abs_of_pos a).trans_lt b
  · exact (small z h i).1.trans_lt m
  · exact (small z h i).2.trans_lt m

theorem active (v : ℝ) (h : |v| < U) (s : Bool) :
    τ < rail (base U R) (10*v) s / load U R U U ∧
    shrinkTau τ (rail (base U R) (10*v) s / load U R U U) = rail U v s := by
  rw [fixed.1,fixed.2.1]
  have a := abs_lt.mp h
  have b : τ < rail (10*(U+τ)) (10*v) s / 10 := by cases s <;> simp [rail] <;> linarith
  exact ⟨b,by rw [shrinkTau,if_pos b]; cases s <;> simp [rail] <;> ring⟩

theorem intertwine (l k : Equiv.Perm I) (z : Wave I) (h : energy z ≤ 1/100) :
    step l k (encode z) = encode (transport l k z) := by
  funext i j s t
  have p := active _ (guard (transport l k z) (by rw [conserved]; exact h) i j) s
  simp only [step,(decode z i).1,(decode z i).2.1,(decode z (l i)).1,
    (decode z (k i)).1,(decode z (l i)).2.2.1,(decode z (k i)).2.2.2]
  have eq (a b : ℝ) : coordinates (10*R) (6*a-8*b) (8*a+6*b) j =
      10*coordinates R (xout a b) (yout a b) j := by
    fin_cases j <;> simp [coordinates,xout,yout] <;> ring
  rw [eq]
  exact p.2

theorem forever (l k : Equiv.Perm I) (z : Wave I) (h : energy z ≤ 1/100) (t : ℕ) :
    (step l k)^[t] (encode z) = encode ((transport l k)^[t] z) ∧
    energy ((transport l k)^[t] z) = energy z := by
  induction t with
  | zero => exact ⟨rfl,rfl⟩
  | succ t ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih.1,conserved]
    exact ⟨intertwine _ _ _ (ih.2.trans_le h),ih.2⟩


theorem soft (x t : ℝ) (hx : 0 ≤ x) :
    x/(1+x)-t^2 ≤ (1-t)^2*x := by
  have eq : (1-t)^2*x - (x/(1+x)-t^2) = ((1-t)*x-t)^2/(1+x) := by
    have a : 0 < 1+x := by linarith
    field_simp
    ring
  exact sub_nonneg.mp (eq.symm ▸ (show 0 ≤ ((1-t)*x-t)^2/(1+x) by positivity))

/-- Zero-centered normalized signal with unsigned load at least its
magnitude. This is a scalar bound relative to the unsaturated signal. -/
theorem centered (s d t : ℝ) (hd : |s| ≤ d) (ht : 0 ≤ t) :
    |shrinkTau t (s/(1+d))| ≤ (1-Real.sqrt t)^2*|s| := by
  have h := soft |s| (Real.sqrt t) (abs_nonneg _)
  rw [Real.sq_sqrt ht] at h
  have dp : 0 < 1+d := by linarith [abs_nonneg s]
  have k : |s/(1+d)| ≤ |s|/(1+|s|) := by
    rw [abs_div,abs_of_pos dp]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by linarith)
  have b := abs_le.mp k
  unfold shrinkTau
  split_ifs
  · rw [abs_of_pos (by linarith : 0 < s/(1+d)-t)]
    linarith
  · rw [abs_of_neg (by linarith : s/(1+d)+t < 0)]
    linarith
  · rw [abs_zero]
    positivity

theorem centered_energy (l k : Equiv.Perm I) (z : Wave I) (d : Wave I)
    (t : ℝ) (ht : 0 ≤ t)
    (hx : ∀ i, |(transport l k z).1 i| ≤ d.1 i)
    (hy : ∀ i, |(transport l k z).2 i| ≤ d.2 i) :
    energy (I := I) (fun i => shrinkTau t ((transport l k z).1 i/(1+d.1 i)),
      fun i => shrinkTau t ((transport l k z).2 i/(1+d.2 i))) ≤
      (1-Real.sqrt t)^4 * energy z := by
  conv_rhs => rw [← conserved l k z]
  unfold energy
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have q (a b : ℝ) (h : |a| ≤ b) :
      shrinkTau t (a/(1+b)) ^ 2 ≤ (1-Real.sqrt t)^4*a^2 := by
    have u := pow_le_pow_left₀ (abs_nonneg _) (centered _ _ _ h ht) 2
    rw [sq_abs,mul_pow,sq_abs,← pow_mul] at u
    exact u
  rw [mul_add]
  exact add_le_add (q _ _ (hx i)) (q _ _ (hy i))

end Genesis.CarryLaws
