import Genesis.SourceLaws

-- Released under MIT + No Capture License (MITNC-1.1) as described in the file LICENSE.

/-! Virial identities on occupied, unwrapped links. -/
noncomputable section
namespace Genesis.VirialLaws
open Genesis.CarryLaws Genesis.CurrentLaws
variable {I : Type} [Fintype I] (s : Equiv.Perm I) (z : Wave I) (f : I → ℝ)

def px (i : I) := -(time s z).1 i * (grad s z).1 i
def py (i : I) := -(time s z).2 i * (grad s z).2 i
def B := ∑ i, f i * (px s z i + py s z i)
def M2 := moment s z (fun i => f i^2)

omit [Fintype I] in
theorem momentum_balance (i : I) :
    px s (walk s z) i+py s (walk s z) i=px s z (s.symm i)+py s z (s i) := by
  unfold px py
  rw [commute_time,commute_grad]
  simp only [walk,transport,xout,yout]
  ring

def Chart := (∀ i, hx s z i≠0 → f (s i)=f i+1) ∧ (∀ i, hy s z i≠0 → f (s.symm i)=f i-1)

theorem weighted (x y g : I → ℝ)
    (r : ∀ i, x i≠0 → f (s i)=f i+1) (l : ∀ i, y i≠0 → f (s.symm i)=f i-1)
    (F : ℝ → ℝ) (h : ∀ i, g i=x (s.symm i)+y (s i)) :
    ∑ i, F (f i)*g i = ∑ i, (F (f i+1)*x i+F (f i-1)*y i) := by
  have a := Equiv.sum_comp s (fun i => F (f i)*x (s.symm i))
  have b := Equiv.sum_comp s.symm (fun i => F (f i)*y (s i))
  simp only [Equiv.symm_apply_apply,Equiv.apply_symm_apply] at a b
  simp_rw [h,mul_add]
  rw [Finset.sum_add_distrib,← a,← b,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases m : x i=0 <;> by_cases n : y i=0 <;> simp [m,n,r i,l i]

theorem advance_B (ch : Chart s z f) : B s (walk s z) f=B s z f+K s z := by
  have a (i : I) (p : px s z i≠0) : f (s i)=f i+1 := by
    apply ch.1
    intro e
    unfold hx at e
    apply p
    unfold px
    rw [show (time s z).1 i=0 by nlinarith [sq_nonneg ((grad s z).1 i),sq_nonneg (z.1 i)]]
    ring
  have b (i : I) (p : py s z i≠0) : f (s.symm i)=f i-1 := by
    apply ch.2
    intro e
    unfold hy at e
    apply p
    unfold py
    rw [show (time s z).2 i=0 by nlinarith [sq_nonneg ((grad s z).2 i),sq_nonneg (z.2 i)]]
    ring
  unfold B K
  have m := weighted s f _ _ _ a b (fun x => x) (momentum_balance s z)
  refine m.trans ?_
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold stress px py
  ring

theorem correction (ch : Chart s z f) :
    ∑ i, f i*(hx s z i-hy s z i)=B s z f - 8/25 * energy z := by
  have a (i : I) (p : z.1 i^2≠0) : f (s i)=f i+1 := by
    apply ch.1
    intro e
    unfold hx at e
    exact p (by nlinarith [sq_nonneg ((grad s z).1 i),sq_nonneg ((time s z).1 i)])
  have b (i : I) (p : z.2 i^2≠0) : f (s.symm i)=f i-1 := by
    apply ch.2
    intro e
    unfold hy at e
    exact p (by nlinarith [sq_nonneg ((grad s z).2 i),sq_nonneg ((time s z).2 i)])
  have m := weighted s f (fun i => z.1 i^2) (fun i => -(z.2 i^2))
    (fun i => z.1 (s.symm i)^2 + -(z.2 (s i)^2)) a
    (fun i h => b i (neg_ne_zero.mp h)) (fun x => x) (fun i => rfl)
  have h (i : I) :
      f i*(hx s z i-hy s z i) + 8/25*(f i*(z.1 (s.symm i)^2 + -(z.2 (s i)^2))) =
      f i*(px s z i+py s z i)+8/25*(f i*(z.1 i^2-z.2 i^2)) := by
    simp only [px,py,hx,hy,time]
    ring
  have t := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => h i)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,m] at t
  unfold B energy

  linarith only [t,show ∑ i, (f i*(px s z i+py s z i)+8/25*(f i*(z.1 i^2-z.2 i^2))) =
    (∑ i, f i*(px s z i+py s z i))-8/25*(∑ i, (z.1 i^2+z.2 i^2))+
      8/25*(∑ i, ((f i+1)*z.1 i^2+(f i-1)* -(z.2 i^2))) by
        rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring]

theorem advance_M2 (ch : Chart s z f) :
    M2 s (walk s z) f=M2 s z f+2*B s z f+K s z := by
  have m := weighted s f _ _ _ ch.1 ch.2 (fun x => x^2) (balance s z)
  have a : M2 s (walk s z) f=M2 s z f+
      2*(∑ i, f i*(hx s z i-hy s z i))+E s z := by
    unfold M2 moment
    rw [← total,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply m.trans
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [correction s z f ch] at a
  linarith only [a,integrated s z]

theorem gap :
    9/25*E s z^2-P s z^2 = (E s z*K s z-P s z^2)+16/25*E s z*(energy z-E s z) := by
  linear_combination E s z * integrated s z

theorem law (n : ℕ) (ch : ∀ t < n, Chart s ((walk s)^[t] z) f) :
    let u := (walk s)^[n] z
    E s u=E s z ∧ P s u=P s z ∧ K s u=K s z ∧
      moment s u f=moment s z f+n*P s z ∧ B s u f=B s z f+n*K s z ∧
      M2 s u f=M2 s z f+2*n*B s z f+(n:ℝ)^2*K s z := by
  induction n with
  | zero => simp
  | succ n ih =>
    specialize ih (fun t h => ch t (by omega))
    let u := (walk s)^[n] z
    have k : K s (walk s u)=K s u := by
      rw [stress_energy,stress_energy,commute_grad,walk,conserved]
    have p : Chart s u f := ch n (by omega)
    rw [Function.iterate_succ_apply']
    change E s (walk s u) = _ ∧ _
    refine ⟨(invariant s u).1.trans ih.1,(invariant s u).2.trans ih.2.1,
      k.trans ih.2.2.1,?_,?_,?_⟩
    · rw [advance s u f p.1 p.2,ih.2.2.2.1,ih.2.1,Nat.cast_succ]; ring
    · rw [advance_B s u f p,ih.2.2.2.2.1,ih.2.2.1,Nat.cast_succ]; ring
    · rw [advance_M2 s u f p,ih.2.2.2.2.2,ih.2.2.2.2.1,ih.2.2.1,Nat.cast_succ]; ring

theorem variance (n : ℕ) (ch : ∀ t < n, Chart s ((walk s)^[t] z) f) :
    let u := (walk s)^[n] z
    E s u*M2 s u f-moment s u f^2 =
      E s z*M2 s z f-moment s z f^2 +
      2*n*(E s z*B s z f-P s z*moment s z f) +
      (n:ℝ)^2*(E s z*K s z-P s z^2) := by
  obtain ⟨a,_,_,b,_,c⟩ := law s z f n ch
  dsimp only
  rw [a,b,c]; ring

def remainder (i : I) :=
  (P s z*(time s z).1 i+E s z*(grad s z).1 i)^2+
  (P s z*(time s z).2 i+E s z*(grad s z).2 i)^2

theorem residual :
    ∑ i, remainder s z i=E s z*(E s z*K s z-P s z^2) := by
  have e (i : I) : remainder s z i =
      P s z^2*((time s z).1 i^2+(time s z).2 i^2)+
      E s z^2*((grad s z).1 i^2+(grad s z).2 i^2)+
      2*P s z*E s z*((time s z).1 i*(grad s z).1 i+(time s z).2 i*(grad s z).2 i) := by
    unfold remainder
    ring
  simp_rw [e]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    ← Finset.mul_sum,stress_energy]
  unfold E P energy dot
  ring

theorem strict (i : I) (alive : z.1 i≠0 ∨ z.2 i≠0)
    (vac : z.1 (s (s i))=0 ∧ z.2 (s (s i))=0) :
    0 < E s z*K s z-P s z^2 := by
  have h : z.1 i^2+z.2 i^2 ≤ energy z :=
    Finset.single_le_sum (f := fun j => z.1 j^2+z.2 j^2)
      (fun _ _ => by positivity) (Finset.mem_univ i)
  have he : 0 < E s z := by
    have a := split_energy s z
    have b := energy_pos (grad s z)
    rcases alive with k|k <;> nlinarith [sq_pos_of_ne_zero k,sq_nonneg (z.1 i),sq_nonneg (z.2 i)]
  have hp := abs_lt.mp ((speed s z).trans_lt (show 3/5*E s z < E s z by linarith))
  refine lt_of_le_of_ne (gram s z).2 ?_
  intro g
  have m : remainder s z (s i) ≤ ∑ j, remainder s z j :=
    Finset.single_le_sum (f := remainder s z)
      (fun _ _ => by unfold remainder; positivity) (Finset.mem_univ _)
  rw [residual,← g,mul_zero] at m
  simp only [remainder,time,grad,vac.1,vac.2,Equiv.symm_apply_apply] at m
  have l (x y : ℝ) (p : x^2+y^2 ≤ 0) : x=0 ∧ y=0 := by
    constructor <;> nlinarith [sq_nonneg x,sq_nonneg y]
  obtain ⟨a,b⟩ := l _ _ m
  have x : z.1 i=0 :=
    (mul_eq_zero.mp (show (P s z-E s z)*z.1 i=0 by linarith only [a])).resolve_left
      (by linarith)
  rw [x] at b
  have y : z.2 i=0 :=
    (mul_eq_zero.mp (show (P s z+E s z)*z.2 i=0 by linarith only [b])).resolve_left
      (by linarith)
  exact alive.elim (fun q => q x) (fun q => q y)

end Genesis.VirialLaws
