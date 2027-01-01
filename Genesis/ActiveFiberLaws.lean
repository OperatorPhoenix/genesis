import Mathlib

-- Released under MIT + No Capture License (MITNC-1.1) as described in the file LICENSE.

/-! Algebra of the synchronized, active reduced chart. The statement
about the field requires strictly positive output, and the neighbor
kernel is on a line or its periodic lift. -/
noncomputable section
namespace Genesis.ActiveFiberLaws

def Unique (z : ℤ → ℝ) : Prop :=
  (∃ b, ∀ i ≥ b, z i=0) ∨ (∃ n : ℕ, ¬4 ∣ n ∧ ∀ i, z (i+n)=z i)

theorem cycle (z : ℤ → ℝ) (h : ∀ i, z (i-1)+z (i+1)=0) :
    (∀ i, z (i+2)= -z i) ∧ ∀ i, z (i+4)=z i := by
  have a (i : ℤ) : z (i+2)= -z i := by
    have k := h (i+1)
    rw [show i+1-1=i by omega,show i+1+1=i+2 by omega] at k
    linarith
  exact ⟨a,fun i => by rw [show i+4=i+2+2 by omega,a,a,neg_neg]⟩

theorem unique (z : ℤ → ℝ) (h : ∀ i, z (i-1)+z (i+1)=0)
    (admissible : Unique z) (i : ℤ) : z i=0 := by
  obtain ⟨a,b⟩ := cycle z h
  have p (j : ℤ) (n : ℕ) : z (j+4*n)=z j := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show j+4*((n+1:ℕ):ℤ)=j+4*n+4 by omega,b,ih]
  rcases admissible with ⟨r,w⟩ | ⟨n,k,w⟩
  · rw [← p i (r-i).toNat]
    apply w; omega
  · obtain ⟨m,e⟩ : ∃ m : ℕ, n=4*m+2 ∨ n+n=4*m+2 := by
      by_cases t : n%2=0
      · exact ⟨n/4,Or.inl (by omega)⟩
      · exact ⟨n/2,Or.inr (by omega)⟩
    have v : z (i+2)=z i := by
      rw [← p (i+2) m]
      rcases e with e|e
      · rw [show i+2+4*m=i+n by omega,w]
      · rw [show i+2+4*m=i+n+n by omega,w,w]
    linarith [a i]

theorem product (x y : ℤ → ℝ) (px : ∀ i, 0<x i) (py : ∀ i, 0<y i)
    (e : ∀ i, x (i-1)*x (i+1)=y (i-1)*y (i+1))
    (u : Unique (fun j => Real.log (x j)-Real.log (y j))) : x=y := by
  have k (i : ℤ) := congrArg Real.log (e i)
  funext i
  apply Real.log_injOn_pos (px i) (py i)
  apply sub_eq_zero.mp
  apply unique _ _ u
  intro j
  have t := k j
  rw [Real.log_mul (px _).ne' (px _).ne',Real.log_mul (py _).ne' (py _).ne'] at t
  linarith

def c : ℝ := 16/11
def τ : ℝ := 1/2^20
def α := c+152*τ^2
def β := 152*(6/5)*τ
def factor (r : ℝ) := 1/r-β/α
def gain (l r : ℝ) := 40*l*r/(c+152*(6/5*l-τ)*(6/5*r-τ))

theorem factor_pos (r : ℝ) (p : 0<r) (q : r≤3/20) : 0<factor r := by
  unfold factor
  rw [sub_pos,lt_div_iff₀ p]
  norm_num [α,β,c,τ]
  linarith

theorem complete (l r : ℝ) (hl : 1/10≤l) (hr : 1/10≤r) :
    40/gain l r=α*factor l*factor r+152*(6/5)^2-β^2/α := by
  have p : 0<l := by linarith
  have q : 0<r := by linarith
  have d : 0<c+152*(6/5*l-τ)*(6/5*r-τ) := by
    have a : 0<6/5*l-τ := by unfold τ; linarith
    have b : 0<6/5*r-τ := by unfold τ; linarith
    unfold c; positivity
  have t : 0<α := by norm_num [α,c,τ]
  unfold gain factor
  field_simp
  unfold α β
  ring

theorem unclipped (d k x y : ℝ) (gap : k<d) (dx : 0<d+x) (dy : 0<d+y)
    (p : 0 < max 0 ((k+x)/(d+x)-τ))
    (e : max 0 ((k+x)/(d+x)-τ)=max 0 ((k+y)/(d+y)-τ)) : x=y := by
  have q := p
  rw [e] at q
  rw [max_eq_right (le_of_lt ((lt_max_iff.mp p).resolve_left (lt_irrefl _))),
      max_eq_right (le_of_lt ((lt_max_iff.mp q).resolve_left (lt_irrefl _)))] at e
  have a := (div_eq_div_iff dx.ne' dy.ne').mp (sub_left_inj.mp e)
  apply mul_left_cancel₀ (sub_ne_zero.mpr gap.ne')
  linarith

theorem radii (x y : ℤ → ℝ)
    (px : ∀ i, 1/10≤x i ∧ x i≤3/20) (py : ∀ i, 1/10≤y i ∧ y i≤3/20)
    (e : ∀ i, gain (x (i-1)) (x (i+1))=gain (y (i-1)) (y (i+1)))
    (u : Unique (fun j => Real.log (factor (x j))-Real.log (factor (y j)))) :
    x=y := by
  have h : (fun i => factor (x i))=(fun i => factor (y i)) := by
    apply product _ _ (fun i => factor_pos _ (by linarith [(px i).1]) (px i).2)
      (fun i => factor_pos _ (by linarith [(py i).1]) (py i).2) _ u
    intro i
    have k := congrArg (fun w : ℝ => 40/w) (e i)
    rw [complete _ _ (px _).1 (px _).1,complete _ _ (py _).1 (py _).1] at k
    apply mul_left_cancel₀ (show α≠0 by norm_num [α,c,τ])
    linarith
  funext i
  simpa [factor] using congrFun h i

theorem compensate (s h t : ℝ)
    (e : 10*(1+h^2) - 6/5*(50*(1+h^2)+40*h)*t ≠ 0) :
    10*s*(1+h^2)=t*(c+(6/5*s-τ)*(50*(1+h^2)+40*h)) ↔
      s=(c-τ*(50*(1+h^2)+40*h))*t/(10*(1+h^2)-6/5*(50*(1+h^2)+40*h)*t) := by
  rw [eq_div_iff e]
  constructor <;> intro a <;> linarith

theorem hidden (z : ℤ → ℝ) (h : ∀ i, z (i+2)= -z i) (b : ℤ → ℝ) (i : ℤ) :
    b (i-1)+z (i-1)+(b (i+1)+z (i+1))=b (i-1)+b (i+1) := by
  have k := h (i-1)
  rw [show i-1+2=i+1 by omega] at k
  linarith

end Genesis.ActiveFiberLaws
