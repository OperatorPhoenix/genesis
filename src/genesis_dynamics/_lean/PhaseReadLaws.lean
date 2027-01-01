import Mathlib

-- Released under MIT + No Capture License (MITNC-1.1) as described in the file LICENSE.

/-! Phase readout from a staggered power window. The observations
are assumed realizable. Rank is a sufficient uniqueness test. -/
noncomputable section
namespace Genesis.PhaseReadLaws
open Matrix

theorem offsets (X Y m n α : ℕ → ℝ) (N : ℕ) (zero : α 0=0)
    (power : ∀ i ≤ N, m i=X i+Y i)
    (stream : ∀ i < N, n i=X i+Y (i+1))
    (step : ∀ i < N, α (i+1)=α i+m (i+1)-n i) :
    ∀ i ≤ N, X i=α i+X 0 ∧ Y i=m i-α i-X 0 := by
  intro i hi
  have e : X i=α i+X 0 := by
    induction i with
    | zero => simp [zero]
    | succ i ih => linarith [ih (by omega),power (i+1) hi,stream i hi,step i hi]
  exact ⟨e,by linarith [power i hi]⟩

def fit (x y c d u v : ℝ) :=
  (v-d*u+c)^2=(1-d^2)*(x+u)*(y-u)

theorem signal (a b X Y x y γ u v : ℝ)
    (unit : a^2+b^2=1) (p : X^2=x+u) (q : Y^2=y-u) (w : (a*X-b*Y)^2=γ+v) :
    let d := a^2-b^2
    let c := γ-a^2*x-b^2*y
    fit x y c d u v ∧ v-d*u+c= -(2*a*b)*X*Y ∧
      (a*X+b*Y)^2-(a*X-b*Y)^2= -2*(v-d*u+c) := by
  have h : v-(a^2-b^2)*u+(γ-a^2*x-b^2*y)= -(2*a*b)*X*Y := by
    linear_combination a^2*p+b^2*q-w
  refine ⟨?_,h,?_⟩
  · unfold fit
    rw [h,← p,← q]
    linear_combination (X*Y)^2*(a^2+b^2+1)*unit
  · rw [h]
    ring

def row (x y c d : ℝ) : Fin 4 → ℝ :=
  ![1,-2*d,(1-d^2)*(x-y)-2*d*c,2*c]

def lift (u v : ℝ) : Fin 4 → ℝ := ![u^2+v^2,u*v,u,v]

theorem linear (x y c d u v : ℝ) :
    fit x y c d u v ↔ row x y c d ⬝ᵥ lift u v = (1-d^2)*x*y-c^2 := by
  simp [fit,row,lift,dotProduct,Fin.sum_univ_succ]
  constructor <;> intro h <;> linarith only [h]

def design (x y c d : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i => row (x i) (y i) (c i) (d i)

theorem four (x y c d : Fin 4 → ℝ) (u v U V : ℝ)
    (rank : (design x y c d).det ≠ 0)
    (p : ∀ i, fit (x i) (y i) (c i) (d i) u v)
    (q : ∀ i, fit (x i) (y i) (c i) (d i) U V) :
    u=U ∧ v=V := by
  have k : design x y c d *ᵥ lift u v=design x y c d *ᵥ lift U V := by
    funext i
    exact ((linear _ _ _ _ _ _).mp (p i)).trans ((linear _ _ _ _ _ _).mp (q i)).symm
  have a := Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr rank)) k
  exact ⟨congrFun a 2,congrFun a 3⟩

theorem constant_coin (x y c : Fin 3 → ℝ) (d u v U V : ℝ)
    (p : ∀ i, fit (x i) (y i) (c i) d u v)
    (q : ∀ i, fit (x i) (y i) (c i) d U V) :
    let a := fun i => (1-d^2)*(x i-y i)-2*d*c i
    let b := fun i => 2*c i
    (a 1-a 0)*(b 2-b 0) ≠ (a 2-a 0)*(b 1-b 0) → u=U ∧ v=V := by
  intro a b rank
  have diff (i : Fin 3) : (a i-a 0)*(u-U)+(b i-b 0)*(v-V)=0 := by
    unfold a b
    unfold fit at p q
    linear_combination p i - q i - p 0 + q 0
  have k : (a 1-a 0)*(b 2-b 0)-(a 2-a 0)*(b 1-b 0) ≠ 0 := sub_ne_zero.mpr rank
  constructor
  · apply sub_eq_zero.mp
    apply (mul_eq_zero.mp _).resolve_left k
    linear_combination (b 2-b 0)*diff 1 - (b 1-b 0)*diff 2
  · apply sub_eq_zero.mp
    apply (mul_eq_zero.mp _).resolve_left k
    linear_combination (a 1-a 0)*diff 2 - (a 2-a 0)*diff 1

theorem product (a b X Y c d u v : ℝ) (active : 2*a*b≠0)
    (s : v-d*u+c= -(2*a*b)*X*Y) : X*Y= -(v-d*u+c)/(2*a*b) := by
  rw [eq_div_iff active,s]
  ring

/-- Flipping both incoming rails at the center site changes outputs
one and two. The readout is ordered left to right at the next three gaps. -/
theorem two_step (X Y A B : Fin 4 → ℝ) (p q : ℝ)
    (same : ∀ i, X i+Y i=A i+B i)
    (u : A 0=X 0) (v : A 3=X 3) (k : A 1-X 1= -2*p) (l : A 2-X 2= -2*q) :
    (A 0+B 1)-(X 0+Y 1)=2*p ∧
    (A 1+B 2)-(X 1+Y 2)= -2*p+2*q ∧
    (A 2+B 3)-(X 2+Y 3)= -2*q := by
  refine ⟨?_,?_,?_⟩ <;> linarith [same 1,same 2,same 3]

end Genesis.PhaseReadLaws
