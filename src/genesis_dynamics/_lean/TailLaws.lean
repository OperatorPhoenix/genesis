import Genesis.GrainLaws

-- Released under MIT + No Capture License (MITNC-1.1) as described in the file LICENSE.

/-! Exact evanescent exterior on anti-periodic time profiles.
The boundary data and the nonlinear center are not specified here. -/
noncomputable section
namespace Genesis.TailLaws
def c := (5-Real.sqrt 7)/6
def ratio := 2*c^2

theorem gap : (3:ℝ)/5*(1+ratio)=2*c ∧ 0 < ratio ∧ ratio < 1 := by
  unfold ratio c
  have e := Real.sq_sqrt (show (0:ℝ) ≤ 7 by norm_num)
  have a := Real.sqrt_nonneg 7
  have l : 2 < Real.sqrt 7 := by nlinarith
  refine ⟨?_,?_,?_⟩ <;> nlinarith

variable {X : Type} [AddCommGroup X] [Module ℝ X]
variable (Q : X →ₗ[ℝ] X) (h : ∀ x, Q (Q (Q (Q x)))= -x)

def M : X →ₗ[ℝ] X := c • (Q-Q.comp (Q.comp Q))
def Y : X →ₗ[ℝ] X := (5/4 : ℝ) • (Q-(3/5 : ℝ) • M Q)
include h

theorem inverse (x : X) : Q (-(Q (Q (Q x))))=x ∧ -(Q (Q (Q (Q x))))=x := by
  simp [h]

theorem square (x : X) : M Q (M Q x)=ratio • x := by
  simp only [M,LinearMap.smul_apply,LinearMap.sub_apply,LinearMap.comp_apply,
    map_smul,map_sub,h,map_neg,ratio]
  module

theorem link (x : X) :
    M Q x = Q ((3/5:ℝ) • x - (4/5:ℝ) • Y Q (M Q x)) ∧
    Y Q x = Q ((4/5:ℝ) • x + (3/5:ℝ) • Y Q (M Q x)) := by
  have l : (3/5:ℝ) • x - (4/5:ℝ) • Y Q (M Q x) =
      (2*c) • x - Q (M Q x) := by
    simp only [Y,LinearMap.smul_apply,LinearMap.sub_apply,square Q h]
    rw [← gap.1]
    module
  have p : M Q x = Q ((3/5:ℝ) • x - (4/5:ℝ) • Y Q (M Q x)) := by
    rw [l]
    simp only [M,LinearMap.smul_apply,LinearMap.sub_apply,LinearMap.comp_apply,
      map_smul,map_sub,h,map_neg]
    module
  refine ⟨p,?_⟩
  change (5/4:ℝ) • (Q x - (3/5:ℝ) • M Q x) = _
  conv_lhs => rw [p]
  simp only [map_add,map_sub,map_smul]
  module

def profile (x : X) (n : ℕ) := (M Q)^[n] x

theorem exterior (x : X) (n : ℕ) :
    profile Q x (n+1) = Q ((3/5:ℝ) • profile Q x n - (4/5:ℝ) • Y Q (profile Q x (n+1))) ∧
    Y Q (profile Q x n) = Q ((4/5:ℝ) • profile Q x n + (3/5:ℝ) • Y Q (profile Q x (n+1))) := by
  unfold profile
  rw [Function.iterate_succ_apply']
  exact link Q h _

theorem decay (x : X) (j n : ℕ) :
    profile Q x (j+2*n)=ratio^n • profile Q x j ∧
    Y Q (profile Q x (j+2*n))=ratio^n • Y Q (profile Q x j) := by
  have a (k : ℕ) : profile Q x (k+2)=ratio • profile Q x k := by
    unfold profile
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',square Q h]
  suffices p : profile Q x (j+2*n)=ratio^n • profile Q x j from ⟨p,by rw [p,map_smul]⟩
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show j+2*(n+1)=j+2*n+2 by omega,a,ih,pow_succ',mul_smul]

theorem reflected (x : X) :
    -(Y Q x) = Q ((3/5:ℝ) • (-(Y Q (M Q x))) - (4/5:ℝ) • x) ∧
    M Q x = Q ((4/5:ℝ) • (-(Y Q (M Q x))) + (3/5:ℝ) • x) := by
  obtain ⟨a,b⟩ := link Q h x
  constructor
  · rw [b,← map_neg]
    congr 1
    module
  · conv_lhs => rw [a]
    congr 1
    module

theorem infinite (x : X) (nz : x≠0) (n : ℕ) : profile Q x (2*n)≠0 := by
  have p := (decay Q h x 0 n).1
  simp only [zero_add,profile,Function.iterate_zero_apply] at p
  unfold profile
  rw [p]
  exact smul_ne_zero (pow_ne_zero _ gap.2.1.ne') nz

omit h in
theorem square_sum (m : ℝ) :
    HasSum (fun n : ℕ => (ratio^n*m)^2) (m^2/(1-ratio^2)) := by
  have a : ratio^2 < 1 := by nlinarith [gap.2.1,gap.2.2]
  have p := (hasSum_geometric_of_lt_one (sq_nonneg _) a).mul_right (m^2)
  simp_rw [mul_pow]
  simpa only [← pow_mul,Nat.mul_comm 2,div_eq_inv_mul] using p

end Genesis.TailLaws
