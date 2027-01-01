import Genesis.PrecisionLaws
import Genesis.SquareLaws
import Genesis.ReturnLaws

-- Released under MIT + No Capture License (MITNC-1.1) as described in the file LICENSE.

/-! Quadrature lift of a scalar return. The pair is initialized on the
graph of A. A scalar fixed point need not exist for arbitrary maps. -/
namespace Genesis.MutualLaws
noncomputable section
section
variable {E : Type*} [AddCommGroup E] (A B : E → E)

def H (p : E × E) : E × E := (-B p.2, A p.1)

theorem twice (x : E) :
    (H A B)^[2] (x,A x) = (-B (A x),A (-B (A x))) := rfl

variable (a : ∀ x, A (-x) = -A x) (b : ∀ x, B (-x) = -B x)
include a b

theorem paired (x : E) (n : ℕ) :
    (H A B)^[2*n] (x,A x) =
    (fun v : E × E => -v)^[n] ((B ∘ A)^[n] x,A ((B ∘ A)^[n] x)) := by
  have c : Function.Commute (H A B) (fun v : E × E => -v) := by
    intro p
    simp [H,a,b]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ,Nat.add_comm (2*n),Function.iterate_add_apply,ih,
      ((c.iterate_left 2).iterate_right n) _, twice,
      Function.iterate_succ_apply (fun v : E × E => -v),
      Function.iterate_succ_apply' (B ∘ A)]
    simp [a]

theorem period (x : E) (fix : B (A x) = x) (hx : -x ≠ x) :
    Function.minimalPeriod (H A B) (x,A x) = 4 := by
  have f : Function.IsPeriodicPt (H A B) 4 (x,A x) := by
    change (H A B)^[2*2] (x,A x) = _
    rw [paired A B a b]
    simp [Function.iterate_fixed (show (B ∘ A) x = x from fix),Function.iterate_succ_apply]
  have d := f.minimalPeriod_dvd
  have k : ¬ Function.minimalPeriod (H A B) (x,A x) ∣ 2 := by
    intro h
    have m := (Function.isPeriodicPt_minimalPeriod (H A B) (x,A x)).trans_dvd h
    have j := congrArg Prod.fst m.eq
    rw [twice,fix] at j
    exact hx j
  have aux : ∀ n : ℕ, n ≤ 4 → n ∣ 4 → ¬ n ∣ 2 → n = 4 := by
    intro n hn
    interval_cases n <;> decide
  exact aux _ (Nat.le_of_dvd (by decide) d) d k

end

open Genesis.SquareLaws

def signal (x l : ℝ) := l-l^3+4*x^2*l
def load (x l : ℝ) := |l|+|l^3|+4*|x^2*l|

theorem factor (x l : ℝ) : signal x l = l*(1-l^2+4*x^2) := by
  unfold signal
  ring

theorem aligned (x l : ℝ) (h : |l| ≤ 1) : 0 ≤ l*signal x l := by
  rw [factor,← mul_assoc]
  have k := abs_le.mp h
  exact mul_nonneg (mul_self_nonneg _) (by nlinarith [sq_nonneg x])

theorem strict (x l : ℝ) (h : |l| < 1) (nz : l ≠ 0) : 0 < l*signal x l := by
  rw [factor,← mul_assoc]
  have k := abs_lt.mp h
  exact mul_pos (mul_self_pos.mpr nz) (by nlinarith [sq_nonneg x])

abbrev Line := ℤ → ℝ

def first (z : Line) : Line := fun i =>
  clip ((z i+7*z i^3)/(16/11+|z i|+7*|z i^3|))

def second (z : Line) : Line := fun i =>
  clip ((5*z i^3+signal (z i) (z (i-1))+signal (z i) (z (i+1))) /
    (16/11+5*|z i^3|+load (z i) (z (i-1))+load (z i) (z (i+1))))

theorem first_odd (z : Line) : first (-z) = -first z := by
  funext i
  simp only [first, Pi.neg_apply, neg_pow, show (-1:ℝ)^3 = -1 by norm_num,
    neg_one_mul, abs_neg, mul_neg, ← neg_add, neg_div,clip_neg]

theorem second_odd (z : Line) : second (-z) = -second z := by
  have s (x l : ℝ) : signal (-x) (-l) = -signal x l := by unfold signal; ring
  have d (x l : ℝ) : load (-x) (-l) = load x l := by
    simp [load,show (-l)^3 = -(l^3) by ring]
  funext i
  simp only [second,Pi.neg_apply,s,d,show (-z i)^3 = -(z i^3) by ring,
    abs_neg,mul_neg,← neg_add,neg_div,clip_neg]

theorem clock (z : Line) (fix : second (first z) = z) (nz : z ≠ 0) :
    Function.minimalPeriod (H first second) (z,first z) = 4 := by
  apply period first second first_odd second_odd z fix
  intro h
  apply nz
  funext i
  have k := congrFun h i
  simp only [Pi.neg_apply] at k
  change z i = 0
  linarith

open Genesis.Core.Substrate Genesis.PrecisionLaws

/-- The first hop uses 1 + 7·5 = 36 signal units. The second uses
5·5 + 2·(1 + 5 + 4·5) = 77. Each load adds one leak unit. -/
theorem hop {s d a b q z δ τ : ℝ} (h : 0 < δ) (t : 0 ≤ τ) (D : 7/5 ≤ d)
    (B : 7/5 ≤ b) (A : |a| ≤ b) (g : |a/b-q| ≤ δ) (stage : Bool)
    (e : |s-a| ≤ (if stage then 36 else 77)*δ)
    (f : |d-b| ≤ (if stage then 37 else 78)*δ)
    (r : |shrinkTau τ q-z| ≤ (if stage then 64 else 128)*δ)
    (guard : (|q| < τ-(if stage then 55 else 112)*δ ∧ z = 0) ∨
      τ+(if stage then 55 else 112)*δ < |q|)
    (live : τ < |q| → z ≠ 0) :
    |shrinkTau τ (s/d)-z| ≤ (if stage then 128 else 256)*δ ∧
    (shrinkTau τ (s/d) = 0 ↔ z = 0) := by
  have k : |s/d-q| < (if stage then 55 else 112)*δ := by
    apply quotient h D B A e f g <;> cases stage <;> norm_num
  constructor
  · have j := Genesis.Core.Substrate.theia_shrinkTau_lipschitz τ (s/d) q t
    have l := abs_sub_le (shrinkTau τ (s/d)) (shrinkTau τ q) z
    cases stage <;> simp only [Bool.false_eq_true,if_false,if_true] at * <;> linarith
  have m : 0 < (if stage then 55 else 112)*δ := by cases stage <;> simp <;> positivity
  have w := abs_lt.mp k
  rcases guard with ⟨off,rfl⟩ | on
  · have l := abs_lt.mp off
    simp [shrinkTau,show ¬τ < s/d by linarith,show ¬s/d < -τ by linarith]
  · have nz := live (by linarith)
    rcases lt_abs.mp on with pos | neg
    · simp [shrinkTau,show τ < s/d by linarith,nz,show s/d-τ ≠ 0 by linarith]
    · simp [shrinkTau,show ¬τ < s/d by linarith,show s/d < -τ by linarith,
        nz,show s/d+τ ≠ 0 by linarith]

theorem basin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {M : E →L[ℝ] E} {T : E → E} {p : E} {D : E → E →L[ℝ] E}
    (derivative : ∀ x ∈ Metric.closedBall p (1/10^9),
      HasFDerivWithinAt T (D x) (Metric.closedBall p (1/10^9)) x)
    (error : ∀ x ∈ Metric.closedBall p (1/10^9), ‖D x-M‖ ≤ 1/10000)
    (terminal : ∀ v, ‖(M^25) v‖ ≤ 2/5 * ‖v‖)
    (total : ∀ v, Genesis.ReturnLaws.size M 25 v ≤ 40 * ‖v‖)
    (center : ‖T p-p‖ ≤ 1/10^14) :
    ∃ q, Genesis.ReturnLaws.size M 25 (q-p) ≤ 1/10^9 ∧ T q = q ∧
      ∀ x, 40*‖x-p‖ ≤ 1/10^9 → ∀ n : ℕ,
        ‖T^[n] x-q‖ ≤ Genesis.ReturnLaws.size M 25 (x-q) * (986/1000)^n := by
  obtain ⟨q,hq,f,k⟩ := Genesis.ReturnLaws.attracting (κ := 986/1000)
    (by decide) (by norm_num) (by norm_num) (by norm_num)
    derivative error terminal total (by norm_num) (by norm_num) (by linarith)
  exact ⟨q,hq,f,fun x hx => k x ((total _).trans hx)⟩

end
end Genesis.MutualLaws
