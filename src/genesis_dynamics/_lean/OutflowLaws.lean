import Mathlib

-- Released under MIT + No Capture License (MITNC-1.1) as described in the file LICENSE.

/-! Right exterior of the homogeneous linear walk. Applies also to a
difference when both exterior evolutions use the same free coefficients. -/
noncomputable section
namespace Genesis.OutflowLaws
open Finset

theorem reflection {K : Type} [CommRing K] (a b z R D : K) (h : a^2+b^2=1)
    (u : D*(1+b*z*R)=a*z) (v : R=b*z+a*z*R*D) :
    R=b*z+z^2*R-b*z*R^2 := by
  linear_combination (1+b*z*R)*v+a*z*R*u+z^2*R*h

theorem band (a b s v : ℝ) (z R D : ℂ) (hz : ‖z‖=1) (im : z.im=s)
    (h : a^2+b^2=1) (hb : b ≠ 0) (ha : a ≠ 0) (p : 0 < v)
    (speed : b^2=s^2*(1-v^2)) (branch : (b:ℂ)*R=Complex.I*(s*(1-v):ℝ))
    (u : D*(1+b*z*R)=a*z) :
    1-‖R‖^2=2*v/(1+v) ∧ 0 < 1-‖R‖^2 ∧ ‖D‖=1 := by
  have k := congrArg (fun t : ℂ => ‖t‖^2) branch
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,one_mul,
    mul_pow,sq_abs] at k
  have eq : 1-‖R‖^2=2*v/(1+v) := by
    rw [eq_div_iff (by positivity : 1+v≠0)]
    apply mul_left_cancel₀ (show b^2 ≠ 0 by positivity)
    linear_combination -(1+v)*k+(1-v)*speed
  refine ⟨eq,by rw [eq]; positivity,?_⟩
  have m : ‖1+(b:ℂ)*z*R‖^2=a^2 := by
    rw [mul_comm (b:ℂ) z,mul_assoc,branch,← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    have sphere : ‖z‖^2=1 := by rw [hz]; norm_num
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,im] at sphere
    simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.I_re,Complex.I_im,Complex.one_re,Complex.one_im,im] at hz ⊢
    linear_combination (s*(1-v))^2*sphere-h+speed
  have g := congrArg (fun t : ℂ => ‖t‖^2) u
  simp only [norm_mul,hz,Complex.norm_real,Real.norm_eq_abs,mul_one,mul_pow,m,sq_abs] at g
  have l : ‖D‖^2=1 := mul_right_cancel₀ (show a^2≠0 by positivity) (by simpa using g)
  nlinarith [norm_nonneg D]

def energy (x y : ℕ → ℕ → ℝ) (n : ℕ) :=
  ∑ j ∈ range n, (x n (j+1)^2+y n (j+1)^2)

theorem cut (x y : ℕ → ℕ → ℝ) (n : ℕ)
    (quiet : ∀ j, n<j → x n j=0 ∧ y n j=0)
    (step : ∀ j, x (n+1) (j+1)^2+y (n+1) (j+1)^2=x n j^2+y n (j+2)^2) :
    energy x y (n+1)-energy x y n=x n 0^2-y n 1^2 := by
  unfold energy
  simp_rw [step]
  rw [sum_add_distrib,sum_add_distrib,sum_range_succ' (fun j => x n j^2),
    sum_range_succ (fun j => y n (j+2)^2)]
  have a := sum_range_sub (fun j => y n (j+1)^2) n
  rw [sum_sub_distrib] at a
  rw [(quiet (n+1) (by omega)).2] at a
  rw [(quiet (n+2) (by omega)).2]
  linarith

theorem extraction (p q r : ℕ → ℝ) (E : ℕ → ℝ) (N : ℕ) (W : ℝ)
    (init : E 0=0) (step : ∀ n, E (n+1)-E n=p n^2-q n^2)
    (same : ∀ i < N, q i=r i) (sum : Summable (fun i => r i^2))
    (weight : W = (∑ i ∈ range N, p i^2) - ∑' i, r i^2) :
    E N = W + ∑' j, r (j+N)^2 := by
  have e := sum_range_sub E N
  simp_rw [step] at e
  rw [sum_sub_distrib,init,sub_zero,
    sum_congr (rfl : range N = range N) (fun i hi => congrArg (· ^ 2) (same i (mem_range.mp hi)))] at e
  rw [weight,← sum.sum_add_tsum_nat_add N]
  linarith

/-- A uniform bounded continuation cannot cancel a witnessed finite
filter response when even its entire remaining allowance is smaller. -/
theorem witness (p f E : ℕ → ℝ) (M C d : ℝ) (m : ℕ) (pd : 0 < d)
    (_pm : 0 ≤ M) (h : ∀ i, |p i| ≤ M)
    (budget : ∀ n ≥ m, d + M*(∑ i ∈ Ico m n, |f i|) ≤ |∑ i ∈ range m, f i*p i|)
    (test : ∀ n ≥ m, (∑ i ∈ range n, f i*p i)^2 ≤ C*E n)
    (n : ℕ) (hn : m ≤ n) : d^2 ≤ C*E n := by
  have a : |∑ i ∈ Ico m n, f i*p i| ≤ M*(∑ i ∈ Ico m n, |f i|) := by
    rw [Finset.mul_sum]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro i _
    rw [abs_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right (h i) (abs_nonneg _)
  apply le_trans _ (test n hn)
  rw [← sq_abs (∑ i ∈ range n, f i*p i)]
  apply pow_le_pow_left₀ pd.le
  rw [← sum_range_add_sum_Ico _ hn]
  have k := abs_sub_le (∑ i ∈ range m, f i*p i) (-(∑ i ∈ Ico m n, f i*p i)) 0
  rw [sub_neg_eq_add,sub_zero,sub_zero,abs_neg] at k
  linarith only [k,a,budget n hn]

/-- An arbitrarily delayed common lower bound at every distant fixed
cut already contradicts uniform tightness. No ballistic speed is implied. -/
theorem not_tight (E : ℕ → ℕ → ℝ) (d : ℝ) (h : 0 < d)
    (escape : ∀ m, ∃ j ≥ m, ∃ t, d ≤ E j t) :
    ¬(∀ ε : ℝ, 0 < ε → ∃ m, ∀ j ≥ m, ∀ t, E j t < ε) := by
  intro tight
  obtain ⟨m,b⟩ := tight d h
  obtain ⟨j,k,t,l⟩ := escape m
  exact (b j k t).not_ge l

/-- Recurrence normalization for the Chebyshev test. -/
theorem polynomial (f T : ℕ → ℂ) (z s r x : ℂ)
    (a : f 0=2) (b : f 1=1-z^2)
    (p : ∀ n, f (n+2)=(1-z^2)*f (n+1)+s^2*z^2*f n)
    (c : T 0=1) (d : T 1=x) (q : ∀ n, T (n+2)=2*x*T (n+1)-T n)
    (u : 1-z^2=2*r*x) (v : s^2*z^2= -r^2) (n : ℕ) :
    f n=2*r^n*T n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [a,c]
  | one => simp [b,d,u]
  | more n ih jh =>
    rw [p,q,ih,jh,u,v,pow_succ,pow_add]
    ring

theorem cutoff (s t L : ℝ) (hs : 0 ≤ s)
    (ht : t^2 ≤ 8*s^2*(1+Real.pi*L)) (h : 1 ≤ L) : t ≤ 6*s*Real.sqrt L := by
  have k : 1+Real.pi*L ≤ 9/2*L := by
    nlinarith [Real.pi_lt_d2]
  have g : t^2 ≤ (6*s*Real.sqrt L)^2 := by
    rw [mul_pow,Real.sq_sqrt (by linarith : 0 ≤ L)]
    linarith only [ht,mul_le_mul_of_nonneg_left k (sq_nonneg s)]
  exact le_of_sq_le_sq g (by positivity)

theorem rank_two (a b c d x y : ℝ) :
    (a*d-b*c)^2*(x^2+y^2) ≤
      (a^2+b^2+c^2+d^2)*((a*x+b*y)^2+(c*x+d*y)^2) := by
  linarith only [sq_nonneg (a*(a*x+b*y)+c*(c*x+d*y)),
    sq_nonneg (b*(a*x+b*y)+d*(c*x+d*y))]

theorem floor (A E W Q : ℝ) (p : 0 < Q) (w : 0 ≤ W)
    (test : A ≤ E+Real.sqrt (2*Q*W)) :
    (max 0 (A-E))^2/(2*Q) ≤ W := by
  rw [div_le_iff₀ (by positivity),mul_comm W]
  have h := max_le (Real.sqrt_nonneg (2*Q*W)) (by linarith : A-E≤Real.sqrt (2*Q*W))
  exact (pow_le_pow_left₀ (le_max_left _ _) h 2).trans_eq (Real.sq_sqrt (by positivity))

end Genesis.OutflowLaws
