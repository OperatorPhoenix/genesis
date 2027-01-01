import Genesis.BathLaws

-- Released under MIT + No Capture License (MITNC-1.1) as described in the file LICENSE.

/-! Homogeneous background recovery after field reset. The two-step
map refers only to the radii. No decay of the normalized wave follows. -/
noncomputable section
namespace Genesis.SettlingLaws
def band (x : ℝ) := 13/100 ≤ x ∧ x ≤ 3/20
def u (x : ℝ) := 6*x/5-1/2^20
def da (x : ℝ) := 16/11+50*u x
def db (x y : ℝ) := 16/11+152*u x*u y
def A (x : ℝ) := 10*x/da x
def B (x y : ℝ) := 40*x*y/db x y

theorem in_A (x : ℝ) (h : 1/10 ≤ x) (k : x ≤ 3/20) : band (A x) := by
  have a : 0 < da x := by unfold da u; linarith
  exact ⟨(le_div_iff₀ a).mpr (by unfold da u; linarith),
    (div_le_iff₀ a).mpr (by unfold da u; linarith)⟩

theorem denominator (x y : ℝ) (h : band x) (k : band y) : 5 ≤ db x y := by
  unfold band at h k
  unfold db u
  nlinarith only [mul_le_mul
    (show (155:ℝ)/1000 ≤ 6*x/5-1/2^20 by linarith)
    (show (155:ℝ)/1000 ≤ 6*y/5-1/2^20 by linarith) (by norm_num) (by linarith)]

theorem in_B (x y : ℝ) (h : band x) (k : band y) : band (B x y) := by
  have d := denominator x y h k
  have m : 0 < db x y := by linarith
  unfold band at h k
  have l := mul_le_mul h.1 k.1 (by norm_num) (by linarith)
  have r := mul_le_mul h.2 k.2 (by linarith) (by norm_num)
  exact ⟨(le_div_iff₀ m).mpr (by unfold db u; linarith),
    (div_le_iff₀ m).mpr (by unfold db u; linarith)⟩

theorem local_bound (x y : ℝ) (h : band x) (k : band y) :
    |A x-A y| ≤ 1/5*|x-y| := by
  unfold band at h k
  have p : 9 ≤ da x := by unfold da u; linarith
  have q : 9 ≤ da y := by unfold da u; linarith
  have a : 0 < da x := by linarith
  have b : 0 < da y := by linarith
  unfold A
  rw [div_sub_div _ _ a.ne' b.ne',abs_div,abs_of_pos (mul_pos a b),div_le_iff₀ (mul_pos a b),
    show 10*x*da y-da x*(10*y) = (x-y)*(10*(16/11-50/2^20)) by unfold da u; ring,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<10*(16/11-50/2^20))]
  have v : 81 ≤ da x*da y := by nlinarith
  nlinarith only [mul_le_mul_of_nonneg_left v (abs_nonneg (x-y)),abs_nonneg (x-y)]

theorem side (x y r : ℝ) (h : band x) (k : band y) (m : band r) :
    |B x r-B y r| ≤ 2/5*|x-y| := by
  have p := denominator x r h m
  have q := denominator y r k m
  have a : 0 < db x r := by linarith
  have b : 0 < db y r := by linarith
  have v : 25 ≤ db x r*db y r := by nlinarith
  unfold band at m
  have n : 0 ≤ 40*r*(16/11-152*(1/2^20)*u r) := by
    apply mul_nonneg
    · linarith
    · unfold u; linarith
  have t : 40*r*(16/11-152*(1/2^20)*u r) ≤ 10 := by unfold u; nlinarith
  unfold B
  rw [div_sub_div _ _ a.ne' b.ne',abs_div,abs_of_pos (mul_pos a b),div_le_iff₀ (mul_pos a b),
    show 40*x*r*db y r-db x r*(40*y*r) = (x-y)*(40*r*(16/11-152*(1/2^20)*u r))
      by unfold db u; ring,abs_mul,abs_of_nonneg n]
  linarith only [mul_le_mul_of_nonneg_left v (abs_nonneg (x-y)),
    mul_le_mul_of_nonneg_left t (abs_nonneg (x-y))]


theorem pair (x y z d : ℝ) (h : band x) (k : band y) (m : band z)
    (p : |x-z| ≤ d) (q : |y-z| ≤ d) : |B x y-B z z| ≤ 4/5*d := by
  have w := side y z z k m m
  rw [show B y z=B z y by unfold B db; ring] at w
  linarith only [w,side x z y h m k,p,q,abs_sub_le (B x y) (B z y) (B z z)]

theorem equilibrium : ∃ z, band z ∧ A (B z z) = z := by
  let f := fun x : ℝ => 10*(40*x*x) - x*((16/11-50/2^20)*db x x+60*(40*x*x))
  have cont : Continuous f := by unfold f db u; fun_prop
  obtain ⟨z,hz,p⟩ := intermediate_value_Icc' (by norm_num : (13:ℝ)/100 ≤ 3/20)
    cont.continuousOn (show (0:ℝ) ∈ Set.Icc (f (3/20)) (f (13/100)) by norm_num [f,db,u])
  have k := (in_B z z hz hz).1
  have d : 0 < da (B z z) := by unfold da u; linarith
  refine ⟨z,hz,(div_eq_iff d.ne').mpr ?_⟩
  have a : 0 < db z z := by linarith [denominator z z hz hz]
  dsimp only [f] at p
  unfold da u B
  field_simp
  linarith

/-- Uniform relaxation, with no finiteness or connectivity assumption on the sites. -/
theorem settles {I : Type} (l r : I → I) (x y : ℕ → I → ℝ)
    (bounds : ∀ n i, 1/10 ≤ y n i ∧ y n i ≤ 3/20)
    (hx : ∀ n i, x (n+1) i = A (y n i))
    (hy : ∀ n i, y (n+1) i = B (x n (l i)) (x n (r i)))
    (z : ℝ) (hz : band z) (fixed : A (B z z) = z) (n : ℕ) (i : I) :
    |x (n+2) i-z| ≤ (4/5:ℝ)^n ∧ |y (n+2) i-B z z| ≤ (4/5:ℝ)^n := by
  have bx (m : ℕ) (j : I) : band (x (m+1) j) := by
    rw [hx]
    exact in_A _ (bounds m j).1 (bounds m j).2
  have byy (m : ℕ) (j : I) : band (y (m+2) j) := by
    rw [hy]
    exact in_B _ _ (bx m _) (bx m _)
  have bz := in_B _ _ hz hz
  induction n generalizing i with
  | zero =>
    have a := bx 1 i
    have b := byy 0 i
    unfold band at a b hz bz
    norm_num [abs_le] at a b hz bz ⊢
    constructor <;> constructor <;> linarith
  | succ n ih =>
    rw [show n+1+2=n+2+1 by omega,hx,hy (n+2) i,pow_succ]
    constructor
    · have k := local_bound _ _ (byy n i) bz
      rw [fixed] at k
      linarith only [k,(ih i).2,abs_nonneg (y (n+2) i-B z z)]
    · rw [mul_comm ((4/5:ℝ)^n)]
      exact pair _ _ _ _ (bx (n+1) _) (bx (n+1) _) hz (ih (l i)).1 (ih (r i)).1

end Genesis.SettlingLaws
