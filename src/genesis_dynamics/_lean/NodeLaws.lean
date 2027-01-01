import Mathlib

-- Released under MIT + No Capture License (MITNC-1.1) as described in the file LICENSE.

/-! No finite-norm nonzero static density for the real two-rail walk
with a common constant exterior. No claim for breathing densities,
finite rings, complex amplitudes, or a changing medium. -/
noncomputable section
namespace Genesis.NodeLaws
open Filter

theorem everywhere {p : ℤ → Prop} (step : ∀ j, p j ↔ p (j+1)) (b : ℤ) (h : p b) (j : ℤ) :
    p j :=
  Int.inductionOn' (motive := p) j b h (fun k _ hk => (step k).mp hk)
    (fun k _ hk => (step (k-1)).mpr (by simpa))

theorem periodic_zero {f : ℤ → ℝ} (sum : Summable f)
    (e : ∀ j, f (j+2) = f j) (j : ℤ) : f j = 0 := by
  have u := sum.comp_injective (i := fun n : ℕ => j+2*(n:ℤ)) (by
    intro a b h; dsimp at h; omega)
  have same (n : ℕ) : f (j+2*(n:ℤ)) = f j := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show j+2*((n+1:ℕ):ℤ) = j+2*(n:ℤ)+2 by omega,e,ih]
  have t := u.tendsto_atTop_zero
  simp only [Function.comp_def,same] at t
  exact tendsto_nhds_unique tendsto_const_nhds t

structure Walk where
  a : ℤ → ℝ
  b : ℤ → ℝ
  x : ℕ → ℤ → ℝ
  y : ℕ → ℤ → ℝ
  pos : ∀ j, 0 < a j ∧ 0 < b j
  unit : ∀ j, a j ^ 2 + b j ^ 2 = 1
  first : ∀ t j, x (t+1) j = a j*x t (j-1)-b j*y t (j+1)
  second : ∀ t j, y (t+1) j = b j*x t (j-1)+a j*y t (j+1)
  finite : Summable (fun j => x 0 j ^ 2 + y 0 j ^ 2)
  stationary : ∀ t j, x t j ^ 2 + y t j ^ 2 = x 0 j ^ 2 + y 0 j ^ 2

variable (w : Walk)

theorem sx (t : ℕ) : Summable (fun j => w.x t j ^ 2) :=
  Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun j => by
    rw [← w.stationary t j]; exact le_add_of_nonneg_right (sq_nonneg _)) w.finite

theorem sy (t : ℕ) : Summable (fun j => w.y t j ^ 2) :=
  Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun j => by
    rw [← w.stationary t j]; exact le_add_of_nonneg_left (sq_nonneg _)) w.finite

theorem balance (t : ℕ) (j : ℤ) :
    w.x t (j-1)^2 + w.y t (j+1)^2 = w.x t j^2 + w.y t j^2 := by
  have e := w.stationary (t+1) j
  rw [w.first,w.second,← w.stationary t j] at e
  nlinarith only [e,congrArg (fun u => u*(w.x t (j-1)^2+w.y t (j+1)^2)) (w.unit j)]

theorem zero_flux (t : ℕ) (j : ℤ) : w.x t j^2 = w.y t (j+1)^2 := by
  have s : Summable (fun k => w.x t k^2 - w.y t (k+1)^2) :=
    (sx w t).sub ((sy w t).comp_injective (i := fun k : ℤ => k+1) (by
      intro a b h; dsimp at h; omega))
  apply sub_eq_zero.mp
  apply periodic_zero s
  intro k
  have a := balance w t (k+1)
  have b := balance w t (k+2)
  rw [show k+1-1=k by omega,show k+1+1=k+2 by omega] at a
  rw [show k+2-1=k+1 by omega] at b
  linarith

theorem locked (t : ℕ) (j : ℤ) : w.x t j^2 = w.x 0 j^2 := by
  have alt (k : ℤ) : w.x t (k+1)^2 - w.x 0 (k+1)^2 = -(w.x t k^2 - w.x 0 k^2) := by
    linarith only [w.stationary t (k+1),zero_flux w t k,zero_flux w 0 k]
  apply sub_eq_zero.mp
  apply periodic_zero ((sx w t).sub (sx w 0))
  intro k
  have e := alt (k+1)
  rw [show k+1+1=k+2 by omega] at e
  linarith only [alt k,e]

theorem local_swap {a b x y : ℝ} (ha : 0 < a) (hu : a^2+b^2 = 1)
    (eq : (a*x-b*y)^2 = y^2) :
    ∃ s : ℝ, s^2 = 1 ∧ a*x-b*y = s*y ∧ b*x+a*y = s*x := by
  obtain ⟨s,h,r⟩ : ∃ s : ℝ, s^2=1 ∧ a*x-b*y=s*y := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with e|e
    · exact ⟨1,by norm_num,by simpa⟩
    · exact ⟨-1,by norm_num,by simpa⟩
  refine ⟨s,h,r,mul_left_cancel₀ ha.ne' ?_⟩
  nlinarith only [congrArg (fun t => t*y) hu,congrArg (fun t => t*y) h,
    congrArg (fun t => (b-s)*t) r]


theorem swap (t : ℕ) (j : ℤ) : ∃ s : ℝ, s^2 = 1 ∧
    w.x (t+1) j = s*w.y t (j+1) ∧ w.y (t+1) j = s*w.x t (j-1) := by
  have e := (locked w (t+1) j).trans ((locked w t j).symm.trans (zero_flux w t j))
  rw [w.first] at e
  rw [w.first,w.second]
  exact local_swap (w.pos j).1 (w.unit j) e

theorem zero_link (j : ℤ) : w.x 0 j = 0 ↔ w.x 0 (j+1) = 0 := by
  have e := (locked w 1 (j+1)).trans (zero_flux w 0 (j+1))
  have a := (w.pos (j+1)).1
  have h := w.unit (j+1)
  rw [show (1:ℕ) = 0+1 by rfl,w.first,show j+1-1=j by omega] at e
  constructor
  · intro hj
    rw [hj,mul_zero,zero_sub,neg_sq,mul_pow] at e
    have d : (w.b (j+1)^2-1)*w.y 0 (j+1+1)^2 = 0 := by linarith
    have u := (mul_eq_zero.mp d).resolve_left (by nlinarith)
    nlinarith [zero_flux w 0 (j+1)]
  · intro hj
    have y : w.y 0 (j+1+1) = 0 := by nlinarith [zero_flux w 0 (j+1)]
    rw [y,mul_zero,sub_zero] at e
    exact (mul_eq_zero.mp (by nlinarith : w.a (j+1)*w.x 0 j = 0)).resolve_left a.ne'

def SwapAt (s : ℤ → ℝ) : Prop := ∀ j, s j ^ 2 = 1 ∧ ∀ t,
    w.x (t+1) j = s j*w.y t (j+1) ∧ w.y (t+1) j = s j*w.x t (j-1)

theorem fixed_sign (nz : ∀ j, w.x 0 j ≠ 0) : ∃ s, SwapAt w s := by
  choose s h a b using swap w 0
  refine ⟨s,fun j => ⟨h j,fun t => ?_⟩⟩
  obtain ⟨r,hr,rx,ry⟩ := swap w t j
  have q (k : ℕ) (v : ℝ) (hv : v^2=1) (e : w.x (k+1) j = v*w.y k (j+1)) :
      w.a j ^ 2 * w.x 0 (j-1)^2 = (1+2*v*w.b j+w.b j^2)*w.x 0 j^2 := by
    rw [w.first] at e
    have f : w.a j*w.x k (j-1) = (v+w.b j)*w.y k (j+1) := by linarith
    rw [← locked w k (j-1),← mul_pow,f,mul_pow,← zero_flux,locked]
    ring_nf
    rw [hv]
    ring
  have e := (q t r hr rx).symm.trans (q 0 _ (h j) (a j))
  have eq := mul_right_cancel₀ (pow_ne_zero 2 (nz j)) e
  have k : (r-s j)*w.b j = 0 := by linarith only [eq]
  have same := sub_eq_zero.mp ((mul_eq_zero.mp k).resolve_right (w.pos j).2.ne')
  rw [← same]
  exact ⟨rx,ry⟩


theorem period_two {s : ℤ → ℝ} (h : SwapAt w s) (nz : ∀ j, w.x 0 j ≠ 0) :
    ∀ j, s (j+2) = s j := by
  have xx (i : ℤ) : w.x 2 i = s i*s (i+1)*w.x 0 i := by
    rw [show (2:ℕ) = 1+1 by rfl,((h i).2 1).1,((h (i+1)).2 0).2,
      show i+1-1=i by omega,mul_assoc]
  have yy (i : ℤ) : w.y 2 (i+1) = s (i+1)*s i*w.y 0 (i+1) := by
    rw [show (2:ℕ) = 1+1 by rfl,((h (i+1)).2 1).2,show i+1-1=i by omega,
      ((h i).2 0).1,mul_assoc]
  have e (j : ℤ) : s j * s (j+1) = s (j+2) * s (j+1) := by
    let i := j+1
    have q (t : ℕ) : w.a i*w.x t j = (s i + w.b i)*w.y t (i+1) := by
      have f := ((h i).2 t).1
      rw [w.first,show i-1=j by unfold i; omega] at f
      linarith
    have r := q 2
    rw [xx,yy] at r
    have step : s j*s (j+1) = s (i+1)*s i := by
      apply mul_right_cancel₀ (mul_ne_zero (w.pos i).1.ne' (nz j))
      nlinarith only [r,congrArg (fun t => s (i+1)*s i*t) (q 0)]
    -- The y stream at i+1 goes through x_i, whose incoming y is at i+1.
    rw [show i+1 = j+2 by unfold i; omega] at step
    exact step
  intro j
  have ne : s (j+1) ≠ 0 := by nlinarith [(h (j+1)).1]
  exact mul_right_cancel₀ ne (e j).symm


theorem tails {f : ℤ → ℝ} (hf : Summable f) (hp : ∀ j, 0 < f j)
    (N : ℕ) (M : ℝ)
    (rule : ∀ j : ℤ, j ≥ N ∨ j ≤ -(N:ℤ)-2 → f (j+2) = M*f j) : False := by
  rcases le_total 1 M with up|down
  · let k : ℕ → ℤ := fun n => N+2*(n:ℤ)
    have t := (hf.comp_injective (i := k) (by intro a b h; unfold k at h; omega)).tendsto_atTop_zero
    have h (n : ℕ) : f (k 0) ≤ (f ∘ k) n := by
      induction n with
      | zero => exact le_rfl
      | succ n ih =>
        change f (k 0) ≤ f (k (n+1))
        rw [show k (n+1) = k n+2 by unfold k; omega,rule _ (.inl (by unfold k; omega))]
        exact ih.trans (le_mul_of_one_le_left (hp _).le up)
    exact (hp _).not_ge (ge_of_tendsto t (Eventually.of_forall h))
  · let k : ℕ → ℤ := fun n => -(N:ℤ)-2*(n:ℤ)
    have t := (hf.comp_injective (i := k) (by intro a b h; unfold k at h; omega)).tendsto_atTop_zero
    have h (n : ℕ) : f (k 0) ≤ (f ∘ k) n := by
      induction n with
      | zero => exact le_rfl
      | succ n ih =>
        have eq := rule (k (n+1)) (.inr (by unfold k; omega))
        rw [show k (n+1)+2 = k n by unfold k; omega] at eq
        exact ih.trans (eq.le.trans (mul_le_of_le_one_left (hp _).le down))
    exact (hp _).not_ge (ge_of_tendsto t (Eventually.of_forall h))

/-- A static, common constant exterior on both half-lines is enough.
In the interior the positive rotation may vary from site to site. -/
theorem no_static (N : ℕ) (a b : ℝ)
    (outer : ∀ j : ℤ, j ≥ N ∨ j ≤ -(N:ℤ) → w.a j = a ∧ w.b j = b) :
    ∀ t j, w.x t j = 0 ∧ w.y t j = 0 := by
  by_cases existsZero : ∃ j, w.x 0 j = 0
  · obtain ⟨i,hi⟩ := existsZero
    intro t j
    have all := everywhere (p := fun j => w.x 0 j = 0) (zero_link w) i hi
    have x := locked w t j
    rw [all] at x
    have y := w.stationary t j
    have e := zero_flux w 0 (j-1)
    rw [all,show j-1+1=j by omega] at e
    rw [all] at y
    exact ⟨by nlinarith,by nlinarith⟩
  push Not at existsZero
  obtain ⟨s,sw⟩ := fixed_sign w existsZero
  have per := period_two w sw existsZero
  let m := fun j => ((s j - b)/a)^2
  have rate (j : ℤ) (hj : j ≥ N ∨ j ≤ -(N:ℤ)) :
      w.x 0 j ^ 2 = m j * w.x 0 (j-1)^2 := by
    obtain ⟨ha,hb⟩ := outer j hj
    have e := ((sw j).2 0).1
    rw [w.first,ha,hb] at e
    have u := w.unit j
    rw [ha,hb] at u
    have ap := (w.pos j).1
    rw [ha] at ap
    have eq : w.y 0 (j+1) = (s j-b)/a*w.x 0 (j-1) := by
      rw [div_mul_eq_mul_div,eq_div_iff ap.ne']
      apply mul_left_cancel₀ ap.ne'
      nlinarith only [congrArg (fun t => t*w.y 0 (j+1)) u,
        congrArg (fun t => t*w.y 0 (j+1)) (sw j).1,
        congrArg (fun t => (s j-b)*t) e]
    rw [zero_flux,eq,mul_pow]
  have same (j : ℤ) : m (j+2)*m (j+1) = m 2*m 1 := by
    refine everywhere (p := fun k => m (k+2)*m (k+1) = m 2*m 1) ?_ 0 (by norm_num) j
    intro k
    unfold m
    rw [per k,per (k+1),show k+1+1 = k+2 by omega,per k,mul_comm]
  exfalso
  apply tails (sx w 0) (fun j => sq_pos_of_ne_zero (existsZero j)) N (m 2*m 1)
  intro j hj
  rw [rate (j+2) (by omega),show j+2-1=j+1 by omega,rate (j+1) (by omega),
    show j+1-1=j by omega,← mul_assoc,same]

end Genesis.NodeLaws
