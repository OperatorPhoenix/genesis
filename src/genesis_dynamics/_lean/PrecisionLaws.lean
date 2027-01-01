import Genesis.Core.Substrate

-- Released under MIT + No Capture License (MITNC-1.1) as described in the file LICENSE.

/-! Forward grid enclosures with an explicit clipping guard. The grid
operations supply local rounding inequalities, not a floating-point model. -/
namespace Genesis.PrecisionLaws
open Genesis.Core.Substrate Genesis.Core.Substrate
noncomputable section

theorem product {x y a b u r s δ : ℝ} (X : |x| ≤ 1) (B : |b| ≤ 1)
    (e : |x-a| ≤ r) (f : |y-b| ≤ s) (g : |a*b-u| ≤ δ) :
    |x*y-u| ≤ r+s+δ := by
  have h := abs_sub_le (x*y) (x*b) (a*b)
  rw [← mul_sub, ← sub_mul,abs_mul,abs_mul] at h
  have i := mul_le_mul_of_nonneg_right X (abs_nonneg (y-b))
  have j := mul_le_mul_of_nonneg_left B (abs_nonneg (x-a))
  linarith only [h,i,j,e,f,g,abs_sub_le (x*y) (a*b) u]

theorem cubic {x y z a b c u v δ : ℝ} (X : |x| ≤ 1) (Y : |y| ≤ 1)
    (B : |b| ≤ 1) (C : |c| ≤ 1) (e : |x-a| ≤ δ) (f : |y-b| ≤ δ)
    (g : |z-c| ≤ δ) (i : |a*b-u| ≤ δ) (j : |u*c-v| ≤ δ) :
    |x*y*z-v| ≤ 5*δ := by
  have xy : |x*y| ≤ 1 := by
    rw [abs_mul]
    simpa using mul_le_mul X Y (abs_nonneg _) zero_le_one
  linarith only [product xy C (product X B e f i) g j]

/-- Sum signed terms with repetitions for multiplicity. Absolute loads
have the same bound even if a term changes sign. -/
theorem accumulate {ι : Type*} (I : Finset ι) {x y : ι → ℝ} {r : ℝ}
    (h : ∀ i ∈ I, |x i-y i| ≤ r) :
    |∑ i ∈ I, x i - ∑ i ∈ I, y i| ≤ I.card*r ∧
    |(∑ i ∈ I, |x i|) - (∑ i ∈ I, |y i|)| ≤ I.card*r := by
  have aux (a b : ι → ℝ) (e : ∀ i ∈ I, |a i-b i| ≤ r) :
      |∑ i ∈ I, a i - ∑ i ∈ I, b i| ≤ I.card*r := by
    rw [← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (by
      simpa using Finset.sum_le_sum e)
  exact ⟨aux x y h,aux _ _ fun i hi => (abs_abs_sub_abs_le _ _).trans (h i hi)⟩

theorem budget {δ s t a b d e u v c l : ℝ}
    (s₃ : |s-a| ≤ 64*(5*δ)) (s₁ : |t-b| ≤ 2*δ)
    (d₃ : |d-u| ≤ 64*(5*δ)) (d₁ : |e-v| ≤ 2*δ) (leak : |c-l| ≤ δ) :
    |s+t-(a+b)| ≤ 322*δ ∧ |c+d+e-(l+u+v)| ≤ 323*δ := by
  constructor <;> rw [abs_le] <;> constructor <;> linarith [abs_le.mp s₃,
    abs_le.mp s₁,abs_le.mp d₃,abs_le.mp d₁,abs_le.mp leak]

theorem quotient {R U V s d a b q δ : ℝ} (h : 0 < δ) (D : 7/5 ≤ d) (B : 7/5 ≤ b)
    (A : |a| ≤ b) (e : |s-a| ≤ U*δ) (f : |d-b| ≤ V*δ)
    (g : |a/b-q| ≤ δ)
    (risk : U+V < (R-1)*(7/5)) (r1 : 1 ≤ R) : |s/d-q| < R*δ := by
  have hd : 0 < d := by linarith
  have hb : 0 < b := by linarith
  have k : |a/b| ≤ 1 := by rw [abs_div,abs_of_pos hb]; exact (div_le_one hb).mpr A
  have m : |a-a/b*d| ≤ V*δ := by
    rw [show a-a/b*d = a/b*(b-d) by field_simp,abs_mul,abs_sub_comm b d]
    exact (mul_le_mul_of_nonneg_right k (abs_nonneg _)).trans (by simpa)
  have r : |s/d-a/b| < (R-1)*δ := by
    rw [div_sub' hd.ne',mul_comm d (a/b),abs_div,abs_of_pos hd,div_lt_iff₀ hd]
    linarith only [abs_sub_le s a (a/b*d),e,m,mul_lt_mul_of_pos_right risk h,
      mul_le_mul_of_nonneg_left D (mul_nonneg (sub_nonneg.mpr r1) h.le)]
  linarith only [abs_sub_le (s/d) (a/b) q,r,g]

theorem ratio {s d a b q δ : ℝ} (h : 0 < δ) (D : 7/5 ≤ d) (B : 7/5 ≤ b)
    (A : |a| ≤ b) (e : |s-a| ≤ 322*δ) (f : |d-b| ≤ 323*δ)
    (g : |a/b-q| ≤ δ) : |s/d-q| < 462*δ := by
  exact quotient h D B A e f g (by norm_num) (by norm_num)

theorem guarded {R G W F x q z δ τ : ℝ} (h : 0 < δ) (t : 0 ≤ τ)
    (e : |x-q| < R*δ) (r : |shrinkTau τ q-z| ≤ W*δ)
    (guard : (|q| < τ-G*δ ∧ z = 0) ∨ τ+G*δ < |q|)
    (gr : R ≤ G) (gw : W ≤ G) (fw : R+W ≤ F) :
    |shrinkTau τ x-z| ≤ F*δ ∧ (shrinkTau τ x = 0 ↔ z = 0) := by
  have gr' := mul_le_mul_of_nonneg_right gr h.le
  have gw' := mul_le_mul_of_nonneg_right gw h.le
  constructor
  · linarith only [abs_sub_le (shrinkTau τ x) (shrinkTau τ q) z,
      theia_shrinkTau_lipschitz τ x q t,e,r,mul_le_mul_of_nonneg_right fw h.le]
  have ex := abs_lt.mp e
  rcases guard with ⟨off,rfl⟩ | on
  · have k := abs_lt.mp off
    simp [shrinkTau,show ¬τ < x by linarith,show ¬x < -τ by linarith]
  · have rr := abs_le.mp r
    rcases lt_abs.mp on with pos | neg
    · rw [shrinkTau,if_pos (show τ < q by linarith)] at rr
      rw [shrinkTau,if_pos (show τ < x by linarith)]
      constructor <;> intro hz <;> linarith
    · rw [shrinkTau,if_neg (show ¬τ < q by linarith),
        if_pos (show q < -τ by linarith)] at rr
      rw [shrinkTau,if_neg (show ¬τ < x by linarith),if_pos (show x < -τ by linarith)]
      constructor <;> intro hz <;> linarith

theorem clip {x q z δ τ : ℝ} (h : 0 < δ) (t : 0 ≤ τ)
    (e : |x-q| < 462*δ) (r : |shrinkTau τ q-z| ≤ 512*δ)
    (guard : (|q| < τ-600*δ ∧ z = 0) ∨ τ+600*δ < |q|) :
    |shrinkTau τ x-z| ≤ 1024*δ ∧ (shrinkTau τ x = 0 ↔ z = 0) := by
  exact guarded h t e r guard (by norm_num) (by norm_num) (by norm_num)

/-- The grid center and true output at a particular receiver.
An omitted row uses zero signals and loads, positive leaks, q = z = 0. -/
structure Row (δ τ x z : ℝ) where
  s : ℝ
  d : ℝ
  a : ℝ
  b : ℝ
  q : ℝ
  output : x = shrinkTau τ (s/d)
  exactFloor : 7/5 ≤ d
  gridFloor : 7/5 ≤ b
  load : |a| ≤ b
  signalError : |s-a| ≤ 322*δ
  loadError : |d-b| ≤ 323*δ
  quotientError : |a/b-q| ≤ δ
  rounding : |shrinkTau τ q-z| ≤ 512*δ
  guard : (|q| < τ-600*δ ∧ z = 0) ∨ τ+600*δ < |q|

theorem advance {δ τ x z : ℝ} (h : 0 < δ) (t : 0 ≤ τ) (w : Row δ τ x z) :
    |x-z| ≤ 1024*δ ∧ (x = 0 ↔ z = 0) := by
  rw [w.output]
  exact clip h t (ratio h w.exactFloor w.gridFloor w.load w.signalError
    w.loadError w.quotientError) w.rounding w.guard

/-- Initial rounding need not preserve support. Each later step requires
a guarded enclosure at every receiver, including those omitted as zero. -/
theorem propagate {ι : Type*} (x z : ℕ → ι → ℝ) (δ : ℕ → ℝ) {τ : ℝ}
    (t : 0 ≤ τ) (N : ℕ) (start : ∀ i, |x 0 i-z 0 i| ≤ δ 0)
    (grid : ∀ n < N, 0 < δ n ∧ δ (n+1) = 1024*δ n)
    (rows : ∀ n < N, (∀ i, |x n i-z n i| ≤ δ n) →
      ∀ i, Nonempty (Row (δ n) τ (x (n+1) i) (z (n+1) i))) :
    ∀ n ≤ N, ∀ i, |x n i-z n i| ≤ δ n ∧ (0 < n → (x n i = 0 ↔ z n i = 0)) := by
  intro n hn
  induction n with
  | zero => exact fun i => ⟨start i,fun h => False.elim ((lt_irrefl 0) h)⟩
  | succ n ih =>
    intro i
    have k : n < N := hn
    obtain ⟨w⟩ := rows n k (fun j => (ih k.le j).1) i
    obtain ⟨h,e⟩ := grid n k
    have a := advance h t w
    exact ⟨e.symm ▸ a.1,fun _ => a.2⟩

end
end Genesis.PrecisionLaws
