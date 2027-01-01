import Genesis.CarryLaws

-- Released under MIT + No Capture License (MITNC-1.1) as described in the file LICENSE.

/-! Conditional reduced law. No hypothesis that the medium or the
nonzero stationary reference exists for particular autonomous rows. -/
noncomputable section
namespace Genesis.ReferenceLaws
open Genesis.CarryLaws

abbrev Pair := ℝ × ℝ
def norm2 (v : Pair) := v.1^2 + v.2^2
def det (u v : Pair) := u.1*v.2-u.2*v.1
def act (b d : ℝ) (v : Pair) : Pair := ((6*v.1-b*v.2)/d,(b*v.1+6*v.2)/d)

theorem gain (b d : ℝ) (v : Pair) :
    norm2 (act b d v) = (36+b^2)*norm2 v/d^2 := by
  simp only [norm2,act]
  ring

theorem ratio (b d : ℝ) (r w : Pair) (hr : 0 < norm2 r) :
    norm2 (act b d w) = (norm2 (act b d r) / norm2 r)*norm2 w := by
  rw [gain,gain]
  field_simp

theorem fixed_iff (b d : ℝ) (r : Pair) (hr : 0 < norm2 r) (hd : 0 < d) :
    norm2 (act b d r) = norm2 r ↔ d^2 = 36+b^2 := by
  rw [gain,div_eq_iff (by positivity : d^2 ≠ 0),mul_comm (norm2 r),
    mul_left_inj' hr.ne',eq_comm]

theorem cross (b d : ℝ) (r : Pair) :
    det r (act b d r) = b*norm2 r/d := by
  simp only [det,act,norm2]
  ring

/-- The angle readout cancels even a time-dependent positive denominator
if normalized by both the previous and the new radius. -/
theorem read_angle (b d : ℝ) (r : Pair) (hr : 0 < norm2 r) (hd : 0 < d) :
    det r (act b d r) / Real.sqrt (norm2 r * norm2 (act b d r)) =
      b / Real.sqrt (36+b^2) := by
  rw [cross,gain, show norm2 r * ((36 + b^2) * norm2 r / d^2) =
    (norm2 r/d)^2*(36+b^2) by ring,Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (div_pos hr hd).le]
  field_simp

theorem fixed_read (b d : ℝ) (r : Pair) (hr : 0 < norm2 r) (hd : 0 < d)
    (h : norm2 (act b d r) = norm2 r) :
    det r (act b d r) / norm2 r = b / Real.sqrt (36+b^2) := by
  simpa only [h,← sq,Real.sqrt_sq hr.le] using read_angle b d r hr hd

variable {I : Type} [Fintype I]

def update (l k : Equiv.Perm I) (b d : I → ℝ) (z : Wave I) : Wave I :=
  (fun i => (act (b i) (d i) (z.1 (l i),z.2 (k i))).1,
   fun i => (act (b i) (d i) (z.1 (l i),z.2 (k i))).2)

theorem conserved (l k : Equiv.Perm I) (b d : I → ℝ) (z : Wave I)
    (r : I → Pair) (hr : ∀ i, 0 < norm2 (r i))
    (h : ∀ i, norm2 (act (b i) (d i) (r i)) = norm2 (r i)) :
    energy (update l k b d z) = energy z := by
  have e (i : I) (w : Pair) : norm2 (act (b i) (d i) w) = norm2 w := by
    rw [ratio _ _ (r i) w (hr i),h i,div_self (hr i).ne',one_mul]
  calc
    _ = ∑ i, (z.1 (l i)^2 + z.2 (k i)^2) :=
      Finset.sum_congr rfl (fun i _ => e i (z.1 (l i),z.2 (k i)))
    _ = _ := by
      unfold energy
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib,
        Equiv.sum_comp l (fun i => z.1 i ^ 2),Equiv.sum_comp k (fun i => z.2 i ^ 2)]


/-- Outside the stationary sector each local gain error is weighted by
incoming wave energy. Opposing errors can cancel in the global sum. -/
theorem drift (l k : Equiv.Perm I) (b d : I → ℝ) (z : Wave I)
    (r : I → Pair) (hr : ∀ i, 0 < norm2 (r i)) :
    energy (update l k b d z) - energy z =
    ∑ i, (norm2 (act (b i) (d i) (r i))/norm2 (r i) - 1) *
      (z.1 (l i)^2 + z.2 (k i)^2) := by
  have h : energy z = ∑ i, (z.1 (l i)^2 + z.2 (k i)^2) := by
    unfold energy
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,
      Equiv.sum_comp l (fun i => z.1 i^2),Equiv.sum_comp k (fun i => z.2 i^2)]
  rw [h,energy,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [sub_mul,one_mul]
  exact congrArg (fun t => t - (z.1 (l i)^2 + z.2 (k i)^2))
    (ratio (b i) (d i) (r i) (z.1 (l i),z.2 (k i)) (hr i))

end Genesis.ReferenceLaws
