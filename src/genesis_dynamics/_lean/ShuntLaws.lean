import Genesis.DriftLaws

-- Released under MIT + No Capture License (MITNC-1.1) as described in the file LICENSE.

/-! Conditional E14 shunt bound. The caller supplies the receiver
decomposition in the predicted orientation and a unique pair decoder.
There is no invariant-neighborhood assumption hidden in the row estimate. -/
namespace Genesis.ShuntLaws
open Genesis.DriftLaws Genesis.Core.Substrate
noncomputable section

def threshold : ℝ := 1/1048576
def cap : ℝ := 16/11 + 64 + 17

/-- p and q are the two productive signed products, r the other six.
Their orientation is relative to the predicted successor sign. -/
structure Row (a e y : ℝ) : Prop where
  decompose : ∃ (p q d : ℝ) (r : Fin 6 → ℝ),
    a^3 ≤ p ∧ a^3 ≤ q ∧ (∀ i, -e ≤ r i) ∧ 0 < d ∧ d ≤ cap ∧
    y = shrinkTau threshold (8*(p + q + ∑ i, r i)/d)

theorem floor_bound {a e y u : ℝ} (row : Row a e y) (hu : 0 ≤ u)
    (margin : (threshold + u)*cap < 16*a^3 - 48*e) : u < y := by
  obtain ⟨p,q,d,r,hp,hq,hr,hd,hc,rfl⟩ := row.decompose
  have sum : -6*e ≤ ∑ i, r i := by
    calc
      _ = ∑ _i : Fin 6, -e := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ => hr i
  have t : 0 ≤ threshold + u := add_nonneg (by unfold threshold; norm_num) hu
  have s : threshold + u < 8*(p + q + ∑ i, r i)/d := by
    apply (lt_div_iff₀ hd).mpr
    linarith [mul_le_mul_of_nonneg_left hc t]
  rw [shrinkTau, if_pos (by linarith)]
  linarith

theorem margins :
    threshold*cap < 16*(1/2:ℝ)^3 - 48*(1/32) ∧
    (threshold + 1/100)*cap < 16*(1/2:ℝ)^3 - 48*(1/100) := by
  norm_num [threshold,cap]

/-- y t f k is the measured coordinate k at tick t oriented according to
frame f. Uniqueness above e is supplied independently at every tick. -/
theorem locked (q : ℕ → Frame) (y : ℕ → Frame → Fin 8 → ℝ)
    {a e : ℝ} (he : 0 ≤ e) (margin : (threshold + e)*cap < 16*a^3 - 48*e)
    (initial : valid (q 0).2 = true)
    (unique : ∀ t f, valid f.2 = true → (∀ i, e < y t f i) → q t = f)
    (rowsAt : ∀ t, valid (q t).2 = true →
      ∀ i, Row a e (y (t+1) (step (q t)) i)) (n : ℕ) :
    q n = step^[n] (q 0) ∧ (entry (q n).2).speed = (entry (q 0).2).speed := by
  have path : ∀ t, q t = step^[t] (q 0) := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      have h : valid (q t).2 = true := by rw [ih]; exact (quotient _ initial t).1
      rw [Function.iterate_succ_apply', ← ih]
      exact unique _ _ (transitions h).1 (fun i => floor_bound (rowsAt t h i) he margin)
  exact ⟨path n, by rw [path n]; exact (quotient _ initial n).2.1⟩

end
end Genesis.ShuntLaws
