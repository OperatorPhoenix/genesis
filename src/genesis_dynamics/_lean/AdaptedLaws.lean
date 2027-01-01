import Genesis.ReturnLaws

-- Released under MIT + No Capture License (MITNC-1.1) as described in the file LICENSE.

/-! Adapted contraction for a return on a fixed profile chart.
The derivative, power bounds and chart validity are external inputs. -/
namespace Genesis.AdaptedLaws
noncomputable section
open Filter Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (M : E →L[ℝ] E)

def size (v : E) : ℝ := Genesis.ReturnLaws.size M 8 v

theorem lower (v : E) : ‖v‖ ≤ size M v := by
  exact Genesis.ReturnLaws.lower M (by decide : 0 < 8) v

theorem triangle (v w : E) : size M (v+w) ≤ size M v + size M w := by
  exact Genesis.ReturnLaws.triangle M (N := 8) v w

theorem telescope (v : E) :
    size M (M v) + ‖v‖ = size M v + ‖(M^8) v‖ := by
  exact Genesis.ReturnLaws.telescope M (N := 8) v

variable {M} {T : E → E} {p : E} {D : E → E →L[ℝ] E}
  (der : ∀ x ∈ Metric.closedBall p (1/10^20),
    HasFDerivWithinAt T (D x) (Metric.closedBall p (1/10^20)) x)
  (err : ∀ x ∈ Metric.closedBall p (1/10^20), ‖D x - M‖ ≤ 1/4000)
  (small : ∀ v, ‖(M^8) v‖ ≤ 2/5 * ‖v‖)
  (bound : ∀ v, size M v ≤ 36 * ‖v‖)
include der err small bound

theorem adapt {x y : E} (hx : ‖x-p‖ ≤ 1/10^20) (hy : ‖y-p‖ ≤ 1/10^20) :
    size M (T x - T y) ≤ 123/125 * size M (x-y) := by
  exact Genesis.ReturnLaws.adapt (κ := 123/125) (by norm_num) (by norm_num) (by norm_num)
    der err small bound hx hy

variable (res : ‖T p - p‖ ≤ 1/10^26)
include res

theorem trap {x : E} (hx : size M (x-p) ≤ 1/10^20) :
    size M (T x-p) ≤ 1/10^20 := by
  exact Genesis.ReturnLaws.trap (by decide : 0 < 8) (κ := 123/125) (by norm_num) (by norm_num) (by norm_num)
    der err small bound (by norm_num) (by norm_num) (by linarith) hx

theorem stays {x : E} (hx : size M (x-p) ≤ 1/10^20) (n : ℕ) :
    size M (T^[n] x-p) ≤ 1/10^20 := by
  exact Genesis.ReturnLaws.stays (by decide : 0 < 8) (κ := 123/125) (by norm_num) (by norm_num) (by norm_num)
    der err small bound (by norm_num) (by norm_num) (by linarith) hx n

theorem decay {x y : E} (hx : size M (x-p) ≤ 1/10^20)
    (hy : size M (y-p) ≤ 1/10^20) (n : ℕ) :
    size M (T^[n] x - T^[n] y) ≤ size M (x-y) * (123/125)^n := by
  exact Genesis.ReturnLaws.decay (by decide : 0 < 8) (κ := 123/125) (by norm_num) (by norm_num) (by norm_num)
    der err small bound (by norm_num) (by norm_num) (by linarith) hx hy n

theorem attracting [CompleteSpace E] :
    ∃ q, size M (q-p) ≤ 1/10^20 ∧ T q = q ∧
      ∀ x, size M (x-p) ≤ 1/10^20 → ∀ n : ℕ,
        ‖T^[n] x-q‖ ≤ size M (x-q) * (123/125)^n := by
  exact Genesis.ReturnLaws.attracting (by decide : 0 < 8) (κ := 123/125) (by norm_num) (by norm_num) (by norm_num)
    der err small bound (by norm_num) (by norm_num) (by linarith)

end
end Genesis.AdaptedLaws
