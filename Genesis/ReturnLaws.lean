import Mathlib

-- Released under MIT + No Capture License (MITNC-1.1) as described in the file LICENSE.

/-! Adapted contraction for a return on a fixed profile chart.
The derivative, power bounds and chart validity are external inputs. -/
namespace Genesis.ReturnLaws
noncomputable section
open Filter Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (M : E →L[ℝ] E)

def size (N : ℕ) (v : E) : ℝ := ∑ j ∈ Finset.range N, ‖(M^j) v‖

variable {N : ℕ}

theorem lower (hN : 0 < N) (v : E) : ‖v‖ ≤ size M N v := by
  simpa [size] using Finset.single_le_sum (f := fun j : ℕ => ‖(M^j) v‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr hN)

theorem triangle (v w : E) : size M N (v+w) ≤ size M N v + size M N w := by
  unfold size
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by rw [map_add]; exact norm_add_le _ _

theorem telescope (v : E) :
    size M N (M v) + ‖v‖ = size M N v + ‖(M^N) v‖ := by
  let f := fun j : ℕ => ‖(M^j) v‖
  have h := Finset.sum_range_succ' f N
  rw [Finset.sum_range_succ f N] at h
  simpa [size, f, pow_succ] using h.symm

variable {M} {T : E → E} {p : E} {D : E → E →L[ℝ] E}
  {R B L ε κ : ℝ}
  (hN : 0 < N) (hB : 0 ≤ B) (hk : κ < 1)
  (margin : (1-κ)*B ≤ 1-L-B*ε)
  (der : ∀ x ∈ Metric.closedBall p R,
    HasFDerivWithinAt T (D x) (Metric.closedBall p R) x)
  (err : ∀ x ∈ Metric.closedBall p R, ‖D x - M‖ ≤ ε)
  (small : ∀ v, ‖(M^N) v‖ ≤ L * ‖v‖)
  (bound : ∀ v, size M N v ≤ B * ‖v‖)
include hB hk margin der err small bound

theorem adapt {x y : E} (hx : ‖x-p‖ ≤ R) (hy : ‖y-p‖ ≤ R) :
    size M N (T x - T y) ≤ κ * size M N (x-y) := by
  have e := (convex_closedBall p R).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    der err (Metric.mem_closedBall.mpr (by rwa [dist_eq_norm] : dist y p ≤ _))
      (Metric.mem_closedBall.mpr (by rwa [dist_eq_norm] : dist x p ≤ _))
  have t := triangle M (N := N) (T x - T y - M (x-y)) (M (x-y))
  rw [sub_add_cancel] at t
  have u := mul_le_mul_of_nonneg_left e hB
  have w := mul_le_mul_of_nonneg_left (bound (x-y)) (sub_nonneg.mpr hk.le)
  have z := mul_le_mul_of_nonneg_right margin (norm_nonneg (x-y))
  linarith only [t,u,w,z,bound (T x - T y - M (x-y)),telescope M (N := N) (x-y),small (x-y),
    bound (x-y),norm_nonneg (x-y)]

variable (hR : 0 ≤ R) (k0 : 0 ≤ κ) (res : B * ‖T p - p‖ ≤ (1-κ)*R)
include hN hR k0 res

theorem trap {x : E} (hx : size M N (x-p) ≤ R) :
    size M N (T x-p) ≤ R := by
  have k := adapt hB hk margin der err small bound ((lower M hN _).trans hx)
    (show ‖p-p‖ ≤ R by simpa using hR)
  have t := triangle M (N := N) (T x-T p) (T p-p)
  rw [sub_add_sub_cancel] at t
  linarith only [t,k,mul_le_mul_of_nonneg_left hx k0,res,bound (T p-p)]

theorem stays {x : E} (hx : size M N (x-p) ≤ R) (n : ℕ) :
    size M N (T^[n] x-p) ≤ R := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact trap hN hB hk margin der err small bound hR k0 res ih

theorem decay {x y : E} (hx : size M N (x-p) ≤ R)
    (hy : size M N (y-p) ≤ R) (n : ℕ) :
    size M N (T^[n] x - T^[n] y) ≤ size M N (x-y) * (κ)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',pow_succ,
        ← mul_assoc,mul_comm _ (κ : ℝ)]
    exact (adapt hB hk margin der err small bound
      ((lower M hN _).trans (stays hN hB hk margin der err small bound hR k0 res hx n))
      ((lower M hN _).trans (stays hN hB hk margin der err small bound hR k0 res hy n))).trans
        (mul_le_mul_of_nonneg_left ih k0)

theorem attracting [CompleteSpace E] :
    ∃ q, size M N (q-p) ≤ R ∧ T q = q ∧
      ∀ x, size M N (x-p) ≤ R → ∀ n : ℕ,
        ‖T^[n] x-q‖ ≤ size M N (x-q) * (κ)^n := by
  have hp : size M N (p-p) ≤ R := by simpa [size] using hR
  have hc : CauchySeq (fun n : ℕ => T^[n] p) := by
    apply cauchySeq_of_le_geometric (κ) (size M N (p-T p)) hk
    intro n
    rw [dist_eq_norm, Function.iterate_succ_apply]
    exact (lower M hN _).trans (decay hN hB hk margin der err small bound hR k0 res hp
      (trap hN hB hk margin der err small bound hR k0 res hp) n)
  obtain ⟨q,hq⟩ := cauchySeq_tendsto_of_complete hc
  have hs : Continuous (fun x => size M N (x-p)) := by
    unfold size
    exact continuous_finsetSum _ fun i _ =>
      ((M^i).continuous.comp (continuous_id.sub continuous_const)).norm
  have hq' : size M N (q-p) ≤ R :=
    le_of_tendsto (hs.continuousAt.tendsto.comp hq)
      (Eventually.of_forall (stays hN hB hk margin der err small bound hR k0 res hp))
  have inside (n : ℕ) : T^[n] p ∈ Metric.closedBall p R := by
    rw [Metric.mem_closedBall,dist_eq_norm]
    exact (lower M hN _).trans (stays hN hB hk margin der err small bound hR k0 res hp n)
  have hfix : T q = q := by
    have hd := (der q (Metric.mem_closedBall.mpr (by
      rw [dist_eq_norm]; exact (lower M hN _).trans hq'))).continuousWithinAt
    have lim := hd.tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hq,Eventually.of_forall inside⟩)
    apply tendsto_nhds_unique lim
    simpa [Function.comp_def, Function.iterate_succ_apply'] using
      hq.comp (tendsto_add_atTop_nat 1)
  refine ⟨q,hq',hfix,fun x hx n => ?_⟩
  have k := decay hN hB hk margin der err small bound hR k0 res hx hq' n
  rw [Function.iterate_fixed hfix] at k
  exact (lower M hN _).trans k

omit hN hB hk margin der err small bound hR k0 res in
theorem resting [CompleteSpace E]
    (derivative : ∀ x ∈ Metric.closedBall p (1/10^10),
      HasFDerivWithinAt T (D x) (Metric.closedBall p (1/10^10)) x)
    (error : ∀ x ∈ Metric.closedBall p (1/10^10), ‖D x-M‖ ≤ 1/10000)
    (terminal : ∀ v, ‖(M^25) v‖ ≤ 2/5 * ‖v‖)
    (total : ∀ v, size M 25 v ≤ 50 * ‖v‖)
    (center : ‖T p-p‖ ≤ 1/10^14) :
    ∃ q, size M 25 (q-p) ≤ 1/10^10 ∧ T q = q ∧
      ∀ x, size M 25 (x-p) ≤ 1/10^10 → ∀ n : ℕ,
        ‖T^[n] x-q‖ ≤ size M 25 (x-q) * (993/1000)^n := by
  exact attracting (κ := 993/1000) (by decide) (by norm_num) (by norm_num)
    (by norm_num) derivative error terminal total (by norm_num) (by norm_num) (by linarith)

omit hN hB hk margin der err small bound hR k0 res in
/-- Raw outward contributions of the isolated pair, before receiver normalization. -/
theorem outward (x₀ x₁ x₂ y₁ y₃ : ℝ) :
    (8*x₀*x₂*y₃ - 8*x₀*x₁*y₁, 8*x₂*x₂*y₃ - 8*x₁*x₂*y₁) =
    (8*x₀*(x₂*y₃-x₁*y₁),8*x₂*(x₂*y₃-x₁*y₁)) := by
  apply Prod.ext <;> dsimp <;> ring

omit hN hB hk margin der err small bound hR k0 res in
theorem pulse (x y : Fin 4 → ℝ) (u v : ℝ) :
    let a := Function.update x 3 (x 3 + u)
    let b := Function.update y 3 (y 3 + v)
    (a 0,a 1,b 0,b 1) = (x 0,x 1,y 0,y 1) ∧
      a 2*b 3-a 1*b 1 = x 2*y 3-x 1*y 1+x 2*v := by
  simp [Function.update,show (0 : Fin 4) ≠ 3 by decide,show (1 : Fin 4) ≠ 3 by decide,
    show (2 : Fin 4) ≠ 3 by decide]
  ring

end
end Genesis.ReturnLaws
