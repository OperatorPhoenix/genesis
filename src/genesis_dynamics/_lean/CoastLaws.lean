import Genesis.ReturnLaws

-- Released under MIT + No Capture License (MITNC-1.1) as described in the file LICENSE.

/-! Bounded coasting with no pairwise derivative control. A block is
twenty scalar steps, hence forty original ticks. -/
namespace Genesis.CoastLaws
open Genesis.ReturnLaws Filter Topology
noncomputable section

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : E →L[ℝ] E} {T : E → E} {w : E} {r : ℝ}
    (sm : ∀ v, ‖(P^6) v‖ ≤ 1/2 * ‖v‖)
    (tot : ∀ v, size P 6 v ≤ 40*‖v‖)
    (err : ∀ v, ‖v‖ ≤ r → ‖T (w+v)-w-P v‖ ≤ r/4000)
include sm tot err

theorem inward {x : E} (hx : size P 6 (x-w) ≤ r) :
    size P 6 (T x-w) ≤ 399/400*r := by
  have e := err (x-w) ((lower P (by decide : 0 < 6) _).trans hx)
  rw [add_sub_cancel] at e
  have h := triangle P (N := 6) (T x-w-P (x-w)) (P (x-w))
  rw [sub_add_cancel] at h
  linarith only [hx,e,h,tot (T x-w-P (x-w)),tot (x-w),sm (x-w),
    telescope P (N := 6) (x-w)]

theorem trap {x : E} (hx : size P 6 (x-w) ≤ r) (n : ℕ) :
    size P 6 (T^[n] x-w) ≤ r := by
  have hr := (norm_nonneg (x-w)).trans ((lower P (by decide : 0 < 6) _).trans hx)
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    linarith only [inward sm tot err ih,hr]

theorem bounded {x : E} (entry : 40*‖x-w‖ ≤ r) (n : ℕ) :
    ‖T^[n] x-w‖ ≤ r :=
  (lower P (by decide : 0 < 6) _).trans (trap sm tot err ((tot _).trans entry) n)
end

theorem drift (X : ℕ → ℝ) (C : ℝ)
    (h : ∀ᶠ t : ℕ in atTop, |X t + (t : ℝ)/20| ≤ C) :
    Tendsto (fun t : ℕ => (X t-X 0)/(t : ℝ)) atTop (𝓝 (-1/20)) := by
  have lim (a : ℝ) : Tendsto (fun t : ℕ => a/(t : ℝ) + -1/20) atTop (𝓝 (-1/20)) := by
    have l : Tendsto (fun t : ℕ => a/(t : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using l.add (tendsto_const_nhds (x := (-1/20 : ℝ)))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (lim (-C-X 0)) (lim (C-X 0))
  · filter_upwards [h,eventually_gt_atTop 0] with t ht pos
    have hp : (0:ℝ) < t := by exact_mod_cast pos
    field_simp
    linarith [(abs_le.mp ht).1]
  · filter_upwards [h,eventually_gt_atTop 0] with t ht pos
    have hp : (0:ℝ) < t := by exact_mod_cast pos
    field_simp
    linarith [(abs_le.mp ht).2]

theorem speed (X : ℕ → ℝ) (start : ℕ) (C : ℝ)
    (track : ∀ n j : ℕ, j < 40 → |X (start+40*n+j) + 2*(n:ℝ)| ≤ C) :
    Tendsto (fun t : ℕ => (X t-X 0)/(t : ℝ)) atTop (𝓝 (-1/20)) := by
  apply drift X (C + start/20 + 2)
  filter_upwards [eventually_ge_atTop start] with t ht
  let n := (t-start)/40
  let j := (t-start)%40
  have hj : j < 40 := Nat.mod_lt _ (by decide)
  have split : start+40*n+j=t := by unfold n j; omega
  have tr := track n j hj
  rw [split] at tr
  have eq : (start:ℝ)+40*n+j=t := by exact_mod_cast split
  have hj' : (j:ℝ) < 40 := by exact_mod_cast hj
  rw [abs_le] at *
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) start,Nat.cast_nonneg (α := ℝ) j]

/-- A uniform bound for each within-block observation on the chart
suffices. The transient and tie choices within the bound are arbitrary. -/
theorem coasting {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : E →L[ℝ] E} {T : E → E} {w x : E} {r : ℝ}
    (sm : ∀ v, ‖(P^6) v‖ ≤ 1/2 * ‖v‖)
    (tot : ∀ v, size P 6 v ≤ 40*‖v‖)
    (err : ∀ v, ‖v‖ ≤ r → ‖T (w+v)-w-P v‖ ≤ r/4000)
    (entry : 40*‖x-w‖ ≤ r) (X : ℕ → ℝ) (start : ℕ)
    (read : Fin 40 → E → ℝ) (C : ℝ)
    (within : ∀ j y, ‖y-w‖ ≤ r → |read j y| ≤ C)
    (frame : ∀ (n : ℕ) (j : Fin 40),
      X (start+40*n+j.val) = read j (T^[n] x) - 2*(n:ℝ)) :
    Tendsto (fun t : ℕ => (X t-X 0)/(t : ℝ)) atTop (𝓝 (-1/20)) := by
  apply speed X start C
  intro n j hj
  rw [frame n ⟨j,hj⟩,sub_add_cancel]
  exact within _ _ (bounded sm tot err entry n)

end
end Genesis.CoastLaws
