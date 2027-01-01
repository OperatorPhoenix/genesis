import Genesis.EdgeLaws

-- Released under MIT + No Capture License (MITNC-1.1) as described in the file LICENSE.

/-! Maximal-speed observers on the plane. No sign restriction is
required for the causal statement. Metric estimates are conditional
on the indicated invariant-domain bounds. -/
namespace Genesis.ProfileLaws
open Genesis.PlaneLaws Genesis.EdgeLaws
open scoped NNReal
noncomputable section

theorem line_cone {f g : ℤ → ℝ} {i : ℤ}
    (agree : ∀ x, i-2 ≤ x → x ≤ i+2 → f x = g x) : line f i = line g i := by
  unfold line
  rw [agree _ (by omega) (by omega),agree _ (by omega) (by omega),
      agree _ (by omega) (by omega),agree _ (by omega) (by omega),agree _ (by omega) (by omega)]

theorem cone (p q : Four) (t : ℕ) (i j : ℤ)
    (agree : ∀ x y, i-2*t ≤ x → x ≤ i+2*t → j-2*t ≤ y → y ≤ j+2*t →
      p.1 x y = q.1 x y) :
    (update^[4*t] p).1 i j = (update^[4*t] q).1 i j := by
  induction t generalizing i j with
  | zero => exact agree i j (by simp) (by simp) (by simp) (by simp)
  | succ t ih =>
    rw [Nat.mul_succ,Nat.add_comm (4*t) 4,Function.iterate_add_apply,
        Function.iterate_add_apply,four_ticks,four_ticks]
    unfold full tr axis
    apply line_cone
    intro y hy ky
    apply line_cone
    intro x hx kx
    apply ih
    intro u v hu ku hv kv
    apply agree <;> omega

/-- Query (i,j) in backward coordinates. Its entire initial dependency
rectangle stays below (i,j) in these coordinates. -/
theorem leading (p q : Four) (I J : ℤ)
    (same : ∀ u v, u ≤ I → v ≤ J → p.1 (-u) (-v) = q.1 (-u) (-v))
    (i j : ℤ) (hi : i ≤ I) (hj : j ≤ J) (t : ℕ) :
    (update^[4*t] p).1 (2*t-i) (2*t-j) = (update^[4*t] q).1 (2*t-i) (2*t-j) := by
  apply cone
  intro x y hx _ hy _
  simpa using same (-x) (-y) (by omega) (by omega)

theorem behind (p q : Four) (d : ℤ)
    (only : ∀ x y, x ≠ -d ∨ y ≠ -d → p.1 x y = q.1 x y)
    (i j : ℤ) (front : i < d ∨ j < d) (t : ℕ) :
    (update^[4*t] p).1 (2*t-i) (2*t-j) = (update^[4*t] q).1 (2*t-i) (2*t-j) := by
  apply leading p q i j _ i j le_rfl le_rfl
  intro x y hx hy
  apply only
  omega

theorem contract {X : Type*} [MetricSpace X] [CompleteSpace X]
    (T : X → X) (p : X) {r : ℝ} (hr : 0 < r)
    (lip : LipschitzOnWith (91/100 : ℝ≥0) T (Metric.closedBall p r))
    (center : dist (T p) p ≤ 9/100*r) :
    ∃ q ∈ Metric.closedBall p r, T q = q ∧
      ∀ x ∈ Metric.closedBall p r, ∀ n : ℕ,
       T^[n] x ∈ Metric.closedBall p r ∧ dist (T^[n] x) q ≤ (91/100:ℝ)^n * dist x q := by
  let s := Metric.closedBall p r
  have start : p ∈ s := Metric.mem_closedBall_self hr.le
  have bound (x y : X) (a : x ∈ s) (b : y ∈ s) :
      dist (T x) (T y) ≤ 91/100 * dist x y := by
    have e := lip.dist_le_mul x a y b
    norm_num at e
    exact e
  have into : Set.MapsTo T s s := by
    intro x hx
    have k := bound x p hx start
    have e := Metric.mem_closedBall.mp hx
    exact Metric.mem_closedBall.mpr (by linarith [dist_triangle (T x) (T p) p])
  have c : ContractingWith (91/100 : ℝ≥0) (into.restrict T s s) :=
    ⟨by norm_num,lip.mapsToRestrict into⟩
  obtain ⟨q,hq,f,_⟩ := ContractingWith.exists_fixedPoint'
    Metric.isClosed_closedBall.isComplete into c start (edist_ne_top _ _)
  refine ⟨q,hq,f,?_⟩
  intro x hx n
  induction n with
  | zero => simpa
  | succ n ih =>
    have h := bound _ _ ih.1 hq
    rw [show T q = q from f] at h
    rw [Function.iterate_succ_apply',pow_succ',mul_assoc]
    exact ⟨into ih.1,h.trans (mul_le_mul_of_nonneg_left ih.2 (by norm_num))⟩

theorem response {p q u v w z a b : ℝ} 
    (e : |u-p| ≤ 1/10^10) (f : |v-q| ≤ 1/10^10)
    (g : |w-z| ≤ 1/10^10)
    (d : 441/10^10 ≤ p-q)
    (t : p-q-z+b ≤ -101/10^10)
    {vac : ℝ} (h : vac ∈ Set.Icc a b) :
    0 < u-v ∧ u-v-w+vac < 0 := by
  obtain ⟨l,k⟩ := h
  obtain ⟨e1,e2⟩ := abs_le.mp e
  obtain ⟨f1,f2⟩ := abs_le.mp f
  obtain ⟨g1,g2⟩ := abs_le.mp g
  constructor <;> linarith

end
end Genesis.ProfileLaws
