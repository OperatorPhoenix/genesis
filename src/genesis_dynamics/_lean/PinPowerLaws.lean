import Genesis.TailLaws

-- Released under MIT + No Capture License (MITNC-1.1) as described in the file LICENSE.

/-! Period-sixteen clock comparisons. The nonlinear interval bounds are
inputs to the comparison. No symmetry is assumed of the difference. -/
noncomputable section
namespace Genesis.PinPowerLaws
open Filter Topology

theorem rigidity (u v d : ℝ) (h : u ≤ 0.08*max u v)
    (g : v ≤ 0.3*v+0.04*u+50000*d) (p : 0 ≤ v) :
    u ≤ 0.08*v ∧ v ≤ 72000*d := by
  have a : u ≤ 0.08*v := by
    rcases le_total u v with k|k
    · rwa [max_eq_right k] at h
    · rw [max_eq_left k] at h
      linarith
  exact ⟨a, by linarith⟩

/-- A looser interior law, for comparison over the wider interval. -/
theorem wider (u v d : ℝ) (h : u ≤ 0.08*max u v)
    (g : v ≤ 0.344*v+0.04*u+48300*d) (p : 0 ≤ v) :
    u ≤ 0.08*v ∧ v ≤ 74000*d := by
  have a : u ≤ 0.08*v := by
    rcases le_total u v with k|k
    · rwa [max_eq_right k] at h
    · rw [max_eq_left k] at h
      linarith
  exact ⟨a, by linarith⟩

variable {X : Type} [NormedAddCommGroup X]

theorem vanish (x : ℕ → X) (a : ∀ i, ‖x i‖ ≤ ‖x (i+2)‖)
    (b : Tendsto x atTop (𝓝 0)) (i : ℕ) : x i=0 := by
  by_contra h
  obtain ⟨N,k⟩ := eventually_atTop.1 (b.eventually (Metric.ball_mem_nhds _ (norm_pos_iff.mpr h)))
  have m (n : ℕ) : ‖x i‖ ≤ ‖x (i+2*n)‖ := by
    induction n with
    | zero => simp
    | succ n ih => rw [show i+2*(n+1)=i+2*n+2 by omega]; exact ih.trans (a _)
  have t := k (i+2*N) (by omega)
  rw [dist_zero_right] at t
  exact (m N).not_gt t

theorem inband (x : ℕ → X) (a : ∀ i, x (i+2)+x i=0)
    (b : Tendsto x atTop (𝓝 0)) (i : ℕ) : x i=0 := by
  apply vanish x _ b i
  intro j
  rw [eq_neg_of_add_eq_zero_left (a j),norm_neg]

variable [NormedSpace ℝ X]

theorem stable (x : ℕ → X) (M : X →L[ℝ] X) (r : ℝ) (hr : |r| ≤ 1)
    (sq : ∀ n, M (M (x n)) = r • x n)
    (rec : ∀ n, M (x (n+2)+x n)=(1+r) • x (n+1))
    (b : Tendsto x atTop (𝓝 0)) (i : ℕ) : x (i+1)=M (x i) := by
  let e := fun n => x (n+1)-M (x n)
  have step (n : ℕ) : e n=M (e (n+1)) := by
    have a := rec n
    rw [map_add] at a
    unfold e
    rw [map_sub,sq,eq_sub_of_add_eq a]
    module
  have t : Tendsto e atTop (𝓝 0) := by
    simpa [Function.comp_def,e] using
      (b.comp (tendsto_add_atTop_nat 1)).sub ((M.continuous.tendsto 0).comp b)
  apply sub_eq_zero.mp
  apply vanish e _ t i
  intro j
  have s : e j=r • e (j+2) := by
    rw [step j,step (j+1)]
    unfold e
    simp only [map_sub,sq,map_smul,smul_sub]
  rw [s,norm_smul,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) hr

/-- J is the two-slot time shift. These are the three real projections. -/
theorem split (J : X →ₗ[ℝ] X) (x : X) (h : J (J (J (J x)))=x) :
    let a := (1/4:ℝ) • (x+J x+J (J x)+J (J (J x)))
    let b := (1/2:ℝ) • (x-J (J x))
    let d := (1/4:ℝ) • (x-J x+J (J x)-J (J (J x)))
    x=a+b+d ∧ J a=a ∧ J (J b)= -b ∧ J d= -d := by
  simp only [map_smul,map_add,map_sub,h]
  refine ⟨?_,?_,?_,?_⟩ <;> module

open Genesis.TailLaws in
theorem factors : ((3:ℝ)/5)*(1+4*(1/6:ℝ)^2)=4*(1/6:ℝ) ∧
    (3:ℝ)/5*(1+2*c^2)=2*c ∧ |4*(1/6:ℝ)^2|<1 ∧ |2*c^2|<1 := by
  refine ⟨by norm_num, gap.1,by norm_num, ?_⟩
  change |ratio| < 1
  rw [abs_of_pos gap.2.1]
  exact gap.2.2

theorem select (x : ℕ → X) (L : X →L[ℝ] X) (c k : ℝ)
    (sq : ∀ n, L (L (x n))=k • x n)
    (a : ∀ n, (3/5:ℝ) • (x (n+2)+x n)=L (x (n+1)))
    (factor : (3:ℝ)/5*(1+k*c^2)=k*c) (small : |k*c^2|<1)
    (b : Tendsto x atTop (𝓝 0)) (i : ℕ) : x (i+1)=c • L (x i) := by
  apply stable x (c • L) _ small.le _ _ b i
  · intro n
    simp only [smul_apply,map_smul,sq]
    module
  · intro n
    have m := congrArg L (a n)
    rw [map_smul,sq] at m
    change c • L (x (n+2)+x n) = _
    apply smul_right_injective X (by norm_num : (3:ℝ)/5 ≠ 0)
    dsimp only
    rw [smul_comm,m,smul_smul,smul_smul,factor,mul_comm c]

end Genesis.PinPowerLaws
