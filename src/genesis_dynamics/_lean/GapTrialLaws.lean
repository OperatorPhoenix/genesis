import Mathlib

-- Released under MIT + No Capture License (MITNC-1.1) as described in the file LICENSE.

/-! Compact perturbations of the free gap on real Hilbert spaces.
The existence of trial vectors for a specific clock requires separate data. -/
noncomputable section
namespace Genesis.GapTrialLaws
open Filter Topology
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

theorem lower (x y : X) (h : ‖y‖ ≤ ‖x‖) :
    0.1568*‖x‖^2 ≤ 2*‖(0.72:ℝ) • y - x‖^2 := by
  have e := norm_sub_norm_le x ((0.72:ℝ) • y)
  rw [norm_sub_rev, norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 0.72)] at e
  have t := pow_le_pow_left₀ (show 0 ≤ 0.28*‖x‖ by positivity)
    (show 0.28*‖x‖ ≤ ‖(0.72:ℝ) • y-x‖ by linarith) 2
  linarith

theorem control (B : X →L[ℝ] X) (sym : ∀ x y, inner ℝ (B x) y=inner ℝ x (B y))
    (pos : ∀ x, 0 ≤ inner ℝ x (B x)) (x : X) :
    ‖B x‖^2 ≤ (‖B‖+1)*inner ℝ x (B x) := by
  let c := ‖B‖+1
  have h := pos (c • x-B x)
  rw [map_sub,map_smul,inner_sub_left,inner_sub_right,inner_sub_right,
    real_inner_smul_left,real_inner_smul_left,real_inner_smul_right,real_inner_smul_right,
    ← sym x (B x),real_inner_self_eq_norm_sq] at h
  have p := real_inner_le_norm (B x) (B (B x))
  have q := mul_le_mul_of_nonneg_left (B.le_opNorm (B x)) (norm_nonneg (B x))
  change _ ≤ c*_
  apply le_of_mul_le_mul_left _ (show 0<c by unfold c; positivity)
  unfold c at *
  nlinarith only [p,q,h,sq_nonneg ‖B x‖]

variable [CompleteSpace X]

theorem compact (B C : X →L[ℝ] X) (diff : IsCompactOperator (C-B))
    (gap : ∃ d : ℝ, 0 < d ∧ ∀ x, d*‖x‖ ≤ ‖C x‖)
    (x : ℕ → X) (unit : ∀ n, ‖x n‖=1) (zero : Tendsto (fun n => B (x n)) atTop (𝓝 0)) :
    ∃ z, ‖z‖=1 ∧ B z=0 := by
  obtain ⟨K,k,im⟩ := diff.image_closedBall_subset_compact 1
  obtain ⟨a,_,f,hf,lim⟩ := k.tendsto_subseq
    (x := fun n => (C-B) (x n)) (fun n => im ⟨x n,by simp [unit],rfl⟩)
  have e : Tendsto (fun n => C (x (f n))) atTop (𝓝 a) := by
    simpa [Function.comp_def] using lim.add (zero.comp hf.tendsto_atTop)
  obtain ⟨d,p,g⟩ := gap
  have cy : CauchySeq (x ∘ f) := by
    rw [Metric.cauchySeq_iff]
    intro ε he
    obtain ⟨N,h⟩ := Metric.cauchySeq_iff.mp e.cauchySeq (d*ε) (by positivity)
    refine ⟨N,fun m hm n hn => ?_⟩
    have t := h m hm n hn
    rw [dist_eq_norm,← map_sub] at t
    rw [dist_eq_norm]
    exact lt_of_mul_lt_mul_left ((g _).trans_lt t) p.le
  obtain ⟨z,hz⟩ := cauchySeq_tendsto_of_complete cy
  refine ⟨z,tendsto_nhds_unique hz.norm ?_,tendsto_nhds_unique
    ((B.continuous.tendsto z).comp hz) (zero.comp hf.tendsto_atTop)⟩
  simp [unit]

omit [CompleteSpace X] in
theorem minimum (A : X →L[ℝ] X) (z : X) (unit : ‖z‖=1) :
    ∃ m : ℝ, 0 ≤ m ∧ m ≤ ‖A z‖^2 ∧ (∀ y, m*‖y‖^2 ≤ ‖A y‖^2) ∧
      ∃ x : ℕ → X, (∀ n, ‖x n‖=1) ∧ Tendsto (fun n => ‖A (x n)‖^2) atTop (𝓝 m) := by
  let S := {t : ℝ | ∃ v, ‖v‖=1 ∧ ‖A v‖^2=t}
  have h : ‖A z‖^2 ∈ S := ⟨z,unit,rfl⟩
  have a : 0 ∈ lowerBounds S := by rintro _ ⟨v,_,rfl⟩; exact sq_nonneg _
  have b : BddBelow S := ⟨0,a⟩
  obtain ⟨y,_,lim,mem⟩ := exists_seq_tendsto_sInf ⟨_,h⟩ b
  choose x p q using mem
  refine ⟨sInf S,le_csInf ⟨_,h⟩ a,csInf_le b h,?_,x,p,?_⟩
  · intro v
    by_cases w : v=0
    · simp [w]
    have t := norm_pos_iff.mpr w
    have e := csInf_le b (show ‖A (‖v‖⁻¹ • v)‖^2 ∈ S from
      ⟨_,by rw [norm_smul,Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ t.ne'],rfl⟩)
    rw [map_smul,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_eq_div,div_pow] at e
    exact (le_div_iff₀ (by positivity)).mp e
  · simp_rw [q]; exact lim

omit [CompleteSpace X] in
theorem root (A : X →L[ℝ] X) (z : X) (hz : ‖z‖=1) (r : ℝ) (e : A (A z)=r^2 • z) :
    ∃ y, y ≠ 0 ∧ (A y=r • y ∨ A y=(-r) • y) := by
  by_cases h : A z+r • z=0
  · exact ⟨z,by intro a; simp [a] at hz,Or.inr (by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left h)⟩
  refine ⟨_,h,Or.inl ?_⟩
  rw [map_add,e,map_smul]
  module

omit [CompleteSpace X] in
theorem floor_bound (A : X →L[ℝ] X) (g m : ℝ) (p : 0 < g) (_q : m < g^2)
    (sym : ∀ x y, inner ℝ (A x) y=inner ℝ x (A y))
    (gap : ∀ x, g*‖x‖^2 ≤ inner ℝ x (A x)) (x : X) :
    (g^2-m)*‖x‖ ≤ ‖A (A x)-m • x‖ := by
  by_cases h : x=0
  · simp [h]
  have t := norm_pos_iff.mpr h
  have k : g*‖x‖ ≤ ‖A x‖ := by
    apply le_of_mul_le_mul_left _ t
    nlinarith [gap x,real_inner_le_norm x (A x)]
  have l := real_inner_le_norm x (A (A x)-m • x)
  rw [inner_sub_right,← sym x,real_inner_smul_right,real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq] at l
  apply le_of_mul_le_mul_left _ t
  nlinarith only [l,pow_le_pow_left₀ (by positivity) k 2]

/-- A and C are the perturbed and free operators after subtracting the
trial frequency. The conclusion is a true eigenvector in the error interval. -/
theorem trapped (A C : X →L[ℝ] X) (g : ℝ)
    (a : ∀ x y, inner ℝ (A x) y=inner ℝ x (A y))
    (c : ∀ x y, inner ℝ (C x) y=inner ℝ x (C y))
    (gap : ∀ x, g*‖x‖^2 ≤ inner ℝ x (C x))
    (diff : IsCompactOperator (C-A))
    (z : X) (unit : ‖z‖=1) (small : ‖A z‖ < g) :
    ∃ r : ℝ, |r| ≤ ‖A z‖ ∧ ∃ y, y≠0 ∧ A y=r • y := by
  obtain ⟨m,p,q,low,x,hx,lim⟩ := minimum A z unit
  have gm : m < g^2 := q.trans_lt (pow_lt_pow_left₀ small (norm_nonneg _) (by decide))
  let B := A.comp A - m • ContinuousLinearMap.id ℝ X
  let D := C.comp C - m • ContinuousLinearMap.id ℝ X
  have bd : IsCompactOperator (D-B) := by
    have e : ⇑(D-B)=(C ∘ (C-A : X →L[ℝ] X)) + ((C-A : X →L[ℝ] X) ∘ A) := by
      funext w
      simp [D,B]
    rw [e]
    exact (diff.clm_comp C).add (diff.comp_clm A)
  have fd : ∃ d : ℝ, 0<d ∧ ∀ v, d*‖v‖ ≤ ‖D v‖ :=
    ⟨_,sub_pos.mpr gm, floor_bound C g m ((norm_nonneg _).trans_lt small) gm c gap⟩
  have sym (v w : X) : inner ℝ (B v) w=inner ℝ v (B w) := by
    simp only [B,sub_apply,ContinuousLinearMap.comp_apply,smul_apply,
      ContinuousLinearMap.id_apply,inner_sub_left,inner_sub_right,real_inner_smul_left,
      real_inner_smul_right,a]
  have diag (v : X) : inner ℝ v (B v)=‖A v‖^2-m*‖v‖^2 := by
    simp only [B,sub_apply,ContinuousLinearMap.comp_apply,smul_apply,
      ContinuousLinearMap.id_apply,inner_sub_right,real_inner_smul_right,← a v (A v),
      real_inner_self_eq_norm_sq]
  have pos (v : X) : 0 ≤ inner ℝ v (B v) := by rw [diag]; exact sub_nonneg.mpr (low v)
  have zero : Tendsto (fun n => B (x n)) atTop (𝓝 0) := by
    have t : Tendsto (fun n => (‖B‖+1)*(‖A (x n)‖^2-m)) atTop (𝓝 0) := by
      simpa using (lim.sub_const m).const_mul (‖B‖+1)
    have w := squeeze_zero (fun n => sq_nonneg ‖B (x n)‖)
      (fun n => by simpa [diag,hx] using control B sym pos (x n)) t
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa using w.sqrt
  obtain ⟨v,hv,ev⟩ := compact B D bd fd x hx zero
  have e : A (A v)=(Real.sqrt m)^2 • v := by
    rw [Real.sq_sqrt p]
    exact sub_eq_zero.mp ev
  have s := Real.sqrt_le_iff.mpr ⟨norm_nonneg _,q⟩
  obtain ⟨y,hy,h|h⟩ := root A v hv _ e
  · exact ⟨_,by simpa [abs_of_nonneg (Real.sqrt_nonneg m)] using s,y,hy,h⟩
  · exact ⟨_,by simpa [abs_of_nonneg (Real.sqrt_nonneg m)] using s,y,hy,h⟩

omit [CompleteSpace X] in
/-- Real invariant plane. The second vector has squared length 1-c²
times that of the first, so it is nonzero in the open band of cosines. -/
theorem plane (U V : X →ₗ[ℝ] X) (x : X) (c : ℝ)
    (inv : U (V x)=x) (adj : inner ℝ (U x) x=inner ℝ x (V x))
    (unit : ‖U x‖=‖x‖) (e : U x+V x=(2*c) • x) :
    let z := U x-c • x
    inner ℝ z x=0 ∧ ‖z‖^2=(1-c^2)*‖x‖^2 ∧ U z=c • z-(1-c^2) • x := by
  have a := congrArg (fun y => inner ℝ y x) e
  rw [inner_add_left,real_inner_comm x (V x),← adj,real_inner_smul_left,
    real_inner_self_eq_norm_sq] at a
  have h : inner ℝ (U x) x=c*‖x‖^2 := by linarith
  have b := congrArg U e
  rw [map_add,inv,map_smul] at b
  dsimp only
  refine ⟨?_,?_,?_⟩
  · rw [inner_sub_left,h,real_inner_smul_left,real_inner_self_eq_norm_sq,sub_self]
  · rw [norm_sub_sq_real,real_inner_smul_right,h,unit,norm_smul,
      Real.norm_eq_abs,mul_pow,sq_abs]
    ring
  · rw [map_sub,map_smul,eq_sub_of_add_eq b]
    module

end Genesis.GapTrialLaws
