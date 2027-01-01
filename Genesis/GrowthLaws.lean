import Genesis.Core.Substrate
import Mathlib

-- Released under MIT + No Capture License (MITNC-1.1) as described in the file LICENSE.

/-! Transfer of determinant signs from surrogate factorizations.
No floating point approximation is assumed correct. -/
noncomputable section
namespace Genesis.GrowthLaws
open Matrix Filter Topology
open Genesis.Core.Substrate (exists_strict_root_of_sign_change)
variable {I : Type} [Fintype I] [DecidableEq I]

def close (B A : Matrix I I ℝ) :=
  ∀ x : I → ℝ, x ≠ 0 → ‖x-B *ᵥ (A *ᵥ x)‖ < ‖x‖

theorem orientation (B A D : Matrix I I ℝ) (p : close B D) (q : close B A) :
    0 < D.det*A.det := by
  let F := fun t : ℝ => (1-t) • D+t • A
  have nonzero (t : ℝ) (h : 0 ≤ t) (k : t ≤ 1) : (F t).det ≠ 0 := by
    intro bad
    obtain ⟨x,nx,e⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr bad
    have m : x=(1-t) • (x-B *ᵥ (D *ᵥ x))+t • (x-B *ᵥ (A *ᵥ x)) := by
      have w := congrArg (fun y => B *ᵥ y) e
      simp only [F,add_mulVec,smul_mulVec,mulVec_add,mulVec_smul,mulVec_zero] at w
      rw [smul_sub,smul_sub,sub_add_sub_comm,w,sub_zero,← add_smul,sub_add_cancel,one_smul]
    have d := p x nx
    have a := q x nx
    have u := norm_add_le ((1-t) • (x-B *ᵥ (D *ᵥ x))) (t • (x-B *ᵥ (A *ᵥ x)))
    rw [← m,norm_smul,norm_smul,Real.norm_of_nonneg h,
      Real.norm_of_nonneg (sub_nonneg.mpr k)] at u
    rcases h.eq_or_lt with rfl|r
    · norm_num at u d; linarith
    · linarith [mul_lt_mul_of_pos_left a r,mul_le_mul_of_nonneg_left d.le (sub_nonneg.mpr k)]
  have c : Continuous F := by unfold F; fun_prop
  have l := nonzero 0 le_rfl zero_le_one
  have r := nonzero 1 zero_le_one le_rfl
  simp [F] at l r
  by_contra! neg
  have lt := lt_of_le_of_ne neg (mul_ne_zero l r)
  obtain ⟨t,h,bad⟩ := exists_strict_root_of_sign_change c.matrix_det zero_lt_one
    (by simpa [F] using lt)
  exact nonzero t h.1.le h.2.le bad

theorem crossed (A : ℝ → Matrix I I ℝ) (l r : ℝ) (lt : l < r)
    (cont : ContinuousOn A (Set.Icc l r)) (D E B C : Matrix I I ℝ)
    (p : close B D) (q : close B (A l)) (s : close C E) (u : close C (A r))
    (opp : D.det*E.det < 0) :
    ∃ t ∈ Set.Ioo l r, ∃ x : I → ℝ, x ≠ 0 ∧ A t *ᵥ x=0 := by
  have k := mul_pos (orientation _ _ _ p q) (orientation _ _ _ s u)
  rw [mul_mul_mul_comm] at k
  have b : (A l).det*(A r).det<0 := neg_of_mul_pos_right k opp.le
  have h := cont.restrict.comp (continuous_projIcc (h := lt.le))
  obtain ⟨t,m,w⟩ := exists_strict_root_of_sign_change h.matrix_det lt
    (by simpa [Function.comp_def] using b)
  refine ⟨t,m,Matrix.exists_mulVec_eq_zero_iff.mpr ?_⟩
  simpa [Function.comp_def,Set.projIcc_of_mem lt.le (Set.Ioo_subset_Icc_self m)] using w

/-- An isolated fixed-budget return cannot be crossed by small steps with
uniformly small return defect on a compact shell. The compact set may
already be restricted to the chosen budget. -/
theorem shell {X : Type} [MetricSpace X] (T : X → X) (K : Set X) (o : X)
    (r : ℝ) (_hr : 0 < r) (compact : IsCompact K) (cont : ContinuousOn T K)
    (cover : ∀ x, x ∈ K → r ≤ dist x o → dist x o ≤ 2*r → T x ≠ x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : ℕ → X, (∀ n, x n ∈ K) → dist (x 0) o < r →
      (∀ n, dist (x (n+1)) (x n) ≤ r) →
      (∀ n, dist (T (x n)) (x n) < δ) → ∀ n, dist (x n) o < r := by
  let S := K ∩ (fun y => dist y o) ⁻¹' Set.Icc r (2*r)
  have p : IsCompact S := compact.inter_right (isClosed_Icc.preimage (by fun_prop))
  have m : ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ S, δ ≤ dist (T y) y := by
    rcases S.eq_empty_or_nonempty with e|ne
    · exact ⟨1,one_pos,by simp [e]⟩
    have f : ContinuousOn (fun y => dist (T y) y) S :=
      continuous_dist.comp_continuousOn ((cont.mono Set.inter_subset_left).prodMk continuousOn_id)
    obtain ⟨y,hy,h⟩ := p.exists_isMinOn ne f
    exact ⟨_,dist_pos.mpr (cover y hy.1 hy.2.1 hy.2.2),fun _ h' => h h'⟩
  obtain ⟨δ,h,g⟩ := m
  refine ⟨δ,h,fun x hx start step small n => ?_⟩
  induction n with
  | zero => exact start
  | succ n ih =>
    by_contra! bad
    exact (small (n+1)).not_ge (g _ ⟨hx _,bad,by
      change dist (x (n+1)) o ≤ 2*r
      linarith [dist_triangle (x (n+1)) (x n) o,step n]⟩)

/-- Approximation by a difference of successive readings, with bounded
forcing absorbed in the error. No spectral gap is assumed. -/
theorem average (L : ℕ → ℝ)
    (approx : ∀ ε : ℝ, 0 < ε → ∃ (A : ℕ → ℝ) (C : ℝ), 0 ≤ C ∧
      (∀ i, |A i| ≤ C*(i+1:ℝ)) ∧
      ∀ i, |L i - (A (i+1)-A i)| ≤ ε*(i+1:ℝ)+C) :
    Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, L i)/(n:ℝ)^2) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨A,C,h,b,e⟩ := approx (ε/2) (by positivity)
  have lim : Tendsto (fun n : ℕ => 4*C/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1,lim.eventually (gt_mem_nhds (by positivity : 0 < ε/2))]
    with n hn ht
  have p : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have w : 0 < (n:ℝ) := by linarith
  have s := Finset.abs_sum_le_sum_abs (fun i => L i-(A (i+1)-A i)) (Finset.range n)
  have g : (∑ i ∈ Finset.range n, |L i-(A (i+1)-A i)|) ≤
      ∑ _i ∈ Finset.range n, (ε/2*n+C) := by
    apply Finset.sum_le_sum
    intro i hi
    have k : (i:ℝ)+1 ≤ n := by exact_mod_cast Finset.mem_range.mp hi
    exact (e i).trans (by gcongr)
  rw [Finset.sum_sub_distrib,Finset.sum_range_sub] at s
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at g
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos (by positivity : 0 < (n:ℝ)^2),div_lt_iff₀ (by positivity)]
  have k := (div_lt_iff₀ w).mp ht
  have a := abs_sub_le (∑ i ∈ Finset.range n, L i) (A n-A 0) 0
  simp only [sub_zero] at a
  have z := b 0
  norm_num at z
  nlinarith only [a,s,g,abs_sub (A n) (A 0),b n,z,mul_lt_mul_of_pos_right k w,
    mul_le_mul_of_nonneg_left p h]

open ContinuousLinearMap
open scoped InnerProductSpace

/-- Apply on the closed neutral subspace. T may have continuous spectrum
at one. Only fixed vectors are excluded, and the growth hypothesis is essential. -/
theorem neutral {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    (T : X →L[ℝ] X) (fixed : ∀ x, T x=x → x=0)
    (y : ℕ → X) (C : ℝ) (h : 0<C) (growth : ∀ i, ‖y i‖ ≤ C*(i+1:ℝ))
    (forcing : ∀ i, ‖y (i+1)-T (y i)‖ ≤ C) (w : X) :
    Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, inner ℝ w (y i))/(n:ℝ)^2) atTop (𝓝 0) := by
  let D := T-ContinuousLinearMap.id ℝ X
  have k : D.ker=⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro v e
    exact fixed v (sub_eq_zero.mp e)
  have dense : (adjoint D).range.topologicalClosure=⊤ := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure,orthogonal_range,adjoint_adjoint,k]
    simp
  apply average
  intro ε he
  have m : w ∈ closure ((adjoint D).range : Set X) := by
    change w ∈ (adjoint D).range.topologicalClosure
    rw [dense]
    trivial
  obtain ⟨_,⟨v,rfl⟩,near⟩ := Metric.mem_closure_iff.mp m (ε/C) (by positivity)
  rw [dist_eq_norm,lt_div_iff₀ h] at near
  refine ⟨fun i => inner ℝ v (y i), ‖v‖*C, by positivity, ?_, ?_⟩
  · intro i
    rw [mul_assoc]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (growth i) (norm_nonneg _))
  intro i
  have e : inner ℝ w (y i)-(inner ℝ v (y (i+1))-inner ℝ v (y i)) =
      inner ℝ (w-adjoint D v) (y i)-inner ℝ v (y (i+1)-T (y i)) := by
    rw [inner_sub_left,adjoint_inner_left,inner_sub_right]
    change _ = _ - inner ℝ v (T (y i)-y i) - _
    rw [inner_sub_right]
    ring
  rw [e]
  apply (abs_sub _ _).trans
  apply add_le_add
  · apply (abs_real_inner_le_norm _ _).trans
    apply (mul_le_mul_of_nonneg_left (growth i) (norm_nonneg _)).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right near.le (by positivity)
  · exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (forcing i) (norm_nonneg _))

/-- Finite-horizon instability estimate. The true trajectory y can include
an initial budget correction. z can be an approximate growing orbit.
μ is the squared growth factor. No spectral assertion is an input substitute. -/
theorem departure {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (T : X →ₗ[ℝ] X) (y z : ℕ → X) (u : ℕ → ℝ) (N : ℕ)
    (C r K D μ : ℝ) (c : 0<C) (p : 0<r)
    (powers : ∀ k : ℕ, ∀ x, ‖(T^k) x‖ ≤ C*r^k*‖x‖)
    (rate : C*K+D*r ≤ D*μ)
    (small : ∀ n ≤ N, 0 ≤ u n ∧ D*u n ≤ 1/6)
    (scale : ∀ n < N, u (n+1)^2=μ*u n^2)
    (initial : C*‖y 0-z 0‖ ≤ D*u 0^2)
    (size : ∀ n < N, ‖z n‖ ≤ 2*u n)
    (err : ∀ n < N, ‖y n‖ ≤ 3*u n →
      ‖(y (n+1)-T (y n))-(z (n+1)-T (z n))‖ ≤ K*u n^2)
    (endpt : u N/3 ≤ ‖z N‖) : u N/6 ≤ ‖y N‖ := by
  have a (n : ℕ) (h : n ≤ N) : ∀ k : ℕ, ‖(T^k) (y n-z n)‖ ≤ D*r^k*u n^2 := by
    induction n with
    | zero =>
      intro k
      apply (powers k _).trans
      linarith only [mul_le_mul_of_nonneg_left initial (pow_nonneg p.le k)]
    | succ n ih =>
      intro k
      have t : n ≤ N := by omega
      have i := ih t 0
      rw [pow_zero,Module.End.one_apply,pow_zero,mul_one] at i
      have near : ‖y n‖ ≤ 3*u n := by
        linarith only [i,size n h,norm_sub_norm_le (y n) (z n),
          mul_le_mul_of_nonneg_right (small n t).2 (small n t).1,(small n t).1]
      let e := (y (n+1)-T (y n))-(z (n+1)-T (z n))
      have q : ‖(T^k) e‖ ≤ C*r^k*(K*u n^2) :=
        (powers k _).trans (mul_le_mul_of_nonneg_left (err n h near) (by positivity))
      have b := ih t (k+1)
      rw [pow_succ,Module.End.mul_apply,pow_succ] at b
      rw [show y (n+1)-z (n+1)=e+T (y n-z n) by unfold e; rw [map_sub]; abel,
        map_add,scale n h]
      apply (norm_add_le _ _).trans
      linarith only [q,b,mul_le_mul_of_nonneg_right rate
        (show 0 ≤ r^k*u n^2 by positivity)]
  have w := a N le_rfl 0
  rw [pow_zero,Module.End.one_apply,pow_zero,mul_one,norm_sub_rev] at w
  linarith only [w,endpt,norm_sub_norm_le (z N) (y N),
    mul_le_mul_of_nonneg_right (small N le_rfl).2 (small N le_rfl).1]

theorem centered (x y t u z : ℝ) :
    (z-x)*(z-y)-t*u=(z-(x+y)/2)^2-(((x-y)/2)^2+t*u) := by ring

theorem partners (c t : ℝ) : (|c+t|<1 ∧ |c-t|<1) ↔ |c|+|t|<1 := by
  rw [abs_lt,abs_lt]
  cases le_total 0 c with
  | inl a =>
    rw [abs_of_nonneg a]
    rcases le_total 0 t with b|b
    · rw [abs_of_nonneg b]; grind
    · rw [abs_of_nonpos b]; grind
  | inr a =>
    rw [abs_of_nonpos a]
    rcases le_total 0 t with b|b
    · rw [abs_of_nonneg b]; grind
    · rw [abs_of_nonpos b]; grind

/-- Both real roots, or the squared modulus of the complex pair. -/
def stable (c h : ℝ) : Prop :=
  if 0 ≤ h then |c+Real.sqrt h|<1 ∧ |c-Real.sqrt h|<1 else c^2-h<1

theorem schur (c h : ℝ) : stable c h ↔
    (0 < 1-2*c+c^2-h ∧ 0 < 1+2*c+c^2-h ∧ c^2-h < 1) := by
  unfold stable
  split
  next p =>
    have k := Real.sq_sqrt p
    have a := Real.sqrt_nonneg h
    rw [partners,abs_of_nonneg a]
    have m : 0 ≤ |c| := abs_nonneg _
    have e := sq_abs c
    constructor
    · intro t
      have l : Real.sqrt h < 1-c := by linarith [le_abs_self c]
      have r : Real.sqrt h < 1+c := by linarith [neg_le_abs c]
      exact ⟨by nlinarith [pow_lt_pow_left₀ l a (by decide : 2≠0)],
        by nlinarith [pow_lt_pow_left₀ r a (by decide : 2≠0)],
        by nlinarith [pow_lt_pow_left₀ (show |c|<1 by linarith) m (by decide : 2≠0)]⟩
    · rintro ⟨l,r,u⟩
      have d : |c| < 1 := by rw [abs_lt]; constructor <;> linarith
      have f : h < (1-|c|)^2 := by
        rcases le_total 0 c with b|b
        · rw [abs_of_nonneg b]; linarith
        · rw [abs_of_nonpos b]; linarith
      nlinarith
  next p =>
    constructor
    · intro t
      exact ⟨by nlinarith [sq_nonneg (1-c)],by nlinarith [sq_nonneg (1+c)],t⟩
    · exact fun t => t.2.2

theorem trace (c h : ℝ) (a : stable c h) : |c|<1 := by
  rw [schur] at a
  rw [abs_lt]
  constructor <;> linarith

theorem disk (c h : ℝ) : stable c h ↔
    |c|<1 ∧ c^2-1<h ∧ h<(1-|c|)^2 := by
  constructor
  · intro t
    have a := trace _ _ t
    rw [schur] at t
    refine ⟨a,by linarith,?_⟩
    rcases le_total 0 c with b|b
    · rw [abs_of_nonneg b]; linarith
    · rw [abs_of_nonpos b]; linarith
  · rintro ⟨_,l,r⟩
    rw [schur]
    rcases le_total 0 c with b|b
    · rw [abs_of_nonneg b] at r
      constructor <;> first | linarith | (constructor <;> linarith)
    · rw [abs_of_nonpos b] at r
      constructor <;> first | linarith | (constructor <;> linarith)

theorem cluster (z : Fin 4 → ℂ) (h : ∀ i, ‖z i‖<1) :
    ‖∑ i, z i‖<4 := by
  apply (norm_sum_le _ _).trans_lt
  simpa using Finset.sum_lt_sum_of_nonempty (s := Finset.univ)
    Finset.univ_nonempty (fun i _ => h i)

end Genesis.GrowthLaws
