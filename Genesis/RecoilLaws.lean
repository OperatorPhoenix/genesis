import Genesis.ReferenceLaws

-- Released under MIT + No Capture License (MITNC-1.1) as described in the file LICENSE.

/-! Two distinct common gains obstruct additive recoil corrections.
The values of the correction can differ between backgrounds, but at
a given background each must be independent of the trial orientation.
No conclusion about general mixed medium and wave terms. -/
noncomputable section
namespace Genesis.RecoilLaws
open Genesis.ReferenceLaws QuadraticMap

variable {I : Type} {k : ℝ}
abbrev Field (I : Type) := I → Pair
def shell (k : ℝ) (z : Field I) := ∀ i, norm2 (z i) = k
def flat (k : ℝ) (Q : QuadraticForm ℝ (Field I)) :=
  ∀ x y, shell k x → shell k y → Q x = Q y

theorem two_gain (Q : QuadraticForm ℝ (Field I)) (W : Field I → Field I)
    (u v c d : ℝ) (g : u^2 ≠ v^2)
    (first : ∀ z, shell k z → Q z = Q (u • W z) + c)
    (second : ∀ z, shell k z → Q z = Q (v • W z) + d) : flat k Q := by
  intro x y hx hy
  have h (z : Field I) (hz : shell k z) :
      Q z = u^2*Q (W z)+c ∧ Q z = v^2*Q (W z)+d := by
    simpa only [Q.map_smul,smul_eq_mul,_root_.sq] using And.intro (first z hz) (second z hz)
  have e : (u^2-v^2)*(Q (W x)-Q (W y)) = 0 := by linarith only [h x hx,h y hy]
  have a := (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr g)
  rw [(h x hx).1,(h y hy).1,sub_eq_zero.mp a]

theorem matched (q r g c : ℝ) (ne : q ≠ r) (a : q = g*q+c) (b : r = g*r+c) :
    g = 1 := by
  have h : (g-1)*(q-r) = 0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr ne))

theorem constant_on {Q : QuadraticForm ℝ (Field I)} (h : flat k Q)
    {x y : Field I} (p : shell k (x+y)) (m : shell k (x-y)) :
    polar Q x y = 0 ∧ Q (x+y) = Q x + Q y := by
  have e := h _ _ p m
  rw [sub_eq_add_neg,QuadraticMap.map_add Q,QuadraticMap.map_add Q x (-y),
    Q.map_neg,Q.polar_neg_right] at e
  rw [QuadraticMap.map_add Q]
  constructor <;> linarith

variable [DecidableEq I]

def rest (i : I) (v : Pair) : Field I := fun j => if j=i then 0 else v

theorem split_site {Q : QuadraticForm ℝ (Field I)} (h : flat k Q)
    (i : I) (w : Field I) (hw : w i = 0)
    (others : ∀ j, j ≠ i → norm2 (w j) = k)
    (x : Pair) (hx : norm2 x = k) :
    polar Q w (Pi.single i x) = 0 ∧ Q (w + Pi.single i x) = Q w + Q (Pi.single i x) := by
  apply constant_on h
  all_goals
    intro j
    by_cases hj : j = i
    · subst j
      simp [hw,norm2] at hx ⊢
      exact hx
    · simpa [Pi.single_apply,hj] using others j hj

theorem on_circle {Q : QuadraticForm ℝ (Field I)} (h : flat k Q)
    (i : I) (x y : Pair) (hx : norm2 x = k) (hy : norm2 y = k) :
    Q (Pi.single i x) = Q (Pi.single i y) := by
  have full (z : Pair) (hz : norm2 z = k) : shell k (rest i x + Pi.single i z) := by
    intro j
    by_cases hj : j = i <;> simp [rest,hj,hx,hz]
  have eq := h _ _ (full x hx) (full y hy)
  have r : rest i x i = 0 := by simp [rest]
  have a : ∀ j, j ≠ i → norm2 (rest i x j) = k := fun j hj => by simp [rest,hj,hx]
  rw [(split_site h i _ r a x hx).2,(split_site h i _ r a y hy).2] at eq
  exact add_left_cancel eq

theorem cross_circle {Q : QuadraticForm ℝ (Field I)} (h : flat k Q)
    (i j : I) (ne : j ≠ i) (x y : Pair) (hx : norm2 x = k) (hy : norm2 y = k) :
    polar Q (Pi.single j y) (Pi.single i x) = 0 := by
  let w : Field I := fun t => if t = i ∨ t = j then 0 else x
  have a (v : Pair) (hv : norm2 v = k) : polar Q (w + Pi.single j v) (Pi.single i x) = 0 := by
    apply (split_site h i _ _ _ _ hx).1
    · simp [w,ne.symm]
    · intro t ht
      by_cases tj : t = j <;> simp [w,tj,ht,hv,hx,ne]
  have u := a y hy
  have v := a (-y) (by simpa [norm2] using hy)
  have e : (Pi.single j (-y) : Field I) = -Pi.single j y := by
    ext t <;> by_cases ht : t = j <;> simp [ht]
  rw [e,Q.polar_add_left,Q.polar_neg_left] at v
  rw [Q.polar_add_left] at u
  linarith


theorem normalize (hk : 0 < k) (v : Pair) (hv : v ≠ 0) :
    ∃ t : ℝ, t ≠ 0 ∧ norm2 (t • v) = k := by
  have hp : 0 < norm2 v := by
    unfold norm2
    by_contra! h
    exact hv (Prod.ext (by change v.1 = 0; nlinarith [sq_nonneg v.2])
      (by change v.2 = 0; nlinarith [sq_nonneg v.1]))
  refine ⟨Real.sqrt (k/norm2 v),by positivity,?_⟩
  simp only [norm2,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_pow]
  rw [← mul_add,Real.sq_sqrt (by unfold norm2 at hp; positivity)]
  exact div_mul_cancel₀ _ hp.ne'

theorem single_scale (i : I) (x : Pair) (t : ℝ) :
    (Pi.single i (t • x) : Field I) = t • Pi.single i x := by
  funext j
  by_cases e : j=i <;> simp [e]

theorem cross {Q : QuadraticForm ℝ (Field I)} (h : flat k Q) (hk : 0 < k)
    (i j : I) (ne : j ≠ i) (x y : Pair) :
    polar Q (Pi.single j y) (Pi.single i x) = 0 := by
  by_cases a : x = 0
  · simp [a,polar]
  by_cases b : y = 0
  · simp [b,polar]
  obtain ⟨u,hu,ux⟩ := normalize hk x a
  obtain ⟨v,hv,vy⟩ := normalize hk y b
  have e := cross_circle h i j ne _ _ ux vy
  rw [single_scale,single_scale,Q.polar_smul_left,Q.polar_smul_right] at e
  simpa [smul_eq_mul,hv,hu] using e

def coefficient (Q : QuadraticForm ℝ (Field I)) (i : I) := Q (Pi.single i (1,0))

theorem block {Q : QuadraticForm ℝ (Field I)} (h : flat k Q) (hk : 0 < k)
    (i : I) (x : Pair) : Q (Pi.single i x) = coefficient Q i * norm2 x := by
  by_cases a : x = 0
  · simp [a,norm2]
  obtain ⟨u,hu,ux⟩ := normalize hk x a
  have b : norm2 (Real.sqrt k • ((1,0) : Pair)) = k := by
    simp [norm2,Real.sq_sqrt hk.le]
  have e := on_circle h i _ _ ux b
  rw [single_scale,single_scale,Q.map_smul,Q.map_smul,smul_eq_mul,smul_eq_mul,
    ← _root_.sq (Real.sqrt k),Real.sq_sqrt hk.le] at e
  have t : u*u*norm2 x = k := by
    simp only [norm2,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at ux
    unfold norm2
    nlinarith only [ux]
  unfold coefficient
  apply mul_left_cancel₀ (mul_ne_zero hu hu)
  rw [e,← t]
  ring

variable [Fintype I]

theorem classify {Q : QuadraticForm ℝ (Field I)} (h : flat k Q) (hk : 0 < k)
    (z : Field I) : Q z = ∑ i, coefficient Q i * norm2 (z i) := by
  let v := fun i => (Pi.single i (z i) : Field I)
  have sum (s : Finset I) : Q (∑ i ∈ s, v i) = ∑ i ∈ s, coefficient Q i * norm2 (z i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi,Finset.sum_insert hi,QuadraticMap.map_add Q,ih]
      have a : polar Q (v i) (∑ j ∈ s, v j) = 0 := by
        rw [← polarBilin_apply_apply,_root_.map_sum]
        exact Finset.sum_eq_zero fun j hj => cross h hk j i
          (fun e => hi (e.symm ▸ hj)) _ _
      rw [a]
      simp [v,block h hk]
  simpa only [v,Finset.univ_sum_single] using sum Finset.univ


theorem transitive {Q : QuadraticForm ℝ (Field I)} (h : flat k Q) (hk : 0 < k)
    (sym : ∀ i j : I, ∃ g : Equiv.Perm I, g j = i ∧ ∀ z, Q (z ∘ g) = Q z)
    (root : I) (z : Field I) :
    Q z = coefficient Q root * ∑ i, norm2 (z i) := by
  rw [classify h hk,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨g,gi,hg⟩ := sym root i
  have eq : (Pi.single root ((1,0):Pair)) ∘ g = (Pi.single i (1,0) : Field I) := by
    funext j
    rw [Function.comp_apply,← gi]
    by_cases e : j = i
    · simp [e]
    · simp [e,g.injective.ne e]
  unfold coefficient
  rw [← eq,hg]

theorem odd_zero {Q : QuadraticForm ℝ (Field I)} (h : flat k Q) (hk : 0 < k)
    (sym : ∀ i j : I, ∃ g : Equiv.Perm I, g j = i ∧ ∀ z, Q (z ∘ g) = Q z)
    (root : I) (z y : Field I) (odd : Q y = -Q z)
    (same : ∑ i, norm2 (y i) = ∑ i, norm2 (z i)) : Q z = 0 := by
  have e := transitive h hk sym root y
  rw [same,← transitive h hk sym root z] at e
  linarith

theorem weights (h k v w : ℝ) (a : v ≤ (2*h+16*k)/(16/11+2))
    (b : w ≤ 16/25*k) (hh : 0 ≤ h) (hk : 0 ≤ k) :
    v+32*w ≤ 4/5*(h+32*k) := by
  norm_num at a
  linarith

/-- An orbit of comparisons, not necessarily an orbit of the physics.
A and B are the two arguments visible to the additive observable. -/
theorem collapse {X Y : Type} [NormedAddCommGroup Y]
    (F : X → X) (valid : X → Prop) (cost : X → ℝ) (A B : X → Y) (Q : Y → ℝ)
    (c : ContinuousAt Q 0) (stable : ∀ x, valid x → valid (F x))
    (decay : ∀ x, valid x → cost (F x) ≤ 4/5 * cost x)
    (bound : ∀ x, valid x → ‖A x‖^2 ≤ cost x ∧ ‖B x‖^2 ≤ cost x)
    (eq : ∀ x, valid x → Q (A x) - Q (B x) = Q (A (F x)) - Q (B (F x)))
    (x : X) (hx : valid x) : Q (A x) = Q (B x) := by
  have inv (n : ℕ) : valid (F^[n] x) := by
    induction n with
    | zero => exact hx
    | succ n ih => rw [Function.iterate_succ_apply']; exact stable _ ih
  have low (n : ℕ) : cost (F^[n] x) ≤ (4/5)^n * cost x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply',pow_succ',mul_assoc]
      exact (decay _ (inv n)).trans (mul_le_mul_of_nonneg_left ih (by norm_num))
  have same (n : ℕ) : Q (A (F^[n] x)) - Q (B (F^[n] x)) = Q (A x) - Q (B x) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',← eq _ (inv n),ih]
  have limit := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 4/5) (by norm_num : (4:ℝ)/5 < 1)).mul_const (cost x)
  rw [zero_mul] at limit
  have reach (a : X → Y) (h : ∀ n : ℕ, ‖a (F^[n] x)‖^2 ≤ cost (F^[n] x)) :
      Filter.Tendsto (fun n : ℕ => a (F^[n] x)) Filter.atTop (nhds 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [limit.eventually (gt_mem_nhds (show 0 < ε^2 by positivity))] with n hn
    rw [dist_zero_right]
    have u : (4/5)^n * cost x < ε^2 := hn
    nlinarith [h n,low n]
  have t := (c.tendsto.comp (reach A (fun n => (bound _ (inv n)).1))).sub
    (c.tendsto.comp (reach B (fun n => (bound _ (inv n)).2)))
  simp only [Function.comp_def,same,sub_self] at t
  exact sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds t)


/-- Fixed comparison inputs u=1/4,p=1/10,q=0. The medium coefficient
is in [7,8]. Distinguish the two possible return signs by m. -/
def testD (g h : ℝ) := 16/11+(48+8*h)/4+g*(4/16+2/100)
def testB (m h : ℝ) := 8+2*m*h
def testH (h k : ℝ) := max 0 ((2*h+16*k)/(16/11+2*h+2) - 1/2^20)

theorem contract (g m h : ℝ) (hg : 7 ≤ g) (hm : |m| ≤ 1)
    (lo : 0 ≤ h) (hi : h ≤ 1) :
    0 ≤ (36+testB m h^2)/testD g h^2 ∧ (36+testB m h^2)/testD g h^2 ≤ 16/25 := by
  have b : |testB m h| ≤ 10 := by
    have a := mul_le_mul_of_nonneg_right hm lo
    have q := abs_le.mp (show |m*h| ≤ h by rw [abs_mul,abs_of_nonneg lo]; linarith)
    unfold testB
    apply abs_le.mpr
    constructor <;> linarith
  have d : 15 ≤ testD g h := by unfold testD; linarith
  have dp : 0 < testD g h := by linarith
  refine ⟨by positivity,(div_le_iff₀ (by positivity)).mpr ?_⟩
  nlinarith [sq_abs (testB m h),abs_nonneg (testB m h)]

theorem medium (h k : ℝ) (lo : 0 ≤ h) (hi : h ≤ 1) (kl : 0 ≤ k) (ku : k ≤ 1/100) :
    0 ≤ testH h k ∧ testH h k ≤ 1 ∧ testH h k ≤ (2*h+16*k)/(16/11+2) := by
  have e : testH h k ≤ (2*h+16*k)/(16/11+2) := by
    unfold testH
    refine max_le (by positivity) ?_
    exact (sub_le_self _ (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith))
  exact ⟨le_max_left _ _,e.trans (by norm_num; linarith),e⟩

def shape (s : Equiv.Perm I) (k : ℝ) (z : Field I) :=
  shell k z ∧ ∃ c : ℝ, c^2 = 1 ∧ ∀ i, z (s i) = c • z (s.symm i)

def evolve (s : Equiv.Perm I) (b d : ℝ) (z : Field I) : Field I :=
  fun i => act b d ((z (s.symm i)).1,(z (s i)).2)

omit [DecidableEq I] [Fintype I] in
theorem preserved (s : Equiv.Perm I) (b d : ℝ) (z : Field I) (h : shape s k z) :
    shape s ((36+b^2)/d^2*k) (evolve s b d z) := by
  obtain ⟨hz,c,hc,hs⟩ := h
  constructor
  · intro i
    have e : norm2 ((z (s.symm i)).1,(z (s i)).2) = k := by
      rw [hs i]
      simp only [norm2,Prod.smul_snd,smul_eq_mul,mul_pow,hc,one_mul]
      exact
        (show (z (s.symm i)).1^2+(z (s.symm i)).2^2 = k from hz _)
    unfold evolve
    rw [gain,e]
    ring
  · refine ⟨c,hc,fun i => ?_⟩
    have u := hs (s.symm i)
    have v := hs (s i)
    simp only [Equiv.apply_symm_apply,Equiv.symm_apply_apply] at u v
    ext <;> simp only [evolve,act,Equiv.apply_symm_apply,Equiv.symm_apply_apply,v,u,
      Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring

omit [DecidableEq I] in
theorem control (h : ℝ) (lo : 0 ≤ h) (hi : h ≤ 1) (kl : 0 ≤ k)
    (z : Field I) (hz : shell k z) : ‖(h,z)‖^2 ≤ h + 32*k := by
  have bound : ‖z‖ ≤ Real.sqrt k := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro i
    have e := hz i
    unfold norm2 at e
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
    apply max_le <;> nlinarith [Real.sq_sqrt kl,Real.sqrt_nonneg k,sq_abs (z i).1,
      sq_abs (z i).2,sq_nonneg (z i).1,sq_nonneg (z i).2]
  rw [Prod.norm_def,Real.norm_eq_abs,abs_of_nonneg lo]
  rcases le_total h ‖z‖ with a|a
  · rw [max_eq_right a]; nlinarith [Real.sq_sqrt kl,norm_nonneg z]
  · rw [max_eq_left a]; nlinarith


structure Comparison (I : Type) where
  h : ℝ
  k : ℝ
  x : Field I
  y : Field I

def allowed (s : Equiv.Perm I) (c : Comparison I) :=
  0 ≤ c.h ∧ c.h ≤ 1 ∧ 0 ≤ c.k ∧ c.k ≤ 1/100 ∧ shape s c.k c.x ∧ shape s c.k c.y

def nextTest (s : Equiv.Perm I) (g m : ℝ) (c : Comparison I) : Comparison I :=
  let b := testB m c.h
  let d := testD g c.h
  ⟨testH c.h c.k,(36+b^2)/d^2*c.k,evolve s b d c.x,evolve s b d c.y⟩

def difference (Q : ℝ × Field I → ℝ) (c : Comparison I) := Q (c.h,c.x) - Q (c.h,c.y)

/- The next comparison reuses the fixed test background. This proves
equality from a family of one-step identities. It does not implement
a physical reinitialization. -/
omit [DecidableEq I] in
theorem continuous_obstruction (s : Equiv.Perm I) (g m : ℝ) (hg : 7 ≤ g) (hm : |m| ≤ 1)
    (Q : ℝ × Field I → ℝ) (hQ : ContinuousAt Q 0)
    (eq : ∀ c, allowed s c → difference Q c = difference Q (nextTest s g m c))
    (c : Comparison I) (hc : allowed s c) : Q (c.h,c.x) = Q (c.h,c.y) := by
  refine collapse (nextTest s g m) (allowed s) (fun z => z.h+32*z.k)
    (fun z => (z.h,z.x)) (fun z => (z.h,z.y)) Q hQ ?_ ?_ ?_ eq c hc
  · rintro z ⟨lo,hi,kl,ku,hx,hy⟩
    obtain ⟨a,b,_⟩ := medium _ _ lo hi kl ku
    obtain ⟨p,q⟩ := contract _ _ _ hg hm lo hi
    exact ⟨a,b,mul_nonneg p kl,(mul_le_mul_of_nonneg_right q kl).trans (by linarith),
      preserved _ _ _ _ hx,preserved _ _ _ _ hy⟩
  · rintro z ⟨lo,hi,kl,ku,_⟩
    exact weights _ _ _ _ (medium _ _ lo hi kl ku).2.2
      (mul_le_mul_of_nonneg_right (contract _ _ _ hg hm lo hi).2 kl) lo kl
  · rintro z ⟨lo,hi,kl,_,hx,hy⟩
    exact ⟨control _ lo hi kl _ hx.1,control _ lo hi kl _ hy.1⟩

end Genesis.RecoilLaws
