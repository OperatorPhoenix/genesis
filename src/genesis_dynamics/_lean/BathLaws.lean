import Genesis.WedgeLaws
import Mathlib.Analysis.Analytic.IsolatedZeros

-- Released under MIT + No Capture License (MITNC-1.1) as described in the file LICENSE.

/-! Uniform field reset under weak wave loading. The analytic argument
uses one fixed background and only the signal scaling parameter. -/
noncomputable section
namespace Genesis.BathLaws
open Genesis.WedgeLaws Filter Topology

theorem analytic (f g : ℝ → ℝ) (hf : AnalyticOnNhd ℝ f (Set.Icc 0 1))
    (hg : AnalyticOnNhd ℝ g (Set.Icc 0 1)) (h : ∀ᶠ t in 𝓝[>] (0:ℝ), f t=g t) :
    Set.EqOn f g (Set.Icc 0 1) := by
  apply hf.eqOn_of_preconnected_of_frequently_eq hg isPreconnected_Icc (z₀ := 0) (by simp)
  intro ne
  have m : 𝓝[>] (0:ℝ) ≤ 𝓝[≠] 0 := nhdsWithin_mono 0 (fun t ht => ne_of_gt ht)
  exact h.frequently (ne.filter_mono m)

theorem asymptotic (u v : ℕ → ℝ) (a b : ℝ)
    (s : ∀ n, u (n+1)-v (n+1)=u n-v n)
    (l : Tendsto (fun n => u n-v n) atTop (𝓝 (a-b))) : u 0-v 0=a-b := by
  have e (n : ℕ) : u n-v n=u 0-v 0 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [s,ih]
  simp only [e] at l
  exact tendsto_nhds_unique tendsto_const_nhds l

theorem weak (r k : ℝ) (p : 0 ≤ r) (q : r ≤ 3/20) (v : k ≤ r^2/10^6) :
    16*k ≤ 1/2^21 := by nlinarith

theorem warm (r u s k H : ℝ) (hu : 1199/1000*r ≤ u) (hr : 1/10 ≤ r)
    (hs : s ≤ 2*H) (hs0 : 0 ≤ s) (hh : 1/10 ≤ H) (hk : 16*k ≤ 1/2^21) :
    update u k s ≤ H-1/200 := by
  apply max_le (by linarith)
  apply le_trans (sub_le_self _ (by norm_num))
  apply (div_le_iff₀ (by positivity : 0 < 16/11+s+32*u^2)).mpr
  have a : 19145/10000 ≤ 16/11+32*u^2 := by
    have t : 1199/10000 ≤ u := by linarith
    nlinarith only [t]
  have g := mul_le_mul_of_nonneg_left a (show 0 ≤ H-1/200 by linarith)
  rcases le_total H (201/200) with m|m
  · have f := mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr m)
    nlinarith only [f,hk,g,hh,sq_nonneg (H-1/10)]
  · nlinarith only [m,hk,g,mul_nonneg (sub_nonneg.mpr m) hs0]

theorem recover (v h : ℝ) (hv : 1/10 ≤ v) (hh : 0 ≤ h) (u : h ≤ 1/10) :
    1/8 ≤ 10*v*(1+h^2)/(16/11+(6*v/5-1/2^20)*(50*(1+h^2)+40*h)) := by
  have a : 0 < 6*v/5-1/2^20 := by linarith
  apply (le_div_iff₀ (by positivity : 0 < 16/11+(6*v/5-1/2^20)*(50*(1+h^2)+40*h))).mpr
  nlinarith only [hv,mul_nonneg (show 0 ≤ v by linarith) (sub_nonneg.mpr u),
    mul_nonneg (show 0 ≤ v by linarith) (sq_nonneg h),hh,sq_nonneg h]

theorem cool (r u s k H : ℝ) (hu : 1199/1000*r ≤ u) (hr : 1/8 ≤ r)
    (hs : s ≤ 2*H) (hs0 : 0 ≤ s) (hh : 0 ≤ H) (hk : 16*k ≤ 1/2^21) :
    update u k s ≤ max 0 (12/13*H-1/2^21) := by
  apply max_le_max le_rfl
  suffices a : (s+16*k)/(16/11+s+32*u^2) ≤ 12/13*H+1/2^21 by linarith
  apply (div_le_iff₀ (by positivity : 0 < 16/11+s+32*u^2)).mpr
  have a : 13/6 ≤ 16/11+s+32*u^2 := by
    have t : 1199/8000 ≤ u := by linarith
    nlinarith only [t,hs0]
  have g := mul_le_mul_of_nonneg_left a (show 0 ≤ 12/13*H+1/2^21 by positivity)
  linarith only [g,hk,hs]

def bound (n : ℕ) := max (1/10:ℝ) (1-n/200)

theorem resetOn {I : Type} (h u r v k s : ℕ → I → ℝ)
    (P : ℕ → I → Prop) (back : ∀ n i, P (n+1) i → P n i)
    (init : ∀ i, h 0 i ≤ 1)
    (domain : ∀ n i, P n i → 1/10 ≤ r n i ∧ r n i ≤ 3/20 ∧ 1199/1000*r n i ≤ u n i ∧
      1/10 ≤ v n i ∧ k n i ≤ (r n i)^2/10^6 ∧ 0 ≤ s n i)
    (neighbors : ∀ n H, (∀ i, P n i → h n i ≤ H) → ∀ i, P (n+1) i → s n i ≤ 2*H)
    (tick : ∀ n i, h (n+1) i=update (u n i) (k n i) (s n i))
    (radius : ∀ n i, r (n+1) i=10*v n i*(1+h n i^2)/
      (16/11+(6*v n i/5-1/2^20)*(50*(1+h n i^2)+40*h n i))) :
    (∀ n ≥ 180, ∀ i, P n i → h n i ≤ 1/10) ∧ (∀ n ≥ 341, ∀ i, P n i → h n i=0) := by
  have a (n : ℕ) : ∀ i, P n i → h n i ≤ bound n := by
    induction n with
    | zero => intro i _; exact (init i).trans (le_trans (by norm_num : (1:ℝ) ≤ 1-(0:ℕ)/200) (le_max_right _ _))
    | succ n ih =>
      intro i hi
      obtain ⟨p,q,l,_,w,m⟩ := domain n i (back n i hi)
      rw [tick]
      apply le_trans (warm _ _ _ _ _ l p (neighbors n _ ih i hi) m (le_max_left _ _)
        (weak _ _ (by linarith) q w))
      unfold bound
      rw [Nat.cast_succ]
      rcases le_total (1/10:ℝ) (1-n/200) with g|g
      · rw [max_eq_right g]
        exact le_trans (by linarith : _ ≤ 1-((n:ℝ)+1)/200) (le_max_right _ _)
      · rw [max_eq_left g]
        exact le_trans (by norm_num : (1:ℝ)/10-1/200 ≤ 1/10) (le_max_left _ _)
  have b (n : ℕ) (t : 180 ≤ n) (i : I) (hi : P n i) : h n i ≤ 1/10 := by
    have f : (180:ℝ) ≤ n := by exact_mod_cast t
    exact (a n i hi).trans (max_le le_rfl (by linarith))
  have step (n : ℕ) (t : 181 ≤ n) (H : ℝ) (p : 0 ≤ H) (l : ∀ i, P n i → h n i ≤ H) (i : I) (hi : P (n+1) i) :
      h (n+1) i ≤ max 0 (12/13*H-1/2^21) := by
    obtain ⟨m,q,c,_,w,d⟩ := domain n i (back n i hi)
    have y : 1/8 ≤ r n i := by
      obtain _|n := n
      · omega
      rw [radius]
      have nn : 0 ≤ h n i := by
        obtain _|n := n
        · omega
        rw [tick]; exact le_max_left _ _
      exact recover _ _ (domain n i (back _ _ (back _ _ hi))).2.2.2.1 nn (b n (by omega) i (back _ _ (back _ _ hi)))
    rw [tick]
    exact cool _ _ _ _ _ c y (neighbors n H l i hi) d p (weak _ _ (by linarith) q w)
  have decay (j : ℕ) : ∀ i, P (181+j) i → h (181+j) i ≤ (12/13:ℝ)^j/10 := by
    induction j with
    | zero => simpa using b 181 (by decide)
    | succ j ih =>
      intro i hi
      rw [← Nat.add_assoc] at hi
      rw [← Nat.add_assoc,pow_succ]
      exact (step _ (by omega) _ (by positivity) ih i hi).trans
        (max_le (by positivity) (by linarith))
  have extinction (j : ℕ) : ∀ i, P (341+j) i → h (341+j) i ≤ 0 := by
    induction j with
    | zero =>
      intro i hi
      exact (step (181+159) (by decide) _ (by positivity) (decay 159) i hi).trans
        (max_le le_rfl (by norm_num))
    | succ j ih =>
      intro i hi
      rw [← Nat.add_assoc] at hi
      rw [← Nat.add_assoc]
      exact (step _ (by omega) 0 le_rfl ih i hi).trans (by norm_num)
  refine ⟨b,?_⟩
  intro n t i hi
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le t
  apply le_antisymm (extinction j i hi)
  rw [show 341+j=340+j+1 by omega,tick]
  exact le_max_left _ _

theorem reset {I : Type} (h u r v k s : ℕ → I → ℝ)
    (init : ∀ i, h 0 i ≤ 1)
    (domain : ∀ n i, 1/10 ≤ r n i ∧ r n i ≤ 3/20 ∧ 1199/1000*r n i ≤ u n i ∧
      1/10 ≤ v n i ∧ k n i ≤ (r n i)^2/10^6 ∧ 0 ≤ s n i)
    (neighbors : ∀ n H, (∀ i, h n i ≤ H) → ∀ i, s n i ≤ 2*H)
    (tick : ∀ n i, h (n+1) i=update (u n i) (k n i) (s n i))
    (radius : ∀ n i, r (n+1) i=10*v n i*(1+h n i^2)/
      (16/11+(6*v n i/5-1/2^20)*(50*(1+h n i^2)+40*h n i))) :
    (∀ n ≥ 180, ∀ i, h n i ≤ 1/10) ∧ (∀ n ≥ 341, ∀ i, h n i=0) := by
  simpa only [true_implies] using resetOn h u r v k s (fun _ _ => True)
    (fun _ _ _ => trivial) init (fun n i _ => domain n i)
    (fun n H b i _ => neighbors n H (fun j => b j trivial) i) tick radius

/-- Restart the cone at each observation time, keeping the same cut. -/
theorem exterior (h u r v k s : ℕ → ℤ → ℝ)
    (L : ℤ) (init : ∀ n i, h n i ≤ 1)
    (domain : ∀ n i, L ≤ i → 1/10 ≤ r n i ∧ r n i ≤ 3/20 ∧ 1199/1000*r n i ≤ u n i ∧
      1/10 ≤ v n i ∧ k n i ≤ (r n i)^2/10^6 ∧ 0 ≤ s n i)
    (neighbors : ∀ n i, s n i=h n (i-1)+h n (i+1))
    (tick : ∀ n i, h (n+1) i=update (u n i) (k n i) (s n i))
    (radius : ∀ n i, r (n+1) i=10*v n i*(1+h n i^2)/
      (16/11+(6*v n i/5-1/2^20)*(50*(1+h n i^2)+40*h n i))) :
    ∀ n ≥ 341, ∀ i ≥ L+341, h n i=0 := by
  intro n hn j hj
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le' hn
  have e := resetOn (fun m => h (t+m)) (fun m => u (t+m)) (fun m => r (t+m))
    (fun m => v (t+m)) (fun m => k (t+m)) (fun m => s (t+m))
    (fun m i => L+(m:ℤ) ≤ i) (by intros; omega) (init _)
    (fun m i hi => domain _ _ (by omega))
    (fun m H b i hi => by
      rw [neighbors]
      exact add_le_add (b _ (by omega)) (b _ (by omega)) |>.trans (by linarith))
    (fun m i => tick _ i) (fun m i => radius _ i)
  exact e.2 341 le_rfl j (by omega)

theorem scaling (q p : ℝ → ℝ) (f g : ℝ → ℕ → ℝ)
    (hq : AnalyticOnNhd ℝ q (Set.Icc 0 1)) (hp : AnalyticOnNhd ℝ p (Set.Icc 0 1))
    (test : ∀ᶠ a in 𝓝[>] (0:ℝ), f a 0=q a ∧ g a 0=p a ∧
      (∀ n, f a (n+1)-g a (n+1)=f a n-g a n) ∧
      Tendsto (fun n => f a n-g a n) atTop (𝓝 0)) : q 1=p 1 := by
  suffices h : ∀ᶠ a in 𝓝[>] (0:ℝ), q a=p a from analytic q p hq hp h (by simp)
  filter_upwards [test] with a h
  obtain ⟨u,v,r,s⟩ := h
  rw [← u,← v]
  exact sub_eq_zero.mp (by simpa using asymptotic (f a) (g a) 0 0 r (by simpa using s))

end Genesis.BathLaws
