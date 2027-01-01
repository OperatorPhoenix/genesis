import Genesis.BathLaws

-- Released under MIT + No Capture License (MITNC-1.1) as described in the file LICENSE.

/-! Local excess from weak compact comparisons. The vacuum, the allowed
states, the cost and the density can all depend on location. -/
noncomputable section
namespace Genesis.DivergenceLaws
open Finset Filter Topology
variable {X : Type}
abbrev World (X : Type) := ℤ → X

def cut (v z : World X) (a b : ℤ) : World X :=
  fun i => if a ≤ i ∧ i ≤ b then z i else v i

def cost (k : ℤ → X → ℝ) (z : World X) (a b : ℤ) := ∑ i ∈ Icc a b, k i (z i)

structure Law (X : Type) where
  R : ℤ
  nonneg : 0 ≤ R
  v : World X
  ok : ℤ → X → Prop
  allowed : ∀ i, ok i (v i)
  k : ℤ → X → ℝ
  pos : ∀ i x, 0 ≤ k i x
  free : ∀ i, k i (v i)=0
  d : World X → ℤ → ℝ
  empty : ∀ i, d v i=0
  locality : ∀ w z i, (∀ j, i-R ≤ j → j ≤ i+R → w j=z j) → d w i=d z i
  total : ∀ w, (∀ i, ok i (w i)) → {i | w i ≠ v i}.Finite →
    (∑ᶠ i, k i (w i)) ≤ 1/10^6 → ∑ᶠ i, d w i=0

variable (L : Law X)

def flux (z : World X) (j : ℤ) :=
  ∑ i ∈ Icc (j+1-2*L.R) j, L.d (cut L.v z (j+1-L.R) (j+L.R)) i

theorem compact (z : World X) (a b : ℤ)
    (ok : ∀ i, a ≤ i → i ≤ b → L.ok i (z i))
    (small : cost L.k z a b ≤ 1/10^6) :
    ∑ i ∈ Icc (a-L.R) (b+L.R), L.d (cut L.v z a b) i=0 := by
  let w := cut L.v z a b
  have eq (i : ℤ) (p : i ∉ Icc a b) : w i=L.v i := by
    exact (if_neg (show ¬(a ≤ i ∧ i ≤ b) from fun h => p (mem_Icc.mpr h)) :
      (if a ≤ i ∧ i ≤ b then z i else L.v i)=L.v i)
  have s : {i | w i ≠ L.v i} ⊆ ↑(Icc a b) := by
    intro i h
    by_contra p
    exact h (eq i p)
  have valid (i : ℤ) : L.ok i (w i) := by
    unfold w cut
    split
    · next h => exact ok i h.1 h.2
    · exact L.allowed i
  have c : ∑ᶠ i, L.k i (w i) ≤ 1/10^6 := by
    rw [finsum_eq_sum_of_support_subset _ (s := Icc a b) (by
      intro i hi
      by_contra p
      exact hi (by change L.k i (w i)=0; rw [eq i p,L.free]))]
    refine le_trans (le_of_eq ?_) small
    apply Finset.sum_congr rfl
    intro i hi
    rw [show w i=z i by simp only [w,cut,if_pos (mem_Icc.mp hi)]]
  have t := L.total w valid ((Icc a b).finite_toSet.subset s) c
  rw [finsum_eq_sum_of_support_subset _ (s := Icc (a-L.R) (b+L.R)) (by
    intro i hi
    by_contra p
    apply hi
    rw [← L.empty i]
    apply L.locality
    intro j l r
    apply eq
    change i ∉ Icc (a-L.R) (b+L.R) at p
    simp only [mem_Icc] at p ⊢
    omega)] at t
  exact t

theorem divide (f : ℤ → ℝ) (l m r : ℤ) (a : l ≤ m+1) (b : m ≤ r) :
    ∑ i ∈ Icc l r, f i = (∑ i ∈ Icc l m, f i) + ∑ i ∈ Icc (m+1) r, f i := by
  have d : Disjoint (Icc l m) (Icc (m+1) r) := by
    rw [Finset.disjoint_left]
    simp only [mem_Icc]
    omega
  have e : Icc l r=Icc l m ∪ Icc (m+1) r := by
    ext i
    simp only [mem_union,mem_Icc]
    omega
  rw [e,Finset.sum_union d]

theorem local_word (z : World X) (j : ℤ)
    (ok : ∀ i, j-L.R ≤ i → i ≤ j+L.R → L.ok i (z i))
    (small : cost L.k z (j-L.R) (j+L.R) ≤ 1/10^6) :
    L.d z j = flux L z j - flux L z (j-1) := by
  let w := cut L.v z (j-L.R) (j+L.R)
  let v := cut L.v z (j+1-L.R) (j+L.R)
  have r := L.nonneg
  have s : cost L.k z (j+1-L.R) (j+L.R) ≤ 1/10^6 := by
    apply le_trans _ small
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro i; simp only [mem_Icc]; omega
    · exact fun i _ _ => L.pos i _
  have p := compact L z _ _ ok small
  have q := compact L z _ _ (fun i l u => ok i (by omega) u) s
  rw [show j-L.R-L.R=j-2*L.R by ring, show j+L.R+L.R=j+2*L.R by ring,
    divide _ _ j _ (by omega) (by omega),divide _ _ (j-1) j (by omega) (by omega),
    sub_add_cancel,Icc_self,Finset.sum_singleton] at p
  rw [show j+1-L.R-L.R=j+1-2*L.R by ring,show j+L.R+L.R=j+2*L.R by ring,
    divide _ _ j _ (by omega) (by omega)] at q
  have right : ∑ i ∈ Icc (j+1) (j+2*L.R), L.d w i =
      ∑ i ∈ Icc (j+1) (j+2*L.R), L.d v i := by
    apply Finset.sum_congr rfl
    intro i h
    apply L.locality
    intro k a b
    rw [mem_Icc] at h
    unfold w v cut
    split_ifs <;> first | rfl | omega
  have left : ∑ i ∈ Icc (j-2*L.R) (j-1), L.d w i = flux L z (j-1) := by
    unfold flux
    rw [sub_add_cancel]
    apply Finset.sum_congr rfl
    intro i h
    apply L.locality
    intro k a b
    rw [mem_Icc] at h
    unfold w cut
    split_ifs <;> first | rfl | omega
  have center : L.d w j=L.d z j := by
    apply L.locality
    intro k a b
    exact if_pos ⟨a,b⟩
  change (_ + L.d w j) + _ = 0 at p
  unfold flux at left ⊢
  unfold w v at right
  unfold w at left center p
  linarith only [p,q,right,left,center]

theorem overlap (z y : World X) (j : ℤ)
    (same : ∀ i, j+1-L.R ≤ i → i ≤ j+L.R → z i=y i) :
    flux L z j=flux L y j := by
  have a : cut L.v z (j+1-L.R) (j+L.R)=cut L.v y (j+1-L.R) (j+L.R) := by
    funext i
    unfold cut
    split
    · next h => exact same i h.1 h.2
    · rfl
  unfold flux
  rw [a]

theorem extend (z : ℝ → World X) (j : ℤ)
    (ok : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i, j-L.R ≤ i → i ≤ j+L.R → L.ok i (z t i))
    (small : Tendsto (fun t => cost L.k (z t) (j-L.R) (j+L.R)) (𝓝[>] (0:ℝ)) (𝓝 0))
    (signal : ∀ a b i, AnalyticOnNhd ℝ (fun t => L.d (cut L.v (z t) a b) i) (Set.Icc 0 1)) :
    L.d (z 1) j = flux L (z 1) j - flux L (z 1) (j-1) := by
  have af (m : ℤ) : AnalyticOnNhd ℝ (fun t => flux L (z t) m) (Set.Icc 0 1) := by
    convert! Finset.analyticOnNhd_sum
      (f := fun i t => L.d (cut L.v (z t) (m+1-L.R) (m+L.R)) i)
      (Icc (m+1-2*L.R) m) (fun i _ => signal _ _ i) using 1
    funext t
    simp only [flux,Finset.sum_apply]
  have ad : AnalyticOnNhd ℝ (fun t => L.d (z t) j) (Set.Icc 0 1) := by
    have e (t : ℝ) : L.d (z t) j=L.d (cut L.v (z t) (j-L.R) (j+L.R)) j := by
      apply L.locality
      intro i a b
      exact (if_pos ⟨a,b⟩).symm
    simp_rw [e]
    exact signal _ _ _
  apply Genesis.BathLaws.analytic _ _ ad ((af j).sub (af (j-1))) _ (by simp : (1:ℝ) ∈ Set.Icc 0 1)
  filter_upwards [ok,small.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/10^6))] with t h p
  exact local_word L _ _ h (le_of_lt p)

theorem segment (z : World X) (a : ℤ) (n : ℕ)
    (h : ∀ i ∈ Finset.range n, L.d z (a+i)=flux L z (a+i)-flux L z (a+i-1)) :
    ∑ i ∈ Finset.range n, L.d z (a+i) = flux L z (a+n-1)-flux L z (a-1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,h n (mem_range.mpr (by omega)),ih (fun i p => h i (mem_range.mpr (Nat.lt_succ_of_lt (mem_range.mp p))))]
    rw [show a+((n+1:ℕ):ℤ)-1=a+n by omega]
    ring

end Genesis.DivergenceLaws
