import Mathlib
import Genesis.DressedLaws

-- Released under MIT + No Capture License (MITNC-1.1) as described in the file LICENSE.

/-! Recalibration under truncation. The finite index covers all occupied
sites and all receiver supports of the comparison. Coordinates need not
be consecutive. The held background is implicit in the truncation map. -/
noncomputable section
namespace Genesis.LocalMomentLaws
open Finset
variable {I : Type} [Fintype I]

def total (μ : I → ℝ) := ∑ i, μ i
def moment (z : I → ℤ) (μ : I → ℝ) := ∑ i, (z i:ℝ)*μ i
def tail (z : I → ℤ) (μ : I → ℝ) (j : ℤ) := ∑ i, if j ≤ z i then μ i else 0

structure Calibrated (z : I → ℤ) (R : ℤ) (μ ν : I → ℝ) : Prop where
  equal : total ν = total μ
  cut : ∀ s : Set I, ∃ w : I → ℝ, (∀ i, 0 ≤ w i) ∧
    (∀ i, (∀ k, |z k-z i| ≤ R → k ∈ s) → w i=ν i) ∧
    total w=∑ i, s.indicator μ i

theorem tails (z : I → ℤ) (R : ℤ) (μ ν : I → ℝ) (h : Calibrated z R μ ν) (j : ℤ) :
    tail z ν j ≤ tail (fun i => z i+R) μ j := by
  obtain ⟨w,p,l,e⟩ := h.cut {k | j ≤ z k+R}
  have a : tail z ν j ≤ total w := by
    apply Finset.sum_le_sum
    intro i _
    split
    next g =>
      apply le_of_eq
      symm
      apply l
      intro k hk
      change j ≤ z k+R
      have t := (abs_le.mp hk).1
      omega
    exact p i
  apply a.trans_eq
  rw [e]
  apply sum_congr rfl
  intro i _
  by_cases u : j ≤ z i+R <;> simp [Set.indicator,u]

theorem layer (j l : ℤ) (N : ℕ) (p : l ≤ j) (q : j ≤ l+N) (x : ℝ) :
    (∑ k ∈ range N, if l+(k:ℤ)+1 ≤ j then x else 0) = (j:ℝ)*x-l*x := by
  have a : (range N).filter (fun k : ℕ => l+(k:ℤ)+1 ≤ j) = range (j-l).toNat := by
    ext k
    simp only [mem_filter,mem_range]
    omega
  rw [← sum_filter,a,sum_const,card_range,nsmul_eq_mul,← Int.cast_natCast,
    Int.toNat_of_nonneg (by omega),Int.cast_sub,sub_mul]

theorem layers (z : I → ℤ) (μ : I → ℝ) (l : ℤ) (N : ℕ)
    (p : ∀ i, l ≤ z i) (q : ∀ i, z i ≤ l+N) :
    (∑ k ∈ range N, tail z μ (l+k+1))=moment z μ-l*total μ := by
  unfold tail moment total
  rw [sum_comm,Finset.mul_sum,← sum_sub_distrib]
  exact sum_congr rfl (fun i _ => layer _ _ _ (p i) (q i) _)

theorem transport (z : I → ℤ) (R : ℤ) (μ ν : I → ℝ) (h : Calibrated z R μ ν) :
    moment z ν ≤ moment z μ+R*total μ := by
  let w := fun i => z i+R
  obtain ⟨l,a⟩ := ((Set.finite_range z).union (Set.finite_range w)).bddBelow
  obtain ⟨u,b⟩ := ((Set.finite_range z).union (Set.finite_range w)).bddAbove
  let n := (u-l).toNat
  have high (i : I) : z i ≤ l+n := by
    have e : z i ≤ u := b (Or.inl ⟨i,rfl⟩)
    unfold n; omega
  have high' (i : I) : w i ≤ l+n := by
    have e : w i ≤ u := b (Or.inr ⟨i,rfl⟩)
    unfold n; omega
  have d := sum_le_sum (s := range n) (fun k _ => tails z R μ ν h (l+k+1))
  rw [layers z ν l n (fun i => a (Or.inl ⟨i,rfl⟩)) high,
    layers w μ l n (fun i => a (Or.inr ⟨i,rfl⟩)) high',h.equal] at d
  have e : moment w μ=moment z μ+R*total μ := by
    simp [moment,w,total,add_mul,sum_add_distrib,Finset.mul_sum]
  linarith

theorem center (z : I → ℤ) (R : ℤ) (μ ν : I → ℝ) (h : Calibrated z R μ ν)
    (pos : 0 < total μ) :
    |moment z ν/total ν - moment z μ/total μ| ≤ R := by
  have g : Calibrated (fun i => -z i) R μ ν := by
    refine ⟨h.equal,fun s => ?_⟩
    obtain ⟨w,p,l,e⟩ := h.cut s
    refine ⟨w,p,fun i b => l i (fun k m => b k ?_),e⟩
    rwa [show -z k - -z i= -(z k-z i) by ring,abs_neg]
  have k := transport _ _ _ _ g
  have a (f : I → ℝ) : moment (fun i => -z i) f= -moment z f := by
    simp [moment,sum_neg_distrib]
  rw [a,a] at k
  rw [h.equal,← sub_div,abs_div,abs_of_pos pos,div_le_iff₀ pos,abs_le]
  constructor <;> linarith [transport _ _ _ _ h]

theorem chord (z : I → ℤ) (R : ℤ) (μ ν : Fin 3 → I → ℝ)
    (h : ∀ i, Calibrated z R (μ i) (ν i)) (pos : ∀ i, 0 < total (μ i))
    (t : Fin 3 → ℝ) (c v : ℝ)
    (p : t 0 ≤ t 1) (q : t 1 ≤ t 2) (k : t 0 < t 2)
    (inertial : ∀ i, moment z (ν i)/total (ν i)=c+v*t i) :
    let X := fun i => moment z (μ i)/total (μ i)
    |X 1-((t 2-t 1)*X 0+(t 1-t 0)*X 2)/(t 2-t 0)| ≤ 2*(R:ℝ) := by
  intro X
  apply Genesis.DressedLaws.interpolate X t c v _ p q k
  intro i
  rw [← inertial i,abs_sub_comm]
  exact center _ _ _ _ (h i) (pos i)

end Genesis.LocalMomentLaws
