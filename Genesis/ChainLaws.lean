import Mathlib

-- Released under MIT + No Capture License (MITNC-1.1) as described in the file LICENSE.

/-! A chained binary experiment conditional on the same past. Joint
probabilities need only exist one edge at a time. Orient the last edge
by complementing its second endpoint, and complement the initial
marginal at the wrap. All entropies are in bits. -/
noncomputable section
namespace Genesis.ChainLaws
open Real

structure Edge where
  pp : ℝ
  pm : ℝ
  mp : ℝ
  mm : ℝ
  pos : 0 ≤ pp ∧ 0 ≤ pm ∧ 0 ≤ mp ∧ 0 ≤ mm
  norm : pp + pm + mp + mm = 1

def left (e : Edge) := e.pp + e.pm
def right (e : Edge) := e.pp + e.mp
def wrong (e : Edge) := e.pm + e.mp
def corr (e : Edge) := e.pp + e.mm - e.pm - e.mp

theorem edge_gap (e : Edge) : |right e - left e| ≤ wrong e := by
  unfold right left wrong
  exact abs_le.mpr (by constructor <;> linarith [e.pos])

theorem tent_half (p : ℝ) (lo : 0 ≤ p) (hi : p ≤ 1/2) :
    2*p * log 2 ≤ binEntropy p := by
  have h := strictConcave_binEntropy.concaveOn.2
    (show (2:ℝ)⁻¹ ∈ Set.Icc (0:ℝ) 1 by constructor <;> norm_num)
    (show (0:ℝ) ∈ Set.Icc (0:ℝ) 1 by constructor <;> norm_num)
    (show 0 ≤ 2*p by linarith) (show 0 ≤ 1-2*p by linarith)
    (show 2*p + (1-2*p) = 1 by ring)
  simp only [smul_eq_mul,binEntropy_two_inv,binEntropy_zero,mul_zero,add_zero,
    show 2*p * 2⁻¹ = p by ring] at h
  exact h

theorem tent (p : ℝ) (lo : 0 ≤ p) (hi : p ≤ 1) :
    1 - |2*p - 1| ≤ binEntropy p / log 2 := by
  apply (le_div_iff₀ (log_pos (by norm_num : (1:ℝ) < 2))).mpr
  by_cases h : p ≤ 1/2
  · rw [abs_of_nonpos (by linarith : 2*p-1 ≤ 0),show 1 - -(2*p-1) = 2*p by ring]
    exact tent_half p lo h
  · rw [abs_of_nonneg (by linarith : 0 ≤ 2*p-1),show 1 - (2*p-1) = 2*(1-p) by ring]
    simpa using tent_half (1-p) (by linarith) (by linarith)

/-- p_i is the probability of + at the start of oriented edge i.
p_n is the complementary probability at vertex zero. -/
structure Chain (n : ℕ) where
  edge : ℕ → Edge
  p : ℕ → ℝ
  start : ∀ i < n, left (edge i) = p i
  wrap : p n = 1 - p 0

variable {n : ℕ}

def tv (c : Chain n) (i : ℕ) := |c.p (i+1) - right (c.edge i)|
def cost (c : Chain n) := ∑ i ∈ Finset.range n, (wrong (c.edge i) + tv c i)

theorem loop (c : Chain n) : |2*c.p 0-1| ≤ cost c := by
  have t := Finset.sum_range_sub c.p n
  rw [c.wrap, show 1 - c.p 0 - c.p 0 = -(2*c.p 0 - 1) by ring] at t
  rw [← abs_neg,← t]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i hi
  rw [← c.start i (Finset.mem_range.mp hi)]
  unfold tv
  exact (abs_sub_le _ (right (c.edge i)) _).trans
    (by rw [add_comm]; exact add_le_add_left (edge_gap _) _)

theorem bits (c : Chain n) (hn : 0 < n) :
    1 - cost c ≤ binEntropy (c.p 0) / log 2 := by
  refine (sub_le_sub_left (loop c) 1).trans (tent _ ?_ ?_)
  all_goals rw [← c.start 0 hn]; unfold left; linarith [(c.edge 0).pos,(c.edge 0).norm]

theorem ideal (c : Chain n) (hn : 0 < n)
    (ns : ∀ i < n, tv c i = 0)
    (target : ∀ i < n, corr (c.edge i) = cos (π/n)) :
    1 - n*(1-cos (π/n))/2 ≤ binEntropy (c.p 0) / log 2 := by
  have h : cost c = ∑ _i ∈ Finset.range n, (1-cos (π/n))/2 := by
    apply Finset.sum_congr rfl
    intro i hi
    have e := Finset.mem_range.mp hi
    rw [ns i e,← target i e]
    unfold wrong corr
    linarith [(c.edge i).norm]
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,← mul_div_assoc] at h
  rw [← h]
  exact bits c hn


def info (p : ℝ) := negMulLog p / log 2

theorem split (w p : ℝ) :
    info (w*p) + info (w*(1-p)) - info w = w * (binEntropy p / log 2) := by
  unfold info
  rw [negMulLog_mul,negMulLog_mul,binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  ring

/-- Arbitrary finite partition by prior histories, including zero-mass
cells. Extending a history with the observed first endpoint splits its
mass exactly. Other edges use that same history for conditioning. -/
structure Round (I : Type) [Fintype I] (n : ℕ) where
  w : I → ℝ
  pos : ∀ h, 0 ≤ w h
  norm : ∑ h, w h = 1
  c : I → Chain n

variable {I : Type} [Fintype I]

def before (r : Round I n) := ∑ h, info (r.w h)
def after (r : Round I n) := ∑ h,
  (info (r.w h * (r.c h).p 0) + info (r.w h * (1-(r.c h).p 0)))
def loss (r : Round I n) := ∑ h, r.w h * cost (r.c h)

theorem growth (r : Round I n) (hn : 0 < n) :
    1 - loss r ≤ after r - before r := by
  unfold loss after before
  rw [← r.norm,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro h _
  rw [r.norm,split]
  exact (show r.w h - r.w h * cost (r.c h) = r.w h * (1 - cost (r.c h)) by ring).le.trans
    (mul_le_mul_of_nonneg_left (bits _ hn) (r.pos h))

/-- Only averaged correlations are needed. The TV penalties are
averaged *after* taking absolute values at each history. -/
theorem observed (r : Round I n) (hn : 0 < n)
    (ns : ∀ h, 0 < r.w h → ∀ i < n, tv (r.c h) i = 0)
    (target : ∀ i < n, (∑ h, r.w h * corr ((r.c h).edge i)) = cos (π/n)) :
    1 - n*(1-cos (π/n))/2 ≤ after r - before r := by
  have h : loss r = ∑ _i ∈ Finset.range n, (1-cos (π/n))/2 := by
    unfold loss cost
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    have e := Finset.mem_range.mp hi
    rw [← target i e,← r.norm,← Finset.sum_sub_distrib,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    rcases (r.pos j).eq_or_lt with h0|hp
    · rw [← h0]; ring
    rw [ns j hp i e,add_zero]
    have q : wrong ((r.c j).edge i) = (1 - corr ((r.c j).edge i))/2 := by
      unfold wrong corr
      linarith [((r.c j).edge i).norm]
    rw [q]
    ring
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,← mul_div_assoc] at h
  rw [← h]
  exact growth r hn

/-- Arbitrary history types per time, with explicit accounting of the
actual transcript entropy at each split. No independence over time. -/
theorem schedule {J : ℕ → Type} [∀ t, Fintype (J t)] (T : ℕ)
    (r : ∀ t, Round (J t) n) (H : ℕ → ℝ)
    (ledger : ∀ t < T, after (r t) - before (r t) = H (t+1) - H t)
    (lower : ℕ → ℝ) (h : ∀ t < T, lower t ≤ after (r t) - before (r t)) :
    ∑ t ∈ Finset.range T, lower t ≤ H T - H 0 := by
  rw [← Finset.sum_range_sub H T]
  exact Finset.sum_le_sum fun t ht =>
    (h t (Finset.mem_range.mp ht)).trans_eq (ledger t (Finset.mem_range.mp ht))

theorem repeated {J : ℕ → Type} [∀ t, Fintype (J t)] (T : ℕ)
    (r : ∀ t, Round (J t) n) (H : ℕ → ℝ) (hn : 0 < n)
    (ledger : ∀ t < T, after (r t) - before (r t) = H (t+1) - H t)
    (ns : ∀ t < T, ∀ h, 0 < (r t).w h → ∀ i < n, tv ((r t).c h) i = 0)
    (target : ∀ t < T, ∀ i < n, (∑ h, (r t).w h * corr (((r t).c h).edge i)) = cos (π/n)) :
    T * (1 - n*(1-cos (π/n))/2) ≤ H T - H 0 := by
  simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] using schedule T r H ledger (fun _ => 1 - n*(1-cos (π/n))/2)
    (fun t ht => observed _ hn (ns t ht) (target t ht))


/-- Entropy ceiling for any list of possible complete transcripts.
Generic initial real coordinates need not have finite support. -/
theorem ceiling (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (norm : ∑ i, p i = 1) :
    ∑ i, info (p i) ≤ log (Fintype.card I) / log 2 := by
  have ne : Nonempty I := by
    by_contra! h
    simp at norm
  let k : ℝ := Fintype.card I
  have hk : 0 < k := by unfold k; positivity
  have point (i : I) :
      negMulLog (p i) ≤ p i * log k + (1/k - p i) := by
    rcases (hp i).eq_or_lt with h|h
    · rw [← h]; simp [hk.le]
    have q := log_le_sub_one_of_pos (show 0 < 1/k / p i by positivity)
    rw [log_div (by positivity) h.ne',log_div one_ne_zero hk.ne',log_one] at q
    have e := mul_le_mul_of_nonneg_right q h.le
    rw [sub_mul _ 1,div_mul_cancel₀ _ h.ne'] at e
    unfold negMulLog
    linarith
  have b := Finset.sum_le_sum (s := Finset.univ) (fun i _ => point i)
  rw [Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_sub_distrib,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,norm] at b
  have cancel : (Fintype.card I : ℝ) * (1/k) = 1 := by
    change k * (1/k) = 1
    field_simp
  rw [cancel,sub_self,add_zero,one_mul] at b
  unfold info
  rw [← Finset.sum_div]
  exact div_le_div_of_nonneg_right b (log_pos (by norm_num : (1:ℝ) < 2)).le


/-- Under a fixed schedule a deterministic seed maps to one entire
history. The mass on each distinct history may be arbitrary. -/
theorem seed_cap {Y : Type} [DecidableEq Y] (history : I → Y)
    (p : ↥(Finset.univ.image history) → ℝ) (hp : ∀ i, 0 ≤ p i)
    (norm : ∑ i, p i = 1) :
    ∑ i, info (p i) ≤ log (Fintype.card I) / log 2 := by
  have nonempty : Nonempty ↥(Finset.univ.image history) := by
    by_contra! h
    simp at norm
  refine (ceiling p hp norm).trans (div_le_div_of_nonneg_right (log_le_log
    (by positivity) ?_) (log_pos (by norm_num : (1:ℝ) < 2)).le)
  exact_mod_cast (show Fintype.card ↥(Finset.univ.image history) ≤ Fintype.card I by
    rw [Fintype.card_coe,← Finset.card_univ]
    exact Finset.card_image_le)


/-- The history weights at the next step account for exactly the entropy
of the previous binary split. A finite seed bound applies only if the
final entropy is that of complete histories from this fixed schedule. -/
theorem finite_budget {J : ℕ → Type} [∀ t, Fintype (J t)] (T : ℕ)
    (r : ∀ t, Round (J t) n) (hn : 0 < n)
    (ledger : ∀ t < T, after (r t) = before (r (t+1)))
    (ns : ∀ t < T, ∀ h, 0 < (r t).w h → ∀ i < n, tv ((r t).c h) i = 0)
    (target : ∀ t < T, ∀ i < n, (∑ h, (r t).w h * corr (((r t).c h).edge i)) = cos (π/n))
    {Y : Type} [DecidableEq Y] (history : I → Y)
    (p : ↥(Finset.univ.image history) → ℝ) (hp : ∀ i, 0 ≤ p i)
    (norm : ∑ i, p i = 1) (final : before (r T) = ∑ i, info (p i)) :
    before (r 0) + T * (1 - n*(1-cos (π/n))/2) ≤ log (Fintype.card I) / log 2 := by
  have low := repeated T r (fun t => before (r t)) hn
    (fun t ht => by rw [ledger t ht]) ns target
  have high := seed_cap history p hp norm
  linarith

end Genesis.ChainLaws
