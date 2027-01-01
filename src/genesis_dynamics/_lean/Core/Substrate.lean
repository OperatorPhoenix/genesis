import Mathlib

/-!
# GENESIS Core Saturating Hypergraph Substrate (`Genesis.Core.Substrate`)

Released under MIT + No Capture License (MITNC-1.1) as described in the file LICENSE.

Self-contained Mathlib-only formalization of the canonical saturating hypergraph
update law (matching the ARCHĒ `OL1–OL2` substrate definition identically):
  - `TermSign`, `OneLawTerm`, `OneLawHypergraph`, `State`
  - `shrinkTau`, `ol1Target`, `ol1Step`, `ol1Iter`
  - Strict unit-box enclosure (`ol1Step_abs_lt_one`) and exact dark rest (`ol1Step_exactDarkRest_of_gatedTerms`)
  - Pure-Mathlib locality, Lipschitz, sign-change root, and equivariant tick-projection helpers.

All theorems rest solely on `[Classical.choice, Quot.sound, propext]`.
-/

set_option autoImplicit false

namespace Genesis.Core.Substrate

/-- Real state vector on `N` coordinates. -/
abbrev State (N : ℕ) : Type := Fin N → ℝ

/-- Allowed integer sign `s_e ∈ {-1, 0, +1}` of a monomial term (`zero` = pure denominator shunt). -/
inductive TermSign : Type | neg | zero | pos deriving DecidableEq, Repr

/-- Real value of `TermSign`. -/
def TermSign.toReal : TermSign → ℝ | .neg => -1 | .zero => 0 | .pos => 1

lemma TermSign.abs_toReal_le_one (s : TermSign) : |s.toReal| ≤ 1 := by
  cases s <;> norm_num [TermSign.toReal]

/-- Incoming pure-integer monomial term `e = (s_e, m_e, factors)` on `Fin N`. -/
structure OneLawTerm (N : ℕ) where
  sign : TermSign
  mult : ℕ
  factors : List (Fin N)
  deriving DecidableEq

/-- Monomial product `p_e(z) = ∏_{j ∈ factors} z_j`. -/
def OneLawTerm.evalProd {N : ℕ} (e : OneLawTerm N) (z : Fin N → ℝ) : ℝ :=
  (e.factors.map z).prod

lemma OneLawTerm.evalProd_eq_zero_of_mem {N : ℕ} (e : OneLawTerm N) (z : Fin N → ℝ)
    {j : Fin N} (hj : j ∈ e.factors) (hz : z j = 0) : e.evalProd z = 0 :=
  List.prod_eq_zero (List.mem_map.2 ⟨j, hj, hz⟩)

lemma OneLawTerm.evalProd_congr {N : ℕ} (e : OneLawTerm N) {z1 z2 : Fin N → ℝ}
    (h : ∀ j ∈ e.factors, z1 j = z2 j) : e.evalProd z1 = e.evalProd z2 := by
  unfold OneLawTerm.evalProd; congr 1; exact List.map_congr_left h

/-- Static pure-integer hypergraph on `N` coordinates. -/
structure OneLawHypergraph (N : ℕ) where
  incoming : Fin N → List (OneLawTerm N)

/-- Signed numerator sum `S_i(z) = ∑_{e ∈ in(i)} s_e * m_e * p_e(z)`. -/
def OneLawHypergraph.signedSum {N : ℕ} (G : OneLawHypergraph N) (z : Fin N → ℝ) (i : Fin N) : ℝ :=
  ((G.incoming i).map fun e => e.sign.toReal * (e.mult : ℝ) * e.evalProd z).sum

/-- Divisive denominator sum `D_i(z) = ∑_{e ∈ in(i)} m_e * |p_e(z)|`. -/
def OneLawHypergraph.denomSum {N : ℕ} (G : OneLawHypergraph N) (z : Fin N → ℝ) (i : Fin N) : ℝ :=
  ((G.incoming i).map fun e => (e.mult : ℝ) * |e.evalProd z|).sum

/-- Quiet-rest soft-threshold shrinkage `shrink_τ(y)`. -/
noncomputable def shrinkTau (tau y : ℝ) : ℝ :=
  if tau < y then y - tau else if y < -tau then y + tau else 0

/-- Pre-shrinkage divisive target `(u_i + g S_i(z)) / (g_L + |u_i| + g D_i(z))`. -/
noncomputable def ol1Target {N : ℕ} (g gL : ℝ) (G : OneLawHypergraph N) (u z : Fin N → ℝ)
    (i : Fin N) : ℝ :=
  (u i + g * G.signedSum z i) / (gL + |u i| + g * G.denomSum z i)

/-- Single synchronous deterministic update step. -/
noncomputable def ol1Step {N : ℕ} (g gL tau : ℝ) (G : OneLawHypergraph N) (u z : Fin N → ℝ)
    (i : Fin N) : ℝ :=
  shrinkTau tau (ol1Target g gL G u z i)

/-- Synchronous `t`-step trajectory from initial state `z0` under input stream `u`. -/
noncomputable def ol1Iter {N : ℕ} (g gL tau : ℝ) (G : OneLawHypergraph N)
    (u : ℕ → Fin N → ℝ) (z0 : Fin N → ℝ) : ℕ → Fin N → ℝ
  | 0 => z0
  | t + 1 => ol1Step g gL tau G (u t) (ol1Iter g gL tau G u z0 t)

/-- Every pure-integer hypergraph satisfies `|S_i(z)| ≤ D_i(z)` unconditionally. -/
theorem signedSum_abs_le_denomSum {N : ℕ} (G : OneLawHypergraph N) (z : Fin N → ℝ) (i : Fin N) :
    |G.signedSum z i| ≤ G.denomSum z i := by
  unfold OneLawHypergraph.signedSum OneLawHypergraph.denomSum
  induction G.incoming i with
  | nil => simp
  | cons e es ih =>
    simp only [List.map_cons, List.sum_cons]
    have hma : |(e.mult : ℝ)| = (e.mult : ℝ) := abs_of_nonneg (Nat.cast_nonneg e.mult)
    have hterm : |e.sign.toReal * (e.mult : ℝ) * e.evalProd z| ≤ (e.mult : ℝ) * |e.evalProd z| := by
      rw [abs_mul, abs_mul, hma]
      have hm : 0 ≤ (e.mult : ℝ) * |e.evalProd z| := mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)
      calc |e.sign.toReal| * (e.mult : ℝ) * |e.evalProd z|
          = |e.sign.toReal| * ((e.mult : ℝ) * |e.evalProd z|) := by ring
        _ ≤ 1 * ((e.mult : ℝ) * |e.evalProd z|) :=
            mul_le_mul_of_nonneg_right e.sign.abs_toReal_le_one hm
        _ = (e.mult : ℝ) * |e.evalProd z| := one_mul _
    exact (abs_add_le _ _).trans (add_le_add hterm ih)

lemma denomSum_nonneg {N : ℕ} (G : OneLawHypergraph N) (z : Fin N → ℝ) (i : Fin N) :
    0 ≤ G.denomSum z i :=
  (abs_nonneg _).trans (signedSum_abs_le_denomSum G z i)

lemma shrinkTau_zero {tau : ℝ} (htau : 0 ≤ tau) : shrinkTau tau 0 = 0 := by
  unfold shrinkTau; rw [if_neg (not_lt.2 htau), if_neg (by linarith)]

lemma shrinkTau_abs_le {tau : ℝ} (htau : 0 ≤ tau) (y : ℝ) : |shrinkTau tau y| ≤ |y| := by
  unfold shrinkTau; split_ifs with h1 h2
  · rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]; linarith
  · rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]; linarith
  · simp [abs_nonneg]

/-- `shrinkTau` is `1`-Lipschitz for `0 ≤ tau`. -/
theorem theia_shrinkTau_lipschitz (tau x y : ℝ) (htau : 0 ≤ tau) :
    |shrinkTau tau x - shrinkTau tau y| ≤ |x - y| := by
  unfold shrinkTau
  split_ifs <;> rw [abs_le] <;> constructor <;>
    linarith [le_abs_self (x - y), neg_le_abs (x - y)]

/-- Shrinkage preserves strict `(-1, 1)` unit-box enclosure. -/
theorem shrinkTau_abs_lt_one {tau y : ℝ} (htau : 0 ≤ tau) (hy : |y| < 1) :
    |shrinkTau tau y| < 1 :=
  (shrinkTau_abs_le htau y).trans_lt hy

/-- Unconditional strict `(-1, 1)` instantaneous target confinement for `ol1Step`. -/
theorem ol1Step_abs_lt_one {N : ℕ} (g gL tau : ℝ) (hg : 0 ≤ g) (hgL : 0 < gL) (htau : 0 ≤ tau)
    (G : OneLawHypergraph N) (u z : Fin N → ℝ) (i : Fin N) :
    |ol1Step g gL tau G u z i| < 1 := by
  refine shrinkTau_abs_lt_one htau ?_
  have hSA : |G.signedSum z i| ≤ G.denomSum z i := signedSum_abs_le_denomSum G z i
  have hA : 0 ≤ G.denomSum z i := le_trans (abs_nonneg _) hSA
  have hden : 0 < gL + |u i| + g * G.denomSum z i := by nlinarith [abs_nonneg (u i)]
  change |(u i + g * G.signedSum z i) / (gL + |u i| + g * G.denomSum z i)| < 1
  rw [abs_div, abs_of_pos hden, div_lt_one hden]
  have htri : |u i + g * G.signedSum z i| ≤ |u i| + |g * G.signedSum z i| :=
    abs_add_le (u i) (g * G.signedSum z i)
  rw [abs_mul, abs_of_nonneg hg] at htri
  nlinarith

/-- Exact dark rest when external drive is zero and every active term has a zero factor. -/
theorem ol1Step_exactDarkRest_of_gatedTerms {N : ℕ} (g gL tau : ℝ) (htau : 0 ≤ tau)
    (G : OneLawHypergraph N) (u z : Fin N → ℝ) (i : Fin N) (hu : u i = 0)
    (hgated : ∀ e ∈ G.incoming i, e.sign ≠ .zero → ∃ j ∈ e.factors, z j = 0) :
    ol1Step g gL tau G u z i = 0 := by
  have hS : G.signedSum z i = 0 := by
    unfold OneLawHypergraph.signedSum
    refine List.sum_eq_zero fun x hx => ?_
    rcases List.mem_map.1 hx with ⟨e, he, rfl⟩
    by_cases hs : e.sign = .zero
    · simp [hs, TermSign.toReal]
    · obtain ⟨j, hj, hzj⟩ := hgated e he hs
      rw [e.evalProd_eq_zero_of_mem z hj hzj, mul_zero]
  unfold ol1Step ol1Target
  rw [hu, hS, mul_zero, add_zero, zero_div]
  exact shrinkTau_zero htau

/-- Light-cone propagation bound for local synchronous operators of radius `ρ`. -/
theorem localLaw_lightCone {V A : Type*} (dist : V → V → ℕ) (hself : ∀ v, dist v v = 0)
    (htri : ∀ a b c, dist a c ≤ dist a b + dist b c) (ρ : ℕ) (law : (V → A) → V → A)
    (hloc : ∀ (u u' : V → A) (v : V), (∀ w, dist v w ≤ ρ → u w = u' w) → law u v = law u' v)
    (t : ℕ) (u u' : V → A) (v : V) (h : ∀ w, dist v w ≤ ρ * t → u w = u' w) :
    law^[t] u v = law^[t] u' v := by
  induction t generalizing v with
  | zero => exact h v (by rw [hself]; exact Nat.zero_le _)
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    refine hloc _ _ v fun w hw => ih w fun x hx => h x ?_
    calc dist v x ≤ dist v w + dist w x := htri v w x
      _ ≤ ρ + ρ * n := Nat.add_le_add hw hx
      _ = ρ * (n + 1) := by ring

/-- Strict sign change of a continuous real function on `[x, y]` guarantees an interior root. -/
theorem exists_strict_root_of_sign_change {f : ℝ → ℝ} (hf : Continuous f) {x y : ℝ}
    (hxy : x < y) (hsign : f x * f y < 0) :
    ∃ r ∈ Set.Ioo x y, f r = 0 := by
  have hx_ne : f x ≠ 0 := fun h0 => by rw [h0, zero_mul] at hsign; exact lt_irrefl 0 hsign
  have hy_ne : f y ≠ 0 := fun h0 => by rw [h0, mul_zero] at hsign; exact lt_irrefl 0 hsign
  rcases lt_or_gt_of_ne hx_ne with hx_neg | hx_pos
  · obtain ⟨r, hr_Icc, hfr⟩ := intermediate_value_Icc hxy.le hf.continuousOn
      ⟨hx_neg.le, (by nlinarith : 0 < f y).le⟩
    exact ⟨r, ⟨lt_of_le_of_ne hr_Icc.1 fun h => hx_ne (h ▸ hfr),
      lt_of_le_of_ne hr_Icc.2 fun h => hy_ne (h ▸ hfr)⟩, hfr⟩
  · have h0_mem : (0 : ℝ) ∈ Set.Icc (-f x) (-f y) := ⟨by linarith, by linarith [(by nlinarith : f y < 0)]⟩
    obtain ⟨r, hr_Icc, hfr⟩ := intermediate_value_Icc hxy.le hf.neg.continuousOn h0_mem
    have hfr0 : f r = 0 := by simpa [Pi.neg_apply] using hfr
    exact ⟨r, ⟨lt_of_le_of_ne hr_Icc.1 fun h => hx_ne (h ▸ hfr0),
      lt_of_le_of_ne hr_Icc.2 fun h => hy_ne (h ▸ hfr0)⟩, hfr0⟩

/-- Equivariant iteration transport (`read (actual^[n] s) = step^[n] (read s)`). -/
theorem project_ticks {S Q : Type*} (read : S → Q) (actual : S → S)
    (step : Q → Q) (commutes : ∀ s, read (actual s) = step (read s)) (s : S) (n : ℕ) :
    read (actual^[n] s) = step^[n] (read s) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih (actual s), commutes s]

end Genesis.Core.Substrate
