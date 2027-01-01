import Genesis.DriftLaws

-- Released under MIT + No Capture License (MITNC-1.1) as described in the file LICENSE.

/-! Bare trial 19424, the contact of masks 38 and 140. This module
isolates signed counts, the additive obstruction and reduced tube bounds.
Entry into the tube is external to the estimates. -/
namespace Genesis.ScatterLaws
open Genesis.DriftLaws Genesis.SquareLaws Genesis.Core.Substrate
noncomputable section

theorem contact_counts (i : Fin 4) :
    pairSum (L 38) (R 38) true i = (2* (![(-1:ℤ),1,-1,1] i),2) ∧
    pairSum (R 140) (L 140) true i = (2* (![(1:ℤ),-1,1,1] i),2) := by
  fin_cases i <;> decide +kernel

def middle (a b : ℝ) (i : Fin 4) :=
  let l := pairSum (L 38) (R 38) true i
  let r := pairSum (R 140) (L 140) true i
  clip ((8*l.1*a^3 + 8*r.1*b^3)/(16/11+8*l.2*a^3+8*r.2*b^3))

theorem contact (a b : ℝ) (i : Fin 4) :
    middle a b i =
    let d := clip ((16*a^3-16*b^3)/(16/11+16*a^3+16*b^3))
    let s := gain (16*a^3+16*b^3)
    ![-d,d,-d,s] i := by
  have neg (x : ℝ) : clip (-x) = -clip x := by
    unfold clip shrinkTau
    split_ifs <;> linarith
  simp only [middle, (contact_counts i).1, (contact_counts i).2, gain]
  fin_cases i <;> norm_num <;> try rw [← neg]
  all_goals congr 1 <;> ring

theorem obstruction (p : ℝ → ℝ) (odd : ∀ x, p (-x) = -p x)
    (conserve : p (1/3) + p (-(1/19)) = p (-1) + p 1) :
    p (1/3) = p (1/19) ∧ ¬StrictMono p := by
  rw [odd,odd] at conserve
  have eq : p (1/3) = p (1/19) := by linarith
  exact ⟨eq, fun h => (h (show (1:ℝ)/19 < 1/3 by norm_num)).ne eq.symm⟩

def low : ℝ := 16*(88/100)^3
def slope : ℝ := 48*(89/100)^2

theorem aligned_order {u v : ℝ} (hu : low ≤ u) (h : u < v) :
    gain u < gain v := by
  have a : 0 < 16/11+u := by unfold low at hu; linarith
  have b : 0 < 16/11+v := by linarith
  have g : u/(16/11+u) < v/(16/11+v) := by
    rw [div_lt_div_iff₀ a b]; nlinarith
  have t : 1/2^20 < u/(16/11+u) := by
    rw [lt_div_iff₀ a]; unfold low at hu; linarith
  unfold gain clip shrinkTau
  rw [if_pos t,if_pos (t.trans g)]
  linarith

theorem contraction {u v e : ℝ} (hu : low ≤ u) (hv : low ≤ v)
    (he : 0 ≤ e) (diff : |u-v| ≤ slope*e) :
    |gain u - gain v| ≤ 363/1000*e := by
  have a : 0 < 16/11+u := by unfold low at hu; linarith
  have b : 0 < 16/11+v := by unfold low at hv; linarith
  have t (x : ℝ) (hx : low ≤ x) (d : 0 < 16/11+x) :
      1/2^20 < x/(16/11+x) := by
    rw [lt_div_iff₀ d]; unfold low at hx; linarith
  unfold gain clip shrinkTau
  rw [if_pos (t u hu a), if_pos (t v hv b), sub_sub_sub_cancel_right,
    div_sub_div _ _ a.ne' b.ne',
    show u*(16/11+v)-(16/11+u)*v = 16/11*(u-v) by ring,
    abs_div, abs_mul, abs_of_pos (mul_pos a b),
    abs_of_pos (show (0:ℝ)<16/11 by norm_num), div_le_iff₀ (mul_pos a b)]
  have c : 16/11*slope ≤ 363/1000*((16/11+u)*(16/11+v)) := by
    have z := mul_le_mul (add_le_add_right hu (16/11)) (add_le_add_right hv (16/11))
      (by unfold low; norm_num) a.le
    unfold low at z
    unfold slope
    linarith
  linarith [mul_le_mul_of_nonneg_right c he]

theorem dormant {s d : ℝ} (hd : 0 ≤ d) (hs : |s| ≤ slope / 10000^2) :
    clip (s/(16/11+d)) = 0 := by
  have b : |s/(16/11+d)| ≤ 1/2^20 := by
    rw [abs_div,abs_of_pos (by linarith : 0 < 16/11+d),div_le_iff₀ (by linarith)]
    unfold slope at hs
    linarith
  obtain ⟨l,r⟩ := abs_le.mp b
  unfold clip shrinkTau
  rw [if_neg (not_lt.mpr r), if_neg (not_lt.mpr l)]

theorem cubic_error {a b c x y z e : ℝ}
    (hb : b ∈ Set.Icc (88/100:ℝ) (89/100))
    (hc : c ∈ Set.Icc (88/100:ℝ) (89/100))
    (hx : x ∈ Set.Icc (88/100:ℝ) (89/100))
    (hy : y ∈ Set.Icc (88/100:ℝ) (89/100))
    (ax : |a-x| ≤ e) (by' : |b-y| ≤ e) (cz : |c-z| ≤ e) :
    |a*b*c-x*y*z| ≤ 3*(89/100)^2*e := by
  have h (v : ℝ) (hv : v ∈ Set.Icc (88/100:ℝ) (89/100)) : |v| ≤ 89/100 :=
    abs_le.mpr ⟨by linarith [hv.1],hv.2⟩
  rw [show a*b*c-x*y*z = (a-x)*b*c+x*(b-y)*c+x*y*(c-z) by ring]
  refine (abs_add_le _ _).trans ?_
  apply (add_le_add_left (abs_add_le _ _) _).trans
  simp only [abs_mul]
  have he := (abs_nonneg _).trans ax
  calc
    _ ≤ e*(89/100)*(89/100)+(89/100)*e*(89/100)+(89/100)*(89/100)*e := by
      have b1 := h b hb
      have c1 := h c hc
      have x1 := h x hx
      have y1 := h y hy
      gcongr
    _ = _ := by ring

theorem strict_forever {ι : Type*} (x y u v : ℕ → ι → ℝ)
    (initial : ∀ i, x 0 i < y 0 i)
    (live : ∀ t i, x (t+1) i = gain (u t i) ∧ y (t+1) i = gain (v t i))
    (ordered : ∀ t, (∀ i, x t i < y t i) → ∀ i, low ≤ u t i ∧ u t i < v t i)
    (n : ℕ) : ∀ i, x n i < y n i := by
  induction n with
  | zero => exact initial
  | succ n ih =>
    intro i
    rw [(live n i).1,(live n i).2]
    exact aligned_order (ordered n ih i).1 (ordered n ih i).2

end
end Genesis.ScatterLaws
