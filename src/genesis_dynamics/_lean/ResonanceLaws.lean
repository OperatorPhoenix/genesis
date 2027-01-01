import Mathlib

-- Released under MIT + No Capture License (MITNC-1.1) as described in the file LICENSE.

/-! Algebra of the resonance test. The determinant and the two forcing
symbols are explicit inputs. No Taylor expansion or locality of an
arbitrary proposed density is assumed to follow from this calculation. -/
noncomputable section
namespace Genesis.ResonanceLaws
open Set

def τ : ℝ := 1/2^20
def valid (g : ℝ) := g=0 ∨ g=7 ∨ g=8
def u (g : ℝ) := (10-16/11-10*τ)/(if g=0 then 36 else 54)
def v (g : ℝ) := if g=0 then u g/2+5*τ/2 else (6*u g+10*τ-4*g*(u g)^2)/(2*g)
def scale (g : ℝ) := (if g=0 then v g else 2*v g)/10
def S (r : ℝ) := (r+2+1/r)/(3/5)^2-2
def d (g r : ℝ) := (if g=0 then 18 else 32+8*g*u g) + 8*S r
def b (g : ℝ) := if g=0 then 4 else 2*g
def X (g r : ℝ) := ((if g=0 then 8 else 4+8*g*u g)-(u g+τ)*d g r)/10
def Y (g : ℝ) := (1-u g-τ)*b g/10
def Z (g r : ℝ) := -scale g * d g r
def W (g : ℝ) := 1-scale g*b g
def det (g r : ℝ) := (1-r*X g r)*(1-r*W g)-r^2*Y g*Z g r

theorem bracket {g : ℝ} (h : valid g) : 0 < det g 1 ∧ det g 2 < 0 := by
  rcases h with rfl|rfl|rfl <;> norm_num [det,X,Y,Z,W,d,b,S,scale,u,v,τ]

theorem root {g : ℝ} (h : valid g) : ∃ r ∈ Ioo (1:ℝ) 2, det g r = 0 := by
  have a : ContinuousOn (det g) (Icc 1 2) := by
    intro r hr
    have ne : r ≠ 0 := by linarith [hr.1]
    apply ContinuousAt.continuousWithinAt
    unfold det X Z d S
    fun_prop (disch := assumption)
  obtain ⟨lo,hi⟩ := bracket h
  obtain ⟨r,hr,e⟩ := intermediate_value_Icc' (by norm_num : (1:ℝ) ≤ 2) a
    (show (0:ℝ) ∈ Icc (det g 2) (det g 1) from ⟨hi.le,lo.le⟩)
  exact ⟨r,⟨hr.1.lt_of_ne (by rintro rfl; linarith),
    hr.2.lt_of_ne (by rintro rfl; linarith)⟩,e⟩

def first (g r : ℝ) := 1-r*W g
def second (g r : ℝ) := r*Z g r
def load (g r : ℝ) := d g r*first g r+b g*second g r

theorem eigen {g r : ℝ} (e : det g r = 0) :
    r*(X g r * first g r + Y g * second g r) = first g r ∧
    r*(Z g r * first g r + W g * second g r) = second g r ∧
    load g r = d g r*(1-r) := by
  unfold det at e
  unfold load first second
  refine ⟨by nlinarith only [e],by ring,?_⟩
  unfold W Z
  ring

theorem driven {g r : ℝ} (h : valid g) (hr : r ∈ Ioo (1:ℝ) 2) (e : det g r = 0) :
    load g r < 0 := by
  have rp : 0 < r := by linarith [hr.1]
  have sp : 0 < S r := by unfold S; rw [sub_pos,lt_div_iff₀ (by norm_num : (0:ℝ) < (3/5)^2)]; linarith [one_div_pos.mpr rp]
  have dp : 0 < d g r := by
    rcases h with rfl|rfl|rfl <;> norm_num [d,u,τ] <;> linarith
  rw [(eigen e).2.2]
  exact mul_neg_of_pos_of_neg dp (by linarith [hr.1])

theorem mode {r : ℝ} (hr : r ∈ Ioo (1:ℝ) 2) :
    ∃ μ q : ℝ, 1 < μ ∧ μ^2 = r ∧ 3 < q ∧ μ+1/μ = 3/5*(q+1/q) := by
  let μ := Real.sqrt r
  have rt : μ^2 = r := Real.sq_sqrt (by linarith [hr.1])
  have a : 1 < μ := by nlinarith [Real.sqrt_nonneg r,hr.1,show μ ≥ 0 from Real.sqrt_nonneg r]
  have p : 0 < μ := by linarith
  have lo : 2 < μ + 1/μ := by
    rw [← sub_lt_iff_lt_add',(lt_div_iff₀ p)]
    nlinarith
  have hi : μ + 1/μ < 9/4 := by
    rw [← lt_sub_iff_add_lt',(div_lt_iff₀ p)]
    nlinarith [hr.2]
  let f := fun q : ℝ => 3/5*(q+1/q)
  have h : ContinuousOn f (Icc 3 4) := by
    intro x hx
    have hn : x ≠ 0 := by linarith [hx.1]
    apply ContinuousAt.continuousWithinAt
    unfold f
    fun_prop (disch := assumption)
  have l : f 3 < μ + 1/μ := by unfold f; linarith
  have u : μ+1/μ < f 4 := by unfold f; linarith
  obtain ⟨q,hq,e⟩ := intermediate_value_Icc (by norm_num : (3:ℝ) ≤ 4) h
    (show μ+1/μ ∈ Icc (f 3) (f 4) from ⟨l.le,u.le⟩)
  exact ⟨μ,q,a,rt,hq.1.lt_of_ne (by rintro rfl; linarith),e.symm⟩


def QE (μ : ℝ) := 1-(μ+1/μ)^2/4
def QP (μ q : ℝ) := (3/5)*(q-1/q)*(μ-1/μ)/4

theorem symbols {μ q : ℝ} (hm : 1 < μ) (hq : 3 < q) :
    QE μ < 0 ∧ 0 < QP μ q ∧ QP μ (1/q) = -QP μ q := by
  have p : 0 < μ := by linarith
  have u : 0 < q := by linarith
  have lo : 2 < μ+1/μ := by
    rw [← sub_lt_iff_lt_add',lt_div_iff₀ p]
    nlinarith
  have a : 0 < μ-1/μ := sub_pos.mpr ((div_lt_iff₀ p).mpr (by nlinarith))
  have b : 0 < q-1/q := sub_pos.mpr ((div_lt_iff₀ u).mpr (by nlinarith))
  refine ⟨by unfold QE; nlinarith,by unfold QP; positivity,?_⟩
  unfold QP
  rw [one_div_one_div]
  ring

theorem exponent {μ q r : ℝ} (hm : 1 < μ) (hq : 3 < q) (e : μ^2=r)
    (disp : μ+1/μ = 3/5*(q+1/q)) : S r = q^2 + 1/q^2 := by
  have u : 0 < q := by linarith
  have p : 0 < μ := by linarith
  have z := congrArg (fun t : ℝ => t^2) disp
  unfold S
  rw [← e]
  field_simp at z ⊢
  nlinarith only [z]

/-- A proposed correction at the two reciprocal modes must satisfy
these scalar residual equations. A common nonzero normalization can
be absorbed into each unknown coefficient. -/
def residual (r μ q load α β c : ℝ) :=
  c - (μ^2/r)*c - load*(α*QE μ+β*QP μ q)

theorem incompatible {r μ q L α β c d : ℝ} (hm : 1 < μ) (hq : 3 < q)
    (e : μ^2=r) (hl : L ≠ 0)
    (one : residual r μ q L α β c = 0)
    (two : residual r μ (1/q) L α β d = 0) : α = 0 ∧ β = 0 := by
  obtain ⟨h,k,y⟩ := symbols hm hq
  have rp : 0 < r := by nlinarith
  unfold residual at one two
  rw [e,div_self rp.ne',one_mul,sub_self,zero_sub,neg_eq_zero] at one two
  rw [y] at two
  have a := (mul_eq_zero.mp one).resolve_left hl
  have b := (mul_eq_zero.mp two).resolve_left hl
  exact ⟨(mul_eq_zero.mp (by linarith : α*QE μ = 0)).resolve_right h.ne,
    (mul_eq_zero.mp (by linarith : β*QP μ q = 0)).resolve_right k.ne'⟩

/-- A polynomial already cleared of Laurent powers. Its construction
from a local Taylor residual is an explicit premise, not a conclusion. -/
theorem interpolate (R : ℕ) (modes : Finset ℂ) (p : Polynomial ℂ)
    (degree : p.natDegree ≤ 8*(R+1)) (enough : 8*(R+1) < modes.card)
    (zeros : ∀ z ∈ modes, p.eval z = 0) :
    p = 0 := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' p modes zeros
      (degree.trans_lt enough)


theorem wave {μ q : ℝ} (hm : 1 < μ) (hq : 0 < q)
    (disp : μ+1/μ = 3/5*(q+1/q)) :
    ∃ x y : ℝ, 0 < x^2+y^2 ∧ 3/5*x/q-4/5*q*y = μ*x ∧ 4/5*x/q+3/5*q*y = μ*y := by
  have p : 0 < μ := by linarith
  refine ⟨-(4/5)*q,μ-3/5/q,?_,?_,?_⟩
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (by nlinarith)) (sq_nonneg _)
  · ring
  · field_simp at disp ⊢
    nlinarith only [disp]

theorem range_limit (i j k R : ℤ)
    (a : |i| ≤ R+1) (b : |j| ≤ R+1) (c : |k| ≤ R+1) :
    |i+j-2*k| ≤ 4*(R+1) := by
  obtain ⟨_,_⟩ := abs_le.mp a
  obtain ⟨_,_⟩ := abs_le.mp b
  obtain ⟨_,_⟩ := abs_le.mp c
  exact abs_le.mpr (by constructor <;> linarith)

theorem obstruction {g : ℝ} (h : valid g) :
    ∃ r μ q : ℝ, r ∈ Ioo (1:ℝ) 2 ∧ det g r = 0 ∧ 1 < μ ∧ μ^2=r ∧ 3 < q ∧
      μ+1/μ = 3/5*(q+1/q) ∧ S r = q^2+1/q^2 ∧ load g r < 0 ∧
      ∀ α β c d, residual r μ q (load g r) α β c = 0 →
        residual r μ (1/q) (load g r) α β d = 0 → α = 0 ∧ β = 0 := by
  obtain ⟨r,hr,e⟩ := root h
  obtain ⟨μ,q,hm,m,hq,disp⟩ := mode hr
  have a := driven h hr e
  exact ⟨r,μ,q,hr,e,hm,m,hq,disp,exponent hm hq m disp,a,
    fun _ _ _ _ => incompatible hm hq m a.ne⟩


/-- Apply the two-mode test to one cleared residual polynomial. The
evaluation hypotheses are the interface to a proposed Taylor expansion. -/
theorem polynomial_test {r μ q L α β c d : ℝ} (hm : 1 < μ) (hq : 3 < q)
    (e : μ^2=r) (hl : L ≠ 0)
    (R : ℕ) (modes : Finset ℂ) (p : Polynomial ℂ)
    (degree : p.natDegree ≤ 8*(R+1)) (enough : 8*(R+1) < modes.card)
    (zeros : ∀ z ∈ modes, p.eval z = 0)
    (k t : ℂ) (hk : k ≠ 0) (ht : t ≠ 0)
    (plus : p.eval (q:ℂ) = k * (residual r μ q L α β c : ℂ))
    (minus : p.eval ((1/q:ℝ):ℂ) = t * (residual r μ (1/q) L α β d : ℂ)) :
    α = 0 ∧ β = 0 := by
  have z := interpolate R modes p degree enough zeros
  rw [z,Polynomial.eval_zero] at plus minus
  apply incompatible (α := α) (β := β) (c := c) (d := d) hm hq e hl
  · exact_mod_cast (mul_eq_zero.mp plus.symm).resolve_left hk
  · exact_mod_cast (mul_eq_zero.mp minus.symm).resolve_left ht

end Genesis.ResonanceLaws
