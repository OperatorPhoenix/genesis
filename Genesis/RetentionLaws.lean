import Genesis.SquareLaws
import Mathlib.Topology.MetricSpace.Contracting

-- Released under MIT + No Capture License (MITNC-1.1) as described in the file LICENSE.

/-! GENESIS. Isolated arms with synchronized hubs, on the positive
active branch. The return-map bounds are separate hypotheses. -/
namespace Genesis.RetentionLaws
open Genesis.Core.Substrate
noncomputable section

def τ : ℝ := 1/2^20
def D (A b : ℝ) := 16/11 + 32*A*b^2 + 39*b^3 + 76*A^2*b
def E (A b : ℝ) := 7*b^3-76*A^2*b
def raw (A b z : ℝ) := (32*b^2*z+E A b)/D A b
def out (A b z : ℝ) := shrinkTau τ (raw A b z)
def shape (p : ℝ × ℝ) : ℝ × ℝ :=
  ((32*p.1*p.2^2+2*E p.1 p.2)/D p.1 p.2-2*τ,raw p.1 p.2 p.2-τ)
def ratio (x y b : ℝ) := (x-y)/(2*b-x-y)

theorem affine_ratio (x y b k w : ℝ) (hk : k ≠ 0) (h : 2*b-x-y ≠ 0) :
    2*(k*b+w)-(k*x+w)-(k*y+w) ≠ 0 ∧
    ratio (k*x+w) (k*y+w) (k*b+w) = ratio x y b := by
  have a : 2*(k*b+w)-(k*x+w)-(k*y+w) = k*(2*b-x-y) := by ring
  refine ⟨a.symm ▸ mul_ne_zero hk h,?_⟩
  unfold ratio
  rw [a,show k*x+w-(k*y+w)=k*(x-y) by ring,mul_div_mul_left _ _ hk]

theorem active_reduction {x y b : ℝ} (hx : 0<x) (hy : 0<y) (hb : 0<b)
    (sep : 2*b-x-y ≠ 0) (u : τ < raw (x+y) b x)
    (v : τ < raw (x+y) b y) (w : τ < raw (x+y) b b) :
    let f := out (x+y) b
    (f x + f y,f b) = shape (x+y,b) ∧
    2*f b-f x-f y ≠ 0 ∧ ratio (f x) (f y) (f b) = ratio x y b := by
  have lin (z : ℝ) (h : τ < raw (x+y) b z) :
      out (x+y) b z = (32*b^2/D (x+y) b)*z+(E (x+y) b/D (x+y) b-τ) := by
    unfold out shrinkTau
    rw [if_pos h]
    unfold raw
    ring
  dsimp only
  rw [lin x u,lin y v,lin b w]
  constructor
  · unfold shape raw
    dsimp
    apply Prod.ext <;> dsimp <;> ring
  · exact affine_ratio _ _ _ _ _ (by unfold D; positivity) sep

theorem reconstruct {A b I : ℝ} (sep : A < 2*b) (small : |I| ≤ 1/50)
    (room : (2*b-A)/50 < A) :
    let x := (A+I*(2*b-A))/2
    let y := (A-I*(2*b-A))/2
    0<x ∧ 0<y ∧ x+y=A ∧ ratio x y b = I := by
  have h : 0 < 2*b-A := by linarith
  have l := mul_le_mul_of_nonneg_right (abs_le.mp small).1 h.le
  have r := mul_le_mul_of_nonneg_right (abs_le.mp small).2 h.le
  refine ⟨by linarith,by linarith,by ring,?_⟩
  unfold ratio
  apply (div_eq_iff (by linarith)).mpr
  ring

/-- Fixed shape forces unit gain and zero common offset. -/
theorem fixed_constraints {A b : ℝ} (ha : 0<A) (hb : 0<b) (sep : A ≠ 2*b)
    (fix : shape (A,b) = (A,b)) :
    D A b = 32*b^2 ∧ E A b = τ*(32*b^2) := by
  have hd : 0 < D A b := by unfold D; positivity
  simp only [shape,raw,Prod.mk.injEq] at fix
  have s := (div_eq_iff hd.ne').mp (sub_eq_iff_eq_add.mp fix.1)
  have z := (div_eq_iff hd.ne').mp (sub_eq_iff_eq_add.mp fix.2)
  have j : (D A b-32*b^2)*(A-2*b) = 0 := by linarith
  have h := sub_eq_zero.mp ((mul_eq_zero.mp j).resolve_right (sub_ne_zero.mpr sep))
  rw [h] at z
  exact ⟨h,by linarith⟩

theorem fixed_box {A b : ℝ} (ha : 0<A) (hb : 0<b) (sep : A ≠ 2*b)
    (fix : shape (A,b) = (A,b)) :
    1/5 < b ∧ b < 3/5 ∧ 3/10 < A/b ∧ A/b < 31/100 := by
  obtain ⟨d,e⟩ := fixed_constraints ha hb sep fix
  unfold D at d
  unfold E τ at e
  have a : 0 < A*b^2 := by positivity
  have c : 0 < A^2*b := by positivity
  have l : 1/5 < b := by
    by_contra! h
    nlinarith [show 0<b^3 by positivity]
  have t : 76*A^2 = 7*b^2-(32/2^20)*b :=
    mul_right_cancel₀ hb.ne' (by linarith)
  have low : 3/10 < A/b := by
    rw [lt_div_iff₀ hb]
    by_contra! h
    nlinarith [mul_pos hb (sub_pos.mpr l)]
  have high : A/b < 31/100 := by
    rw [div_lt_iff₀ hb]
    by_contra! h
    nlinarith
  refine ⟨l,?_,low,high⟩
  by_contra! h
  have w := (lt_div_iff₀ hb).mp low
  have m := mul_lt_mul_of_pos_right w (sq_pos_of_pos hb)
  have n := mul_lt_mul_of_pos_right (pow_lt_pow_left₀ w (by positivity) (n:=2) (by decide)) hb
  linarith [mul_le_mul_of_nonneg_right h (sq_nonneg b),sq_nonneg b]

/-- Jacobian entries after substituting D=32b², A=r b and the fixed
point equations in the reduced quotient-rule expressions. -/
def entries (r b : ℝ) :=
  let u := 32+152*r
  let v := 64*r+117+76*r^2
  ((32-304*r-(r*b+2*τ)*u)/32,
   (64*r+42-152*r^2-(r*b+2*τ)*v)/32,
   (-152*r-(b+τ)*u)/32,
   (117-76*r^2-(b+τ)*v)/32)

def poly (r b x : ℝ) :=
  let (j,k,l,m) := entries r b
  x^2-(j+m)*x+(j*m-k*l)

theorem flip_test {r b : ℝ} (lo : 3/10 < r) (hi : r < 31/100)
    (pos : 0<b) (top : b < 3/5) : poly r b (-1) < 0 := by
  have s : (3/10)^2 < r^2 := pow_lt_pow_left₀ lo (by norm_num) (n:=2) (by decide)
  have t : r^2 < (31/100)^2 := pow_lt_pow_left₀ hi (by linarith) (n:=2) (by decide)
  have z : (3/10)^3 < r^3 := pow_lt_pow_left₀ lo (by norm_num) (n:=3) (by decide)
  have e : -167 < 456*r^3 + 1311*r^2 - 2196*r + 384 := by linarith
  have identity : poly r b (-1) =
      -(b*(456*r^3+1311*r^2-2196*r+384) - 304*r^2*τ - 304*r^2 +
       2560*r*τ + 2432*r + 980*τ - 596)/64 := by
    unfold poly entries
    dsimp
    ring
  rw [identity]
  apply div_neg_of_neg_of_pos _ (by norm_num)
  apply neg_neg_of_pos
  have aux := mul_lt_mul_of_pos_left e pos
  norm_num [τ]
  linarith only [lo,t,aux,top]

theorem below_minus_one (u v : ℝ) (h : 1+u+v<0) :
    ∃ x : ℝ, x < -1 ∧ x^2-u*x+v = 0 := by
  let a := -(2+|u|+|v|)
  have l : a < -1 := by unfold a; linarith [abs_nonneg u,abs_nonneg v]
  have p : 0 < a^2-u*a+v := by
    have e : 2+|v| ≤ -a+u := by unfold a; linarith [neg_le_abs u]
    nlinarith [mul_le_mul_of_nonneg_left e (show 0 ≤ -a by linarith),neg_le_abs v,abs_nonneg v]
  obtain ⟨x,hx,eq⟩ := intermediate_value_Icc' l.le
    (show ContinuousOn (fun t => t^2-u*t+v) (Set.Icc a (-1)) by fun_prop)
    (show 0 ∈ Set.Icc ((-1)^2-u*(-1)+v) (a^2-u*a+v) from ⟨by linarith,p.le⟩)
  refine ⟨x,lt_of_le_of_ne hx.2 ?_,eq⟩
  intro he
  rw [he] at eq
  linarith

theorem fixed_multiplier {A b : ℝ} (ha : 0<A) (hb : 0<b) (sep : A ≠ 2*b)
    (fix : shape (A,b) = (A,b)) : ∃ x : ℝ, x < -1 ∧ poly (A/b) b x = 0 := by
  obtain ⟨_,top,lo,hi⟩ := fixed_box ha hb sep fix
  have h := flip_test lo hi hb top
  unfold poly at h ⊢
  dsimp only at h ⊢
  apply below_minus_one
  linarith

theorem period_four {X : Type*} (F : X → X) (x : X) (h : F^[4] x = x)
    (g : F^[2] x ≠ x) : Function.minimalPeriod F x = 4 := by
  have d := (show Function.IsPeriodicPt F 4 x from h).minimalPeriod_dvd
  have n : ¬ Function.minimalPeriod F x ∣ 2 := fun k =>
    g (Function.isPeriodicPt_iff_minimalPeriod_dvd.mpr k)
  have le := Nat.le_of_dvd (by decide : 0 < 4) d
  generalize Function.minimalPeriod F x = p at *
  interval_cases p <;> norm_num at *

open scoped NNReal
theorem return_certificate (s : Set (ℝ × ℝ)) (complete : IsComplete s)
    (into : Set.MapsTo (shape^[4]) s s)
    (bound : ContractingWith (7/10 : ℝ≥0) (into.restrict (shape^[4]) s s))
    (apart : ∀ p ∈ s, shape^[2] p ∉ s) {p} (start : p ∈ s) :
    ∃ q ∈ s, Function.minimalPeriod shape q = 4 := by
  obtain ⟨q,hq,f,_⟩ := ContractingWith.exists_fixedPoint' complete into bound start
    (edist_ne_top _ _)
  exact ⟨q,hq,period_four shape q f (fun eq => apart q hq (eq.symm ▸ hq))⟩

lemma quotient {f g : ℝ → ℝ} {u v w r : ℝ} (hf : HasDerivAt f u 0)
    (hg : HasDerivAt g v 0) (h : g 0 ≠ 0) (e : f 0 / g 0 = r) :
    HasDerivAt (fun t => f t/g t-w) ((u-r*v)/g 0) 0 := by
  convert ((hf.div hg h).sub_const w) using 1 <;> try rfl
  rw [← e]
  field_simp

/- Differentiate along every real direction, tying the characteristic
polynomial to the two components of the actual reduced map at a fixed shape. -/
set_option maxHeartbeats 1400000 in
theorem entries_correct {A b : ℝ} (ha : 0<A) (hb : 0<b) (sep : A ≠ 2*b)
    (fix : shape (A,b) = (A,b)) (u v : ℝ) :
    let (j,k,l,m) := entries (A/b) b
    HasDerivAt (fun t : ℝ => (shape (A+t*u,b+t*v)).1) (j*u+k*v) 0 ∧
    HasDerivAt (fun t : ℝ => (shape (A+t*u,b+t*v)).2) (l*u+m*v) 0 := by
  let X := fun t : ℝ => A+t*u
  let B := fun t : ℝ => b+t*v
  let Y := fun t => D (X t) (B t)
  let S := fun t => 32*X t*(B t)^2+2*E (X t) (B t)
  let Z := fun t => 32*(B t)^2*B t+E (X t) (B t)
  have x : HasDerivAt X u 0 := by
    simpa [X] using (((hasDerivAt_id' (0:ℝ)).mul_const u).const_add A)
  have y : HasDerivAt B v 0 := by
    simpa [B] using (((hasDerivAt_id' (0:ℝ)).mul_const v).const_add b)
  have p := (x.const_mul 32).mul (y.pow 2)
  have q := (y.pow 3).const_mul 39
  have r := ((x.pow 2).const_mul 76).mul y
  have ds := ((p.const_add (16/11)).add q).add r
  have de := ((y.pow 3).const_mul 7).sub r
  have du := p.add (de.const_mul 2)
  have dv := (((y.pow 2).const_mul 32).mul y).add de
  have den : Y 0 = 32*b^2 := by
    simpa [X,B,Y] using (fixed_constraints ha hb sep fix).1
  have hn : Y 0 ≠ 0 := by rw [den]; positivity
  simp only [shape,raw,Prod.mk.injEq] at fix
  have s : S 0/Y 0=A+2*τ := by simpa [S,Y,X,B] using sub_eq_iff_eq_add.mp fix.1
  have z : Z 0/Y 0=b+τ := by simpa [Z,Y,X,B] using sub_eq_iff_eq_add.mp fix.2
  constructor
  · convert quotient (w:=2*τ) du ds hn s using 1 <;> try rfl
    simp only [X,B,Pi.pow_apply,Pi.add_apply,Pi.mul_apply,zero_mul,add_zero]
    have hd := (fixed_constraints ha hb sep (by simp only [shape,raw,Prod.mk.injEq]; exact fix)).1
    unfold D at hd
    rw [hd]
    field_simp
    ring
  · convert quotient (w:=τ) dv ds hn z using 1 <;> try rfl
    simp only [X,B,Pi.pow_apply,Pi.add_apply,Pi.mul_apply,zero_mul,add_zero]
    have hd := (fixed_constraints ha hb sep (by simp only [shape,raw,Prod.mk.injEq]; exact fix)).1
    unfold D at hd
    rw [hd]
    field_simp
    ring

def left (p : ℝ × ℝ) (I : ℝ) := (p.1+I*(2*p.2-p.1))/2
def right (p : ℝ × ℝ) (I : ℝ) := (p.1-I*(2*p.2-p.1))/2
def Interior (p : ℝ × ℝ) := 0 < p.2 ∧ p.1 < 2*p.2 ∧ (2*p.2-p.1)/50 < p.1

/-- Positivity of the next lifted shape is enough to justify use of
the active branch, including both arms at the endpoints of the interval. -/
theorem lift_shape (p : ℝ × ℝ) {I : ℝ} (small : |I| ≤ 1/50)
    (inside : Interior (shape p)) :
    out p.1 p.2 (left p I) = left (shape p) I ∧
    out p.1 p.2 (right p I) = right (shape p) I ∧
    out p.1 p.2 p.2 = (shape p).2 := by
  have h (x y : ℝ) (hy : 0 < y) (e : raw p.1 p.2 x-τ=y) :
      out p.1 p.2 x = y := by
    unfold out shrinkTau
    rw [if_pos (by linarith)]
    exact e
  obtain ⟨a,b,_⟩ := reconstruct inside.2.1 small inside.2.2
  refine ⟨h _ _ a ?_,h _ _ b ?_,h _ _ inside.1 rfl⟩ <;>
    simp only [raw,left,right,shape] <;> ring

/-- A scalar return certificate in the product sup metric. -/
theorem return_ball {p : ℝ × ℝ} {r : ℝ} (hr : 0 < r)
    (lip : LipschitzOnWith (7/10 : ℝ≥0) (shape^[4]) (Metric.closedBall p r))
    (center : dist (shape^[4] p) p ≤ 3/10*r)
    (apart : ∀ x ∈ Metric.closedBall p r, shape^[2] x ∉ Metric.closedBall p r) :
    ∃ q ∈ Metric.closedBall p r, Function.minimalPeriod shape q = 4 := by
  have h0 := Metric.mem_closedBall_self hr.le (x:=p)
  have into : Set.MapsTo (shape^[4]) (Metric.closedBall p r) (Metric.closedBall p r) := by
    intro x hx
    have b := lip.dist_le_mul x hx p h0
    norm_num at b
    change dist (shape^[4] x) (shape^[4] p) ≤ 7/10*dist x p at b
    rw [Metric.mem_closedBall] at hx ⊢
    linarith [dist_triangle (shape^[4] x) (shape^[4] p) p]
  exact return_certificate _ Metric.isClosed_closedBall.isComplete into
    ⟨by norm_num,lip.mapsToRestrict into⟩ apart h0

end
end Genesis.RetentionLaws
