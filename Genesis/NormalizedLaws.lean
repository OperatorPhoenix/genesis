import Genesis.CurrentLaws

-- Released under MIT + No Capture License (MITNC-1.1) as described in the file LICENSE.

/-! Product and local banks in radius coordinates. These are reduced
paired rows, without a claim of extraction from a particular CSR array. -/
noncomputable section
namespace Genesis.NormalizedLaws
open Genesis.CarryLaws Genesis.CurrentLaws Genesis.Core.Substrate

theorem polarization (u v x y : ℝ) :
    (u+x)*(v+y)-(u+x)*(v-y)-(u-x)*(v+y)+(u-x)*(v-y) = 4*x*y ∧
    (u+x)*(v+y)+(u+x)*(v-y)+(u-x)*(v+y)+(u-x)*(v-y) = 4*u*v := by
  constructor <;> ring

def Safe (u r : ℝ) := 1/10 ≤ r ∧ r ≤ 3/20 ∧ 1199/1000*r ≤ u ∧ u ≤ 121/100*r

theorem paired (u r d h x : ℝ) (safe : Safe u r) (hd : 0 < d)
    (hu : u = h/d-τ) (hx : |x| ≤ r) (s : Bool) :
    τ < rail h (d*x) s / d ∧
    shrinkTau τ (rail h (d*x) s / d) = rail u x s := by
  have g : |x| < u := by unfold Safe at safe; linarith
  have e : rail h (d*x) s / d = rail u x s + τ := by
    cases s <;> simp only [rail,hu] <;> norm_num <;> field_simp <;> ring
  have a := abs_lt.mp g
  have b : τ < rail u x s + τ := by cases s <;> simp [rail] <;> linarith
  rw [e,shrinkTau,if_pos b]
  exact ⟨b,by ring⟩

def den (l k u w : ℝ) := 16/11+152*l*k+8*w*u^2
def rad (p q d : ℝ) := 40*(p*q)/d
def mean (p q w t d : ℝ) := (48*(p*q)+4*(w*t))/d-τ

theorem bounds (l p k q u r w t : ℝ) (hl : Safe l p) (hk : Safe k q)
    (hs : Safe u r) (hw : 0 ≤ w ∧ w ≤ 1) (ht : 0 ≤ t ∧ t ≤ 9/10000) :
    let d := den l k u w
    0 < d ∧ Safe (mean p q w t d) (rad p q d) := by
  unfold Safe at hl hk hs
  have hp : 0 < p := by linarith
  have hq : 0 < q := by linarith
  have hu : 0 ≤ u := by linarith
  have ha : 0 ≤ l := by linarith
  have hb : 0 ≤ k := by linarith
  have lo := mul_le_mul hl.1 hk.1 (by norm_num) hp.le
  have hi := mul_le_mul hl.2.1 hk.2.1 hq.le (by norm_num)
  have vl := mul_le_mul hl.2.2.1 hk.2.2.1 (by positivity) ha
  have vh := mul_le_mul hl.2.2.2 hk.2.2.2 hb (by positivity)
  have us : u^2 ≤ (121/100*(3/20))^2 := by
    exact pow_le_pow_left₀ hu (by linarith) _
  have ws := mul_le_mul hw.2 us (sq_nonneg _) (by norm_num)
  have wt := mul_le_mul hw.2 ht.2 ht.1 (by norm_num)
  have hw0 := hw.1
  have wt0 := mul_nonneg hw0 ht.1
  have d : 0 < den l k u w := by unfold den; positivity
  have a : 1014/10000 ≤ rad p q (den l k u w) := by
    apply (le_div_iff₀ d).mpr
    unfold den
    linarith only [lo,vh,ws]
  have b : rad p q (den l k u w) ≤ 1413/10000 := by
    apply (div_le_iff₀ d).mpr
    unfold den
    linarith only [hi,vl,mul_nonneg hw0 (sq_nonneg u)]
  have c : 119999/100000*rad p q (den l k u w) ≤ mean p q w t (den l k u w) := by
    unfold rad at a ⊢
    unfold mean τ
    have nn := mul_nonneg wt0 (inv_nonneg.mpr d.le)
    simp only [div_eq_mul_inv] at a ⊢
    linarith only [a,nn]
  have e : mean p q w t (den l k u w) ≤ 1209/1000*rad p q (den l k u w) := by
    unfold mean rad τ
    rw [← mul_div_assoc]
    apply le_trans (sub_le_self _ (by norm_num))
    apply (div_le_div_iff_of_pos_right d).mpr
    linarith only [lo,wt]
  exact ⟨d,by unfold Safe; refine ⟨?_,?_,?_,?_⟩ <;> linarith only [a,b,c,e]⟩

theorem simulate (p q d x y : ℝ) (hp : 0 < p) (hq : 0 < q) (hd : 0 < d) :
    (24*x*q-32*p*y)/d / rad p q d = xout (x/p) (y/q) ∧
    (32*x*q+24*p*y)/d / rad p q d = yout (x/p) (y/q) := by
  unfold xout yout rad
  constructor <;> field_simp <;> ring

variable {ι : Type}
structure Bank (ι : Type) where
  u : ι → ℝ
  r : ι → ℝ
  wave : Wave ι

def powAt (z : Bank ι) (i : ι) :=
  (z.r i*z.wave.1 i)^2 + (z.r i*z.wave.2 i)^2

def step (l k : Equiv.Perm ι) (w : ℝ) (z : Bank ι) : Bank ι :=
  let d := fun i => den (z.u (l i)) (z.u (k i)) (z.u i) w
  ⟨fun i => mean (z.r (l i)) (z.r (k i)) w (powAt z i) (d i),
   fun i => rad (z.r (l i)) (z.r (k i)) (d i),
   transport l k z.wave⟩

variable [Fintype ι]
def Valid (z : Bank ι) := (∀ i, Safe (z.u i) (z.r i)) ∧ energy z.wave ≤ 1/25

theorem power_bound (z : Bank ι) (v : Valid z) (i : ι) :
    0 ≤ powAt z i ∧ powAt z i ≤ 9/10000 := by
  have e : z.wave.1 i ^ 2 + z.wave.2 i ^ 2 ≤ energy z.wave :=
    Finset.single_le_sum (f := fun j => z.wave.1 j ^ 2 + z.wave.2 j ^ 2)
      (fun j _ => by positivity) (Finset.mem_univ i)
  have a := v.1 i
  unfold Safe at a
  have h := mul_le_mul (pow_le_pow_left₀ (show 0 ≤ z.r i by linarith) a.2.1 2)
    (e.trans v.2) (by positivity) (by norm_num)
  unfold powAt
  exact ⟨by positivity,by linarith only [h]⟩

theorem valid_step (l k : Equiv.Perm ι) (w : ℝ) (hw : 0 ≤ w ∧ w ≤ 1)
    (z : Bank ι) (v : Valid z) : Valid (step l k w z) :=
  ⟨fun i => (bounds _ _ _ _ _ _ _ _ (v.1 (l i)) (v.1 (k i))
    (v.1 i) hw (power_bound z v i)).2, (conserved l k z.wave).le.trans v.2⟩

theorem all_ticks (s : Equiv.Perm ι) (w : ℝ) (hw : 0 ≤ w ∧ w ≤ 1)
    (z : Bank ι) (v : Valid z) (n : ℕ) :
    let b := (step s.symm s w)^[n] z
    Valid b ∧ energy b.wave = energy z.wave ∧ E s b.wave = E s z.wave ∧ P s b.wave = P s z.wave := by
  induction n with
  | zero => exact ⟨v,rfl,rfl,rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    let b := (step s.symm s w)^[n] z
    have a := invariant s b.wave
    exact ⟨valid_step _ _ _ hw b ih.1,(conserved _ _ b.wave).trans ih.2.1,
      a.1.trans ih.2.2.1,a.2.trans ih.2.2.2⟩

def fieldDen (u h : ℝ) := 16/11+50*u*(1+h^2)+40*u*h
def fieldRad (u r h : ℝ) := 10*r*(1+h^2)/fieldDen u h
def fieldMean (u r h : ℝ) := 12*r*(1+h^2)/fieldDen u h-τ

theorem field_safe (u r h : ℝ) (s : Safe u r) (v : 0 ≤ h ∧ h ≤ 1) :
    0 < fieldDen u h ∧ Safe (fieldMean u r h) (fieldRad u r h) := by
  unfold Safe at s
  have hu : 0 < u := by linarith
  have hh := v.1
  have d : 0 < fieldDen u h := by unfold fieldDen; positivity
  have lo : 1/10 ≤ fieldRad u r h := by
    apply (le_div_iff₀ d).mpr
    unfold fieldDen
    have p := mul_le_mul_of_nonneg_left (sq_nonneg (1-h)) hu.le
    have q := mul_le_mul_of_nonneg_right s.2.2.2 (show 0 ≤ 1+h^2 by positivity)
    have n := mul_le_mul_of_nonneg_right s.1 (sq_nonneg h)
    linarith only [p,q,n,s.1,sq_nonneg h]
  have hi : fieldRad u r h ≤ 3/20 := by
    apply (div_le_iff₀ d).mpr
    unfold fieldDen
    have p := mul_le_mul_of_nonneg_right s.2.2.1 (show 0 ≤ 1+h^2 by positivity)
    have q := mul_le_mul_of_nonneg_right s.2.1 (sq_nonneg h)
    have a := mul_le_mul_of_nonneg_right (show (1:ℝ)/10 ≤ u by linarith) hh
    have b : h^2 ≤ h := by nlinarith [v.2]
    linarith only [p,q,a,b,s.2.1,hh]
  have e : fieldMean u r h = 6/5 * fieldRad u r h - τ := by
    unfold fieldMean fieldRad
    ring
  rw [e]
  unfold Safe τ
  exact ⟨d,lo,hi,by linarith,by linarith⟩

def fx (h x y : ℝ) := ((1-h^2)*x-2*h*y)/(1+h^2)
def fy (h x y : ℝ) := (2*h*x+(1-h^2)*y)/(1+h^2)

theorem rotation (h x y : ℝ) : fx h x y ^ 2 + fy h x y ^ 2 = x^2+y^2 := by
  have t : 0 < 1+h^2 := by positivity
  unfold fx fy
  field_simp
  ring

def field (h : ι → ℝ) (z : Bank ι) : Bank ι :=
  ⟨fun i => fieldMean (z.u i) (z.r i) (h i),fun i => fieldRad (z.u i) (z.r i) (h i),
   (fun i => fx (h i) (z.wave.1 i) (z.wave.2 i),
    fun i => fy (h i) (z.wave.1 i) (z.wave.2 i))⟩

theorem field_energy (h : ι → ℝ) (z : Bank ι) :
    energy (field h z).wave = energy z.wave := by simp only [energy,field,rotation]

theorem exchange (l k : Equiv.Perm ι) (h : ι → ℝ) (hh : ∀ i, 0 ≤ h i ∧ h i ≤ 1)
    (a b : Bank ι) (ha : Valid a) (hb : Valid b) :
    Valid (field h b) ∧ Valid (step l k 0 a) ∧
      energy (field h b).wave + energy (step l k 0 a).wave = energy a.wave + energy b.wave :=
  ⟨⟨fun i => (field_safe _ _ _ (hb.1 i) (hh i)).2,(field_energy h b).le.trans hb.2⟩,
    valid_step l k 0 (by norm_num) a ha,by
      rw [field_energy]; change _ + energy (transport l k a.wave) = _
      rw [conserved,add_comm]⟩

theorem live (z : Bank ι) (v : Valid z) (i : ι) :
    |z.r i| < z.u i ∧ |z.r i * z.wave.1 i| < z.u i ∧ |z.r i * z.wave.2 i| < z.u i := by
  have s := v.1 i
  unfold Safe at s
  have b := (power_bound z v i).2
  unfold powAt at b
  have p : (1:ℝ)/10 < z.u i := by linarith
  refine ⟨abs_lt.mpr ⟨by linarith,by linarith⟩,?_,?_⟩ <;> apply abs_lt.mpr <;>
    constructor <;> nlinarith [sq_nonneg (z.r i * z.wave.1 i),sq_nonneg (z.r i * z.wave.2 i)]

theorem field_simulate (r h d x y : ℝ) (hr : 0 < r) (hd : 0 < d) :
    (10*((1-h^2)*x-2*h*y)/d) / (10*r*(1+h^2)/d) = fx h (x/r) (y/r) ∧
    (10*(2*h*x+(1-h^2)*y)/d) / (10*r*(1+h^2)/d) = fy h (x/r) (y/r) := by
  have t : 0 < 1+h^2 := by positivity
  unfold fx fy
  constructor <;> field_simp

theorem field_history (l k : Equiv.Perm ι) (a b : ℕ → Bank ι) (h : ℕ → ι → ℝ)
    (hh : ∀ n i, 0 ≤ h n i ∧ h n i ≤ 1)
    (ha : Valid (a 0)) (hb : Valid (b 0))
    (fa : ∀ n, a (n+1) = field (h n) (b n)) (fb : ∀ n, b (n+1) = step l k 0 (a n))
    (n : ℕ) : Valid (a n) ∧ Valid (b n) ∧
      energy (a n).wave + energy (b n).wave = energy (a 0).wave + energy (b 0).wave := by
  induction n with
  | zero => exact ⟨ha,hb,rfl⟩
  | succ n ih =>
    rw [fa,fb]
    have e := exchange l k (h n) (hh n) _ _ ih.1 ih.2.1
    exact ⟨e.1,e.2.1,e.2.2.trans ih.2.2⟩

end Genesis.NormalizedLaws
