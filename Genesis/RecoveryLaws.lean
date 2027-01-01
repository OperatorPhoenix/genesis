import Genesis.MovingSquareLaws

-- Released under MIT + No Capture License (MITNC-1.1) as described in the file LICENSE.

/-! GENESIS. A local tube around the prepared direct orbit. A disturbance
is an additive change to the input state before the synchronous update. -/
namespace Genesis.RecoveryLaws
open Genesis.SquareLaws
open Genesis.MovingSquareLaws
open Genesis.Core.Substrate
noncomputable section

def radius : ℝ := 1/1000^3
def noise : ℝ := 1/1000^4
def rate : ℝ := 486/1000
def lower : ℝ := 16/11+16*(87/100)^3
def next (e δ : ℝ) := rate*e + 209*δ

lemma cubic {x y z u v w e : ℝ}
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hv : |v| ≤ 1) (hw : |w| ≤ 1)
    (h : |x-u| ≤ e) (i : |y-v| ≤ e) (j : |z-w| ≤ e) :
    |x*y*z-u*v*w| ≤ 3*e := by
  have a {p q : ℝ} (hp : |p| ≤ 1) (hq : |q| ≤ e) : |p*q| ≤ e := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg q) hp).trans hq
  rw [show x*y*z-u*v*w = x*(y*(z-w)) + x*(w*(y-v)) + v*(w*(x-u)) by ring]
  apply (abs_add_le _ _).trans
  have l := (abs_add_le _ _).trans (add_le_add (a hx (a hy j)) (a hx (a hw i)))
  linarith [a hv (a hw h)]

abbrev Row := Tap → ℝ
def unitRow (f : Row) := ∀ t, |f t| ≤ 1
def close (e : ℝ) (f g : Row) := ∀ t, |f t - g t| ≤ e
def Alphabet (a : ℝ) (f : Row) := ∀ t, f t = 0 ∨ |f t| = a
def Silent (f g : Row) := ∀ t, f t = 0 → g t = 0

lemma term_diff {e : ℝ} {f g : Row} (hf : unitRow f) (hg : unitRow g)
    (h : close e f g) (q : Cubic) : |contrib f q - contrib g q| ≤ 3*e := by
  have p := cubic (hf q.a) (hf q.b) (hg q.b) (hg q.c) (h q.a) (h q.b) (h q.c)
  unfold contrib
  split
  · exact p
  · rw [neg_sub_neg,abs_sub_comm]; exact p

lemma term_fixed {f g : Row} {a : ℝ} (hf : Alphabet a f) (h : Silent f g) (q : Cubic) :
    (contrib f q = 0 ∧ contrib g q = 0) ∨ |contrib f q| = a^3 := by
  rcases hf q.a with u|u
  · left; simp [contrib,u,h _ u]
  rcases hf q.b with v|v
  · left; simp [contrib,v,h _ v]
  rcases hf q.c with w|w
  · left; simp [contrib,w,h _ w]
  right
  unfold contrib
  split <;> simp [abs_mul,u,v,w,pow_succ]

lemma mass_bound (f : Row) (es : List Cubic) :
    |(totals f es).1| ≤ (totals f es).2 := by
  induction es with
  | nil => simp [totals]
  | cons q es ih =>
    simp only [totals]
    exact (abs_add_le _ _).trans (add_le_add le_rfl ih)

lemma row_diff {f g : Row} {e : ℝ} (hf : unitRow f) (hg : unitRow g)
    (h : close e f g) (es : List Cubic) :
    |(totals f es).1 - (totals g es).1| ≤ es.length*(3*e) ∧
    |(totals f es).2 - (totals g es).2| ≤ es.length*(3*e) := by
  induction es with
  | nil => simp [totals]
  | cons q es ih =>
    have a := term_diff hf hg h q
    simp only [totals,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    constructor
    · rw [add_sub_add_comm,add_comm _ (3*e)]
      exact (abs_add_le _ _).trans (add_le_add a ih.1)
    · rw [add_sub_add_comm,add_comm _ (3*e)]
      exact (abs_add_le _ _).trans (add_le_add ((abs_abs_sub_abs_le _ _).trans a) ih.2)

lemma aligned {f g : Row} {e a : ℝ} (hf : unitRow f) (hg : unitRow g)
    (h : close e f g) (al : Alphabet a f) (hz : Silent f g) (small : 3*e < a^3)
    (es : List Cubic) (he : (totals f es).1 = (totals f es).2) :
    (totals g es).1 = (totals g es).2 ∧
    |(totals f es).2-(totals g es).2| * a^3 ≤ (totals f es).2*(3*e) := by
  induction es with
  | nil => simp [totals]
  | cons q es ih =>
    simp only [totals] at he ⊢
    have u := (le_abs_self _).trans (mass_bound f es)
    have v := le_abs_self (contrib f q)
    have pos : contrib f q = |contrib f q| := by linarith
    obtain ⟨eq,le⟩ := ih (by linarith)
    have a0 : 0 ≤ a^3 := by linarith [abs_nonneg (f q.a-g q.a),h q.a]
    have d := term_diff hf hg h q
    have aux : contrib g q = |contrib g q| ∧
        |(|contrib f q| - |contrib g q|)| * a^3 ≤ |contrib f q| *(3*e) := by
      rcases term_fixed al hz q with ⟨p,r⟩|p
      · simp [p,r]
      · have good : 0 ≤ contrib g q := by linarith [(abs_le.mp d).2]
        refine ⟨(abs_of_nonneg good).symm,?_⟩
        have l := mul_le_mul_of_nonneg_right ((abs_abs_sub_abs_le _ _).trans d) a0
        exact l.trans_eq (by rw [p,mul_comm])
    constructor
    · rw [eq,← aux.1]
    · rw [add_sub_add_comm]
      apply (mul_le_mul_of_nonneg_right (abs_add_le _ _) a0).trans
      rw [add_mul,add_mul]
      exact add_le_add aux.2 le

lemma nonexpansive (x y : ℝ) : |clip x-clip y| ≤ |x-y| := by
  unfold clip shrinkTau
  rw [abs_le]
  have u := le_abs_self (x-y)
  have v := neg_le_abs (x-y)
  split_ifs <;> constructor <;> linarith

lemma live_slope {u v e : ℝ} (he : 0 ≤ e)
    (hu : lower ≤ 16/11+8*u) (hv : lower ≤ 16/11+8*v)
    (d : |u-v| ≤ 6*e) : |readout (u,u)-readout (v,v)| ≤ rate*e := by
  have hl : 0 < lower := by norm_num [lower]
  have a := hl.trans_le hu
  have b := hl.trans_le hv
  apply (nonexpansive (8*u/(16/11+8*u)) (8*v/(16/11+8*v))).trans
  rw [show 8*u/(16/11+8*u)-8*v/(16/11+8*v) =
    (8*(16/11)*(u-v))/((16/11+8*u)*(16/11+8*v)) by
      rw [div_sub_div _ _ a.ne' b.ne']; ring,abs_div,abs_mul,abs_of_pos (mul_pos a b),
      abs_of_pos (show (0:ℝ)<8*(16/11) by norm_num),div_le_iff₀ (mul_pos a b)]
  have c : 48*(16/11) ≤ rate*((16/11+8*u)*(16/11+8*v)) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (mul_le_mul hu hv hl.le a.le) (by norm_num [rate] : 0 ≤ rate))
    norm_num [rate,lower]
  linarith [mul_le_mul_of_nonneg_right c he]

lemma kick_slope {u s v δ : ℝ} (hδ : 0 ≤ δ)
    (hu : 0 ≤ u) (hv : lower ≤ 16/11+8*v)
    (d : |u-v| ≤ 156*δ) (p : |u-s| ≤ 156*δ) :
    |readout (u,u)-readout (s,v)| ≤ 209*δ := by
  have a : 0 < 16/11+8*u := by positivity
  have b := (show 0 < lower by norm_num [lower]).trans_le hv
  let r := 8*u/(16/11+8*u)
  have hr : |r| ≤ 1 := by
    rw [abs_of_nonneg (show 0 ≤ r by unfold r; positivity)]
    exact (div_le_iff₀ a).mpr (by linarith)
  apply (nonexpansive r (8*s/(16/11+8*v))).trans
  have diff : r-8*s/(16/11+8*v) = 8*((u-s)+r*(v-u))/(16/11+8*v) := by
    have eq : r*(16/11+8*u) = 8*u := div_mul_cancel₀ _ a.ne'
    apply (eq_div_iff b.ne').2
    rw [sub_mul,div_mul_cancel₀ _ b.ne']
    linarith
  rw [diff,abs_div,abs_of_pos b,div_le_iff₀ b,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 8)]
  have k : |r*(v-u)| ≤ 156*δ := by
    rw [abs_mul,abs_sub_comm v u]
    exact (mul_le_of_le_one_left (abs_nonneg _) hr).trans d
  have c : (2496:ℝ) ≤ 209*(16/11+8*v) := by unfold lower at hv; linarith
  linarith [mul_le_mul_of_nonneg_right c hδ,abs_add_le (u-s) (r*(v-u))]

lemma kill {s v : ℝ} (hv : 0 ≤ v) (hs : |s| ≤ 156*(radius+4*noise)) :
    readout (s,v) = 0 := by
  have a : 0 < 16/11+8*v := by positivity
  have h : |8*s/(16/11+8*v)| ≤ 1/2^20 := by
    rw [abs_div,abs_of_pos a,div_le_iff₀ a,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<8)]
    unfold radius noise at hs
    linarith
  unfold readout clip shrinkTau
  dsimp
  rw [if_neg (not_lt.mpr (abs_le.mp h).2),if_neg (not_lt.mpr (abs_le.mp h).1)]

structure Tube (a e δ : ℝ) (f g h : Row) : Prop where
  range : a ∈ Set.Icc (88/100 : ℝ) (89/100)
  err : e ∈ Set.Icc 0 radius
  kick : δ ∈ Set.Icc 0 (4*noise)
  alpha : Alphabet a f
  fixed : Silent f g
  cg : close e f g
  ch : close δ g h

lemma units {a e δ : ℝ} {f g h : Row} (r : Tube a e δ f g h) :
    unitRow f ∧ unitRow g ∧ unitRow h := by
  have err := r.err.2
  have k := r.kick.2
  unfold radius at err
  unfold noise at k
  have u (t : Tap) : |f t| ≤ 89/100 := by
    rcases r.alpha t with z|z
    · rw [z,abs_zero]; norm_num
    · exact z.le.trans r.range.2
  have v (t : Tap) : |g t| ≤ 9/10 := by
    have b := abs_le.mp (r.cg t)
    have c := abs_le.mp (u t)
    rw [abs_le]; constructor <;> linarith
  refine ⟨fun t => (u t).trans (by norm_num),fun t => (v t).trans (by norm_num),?_⟩
  intro t
  have b := abs_le.mp (r.ch t)
  have c := abs_le.mp (v t)
  rw [abs_le]; constructor <;> linarith

def Live (a : ℝ) (f : Row) :=
  (totals f wiring).1 = (totals f wiring).2 ∧ (totals f wiring).2 = 2*a^3
def Pattern (a : ℝ) (f : Row) :=
  (totals f wiring).1 = 0 ∨ Live a f ∨ Live a (-f)

lemma live_step {f g h : Row} {a e δ : ℝ} (r : Tube a e δ f g h) (p : Live a f) :
    |row f - row h| ≤ next e δ ∧ row f ≠ 0 := by
  obtain ⟨u,v,w⟩ := units r
  have hi := r.err.2
  have hk := r.kick.2
  unfold radius at hi
  unfold noise at hk
  have a3 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 88/100) r.range.1 3
  obtain ⟨eq,bound⟩ := aligned u v r.cg r.alpha r.fixed (by linarith) wiring p.1
  have d : |(totals f wiring).2-(totals g wiring).2| ≤ 6*e := by
    apply le_of_mul_le_mul_right _ (show 0 < a^3 by linarith)
    exact bound.trans_eq (by rw [p.2];ring)
  have k := row_diff v w r.ch wiring
  rw [show wiring.length = 52 by rfl] at k
  push_cast at k
  have base : lower ≤ 16/11+8*(totals f wiring).2 := by unfold lower; rw [p.2]; linarith
  have mid : lower ≤ 16/11+8*(totals g wiring).2 := by
    unfold lower; linarith [p.2,(abs_le.mp d).2]
  have fin : lower ≤ 16/11+8*(totals h wiring).2 := by
    unfold lower; linarith [p.2,(abs_le.mp d).2,(abs_le.mp k.2).2]
  have A := live_slope r.err.1 base mid d
  have B := kick_slope r.kick.1 ((abs_nonneg _).trans (mass_bound g wiring)) fin
    (by linarith [k.2]) (by rw [← eq]; linarith [k.1] :
      |(totals g wiring).2-(totals h wiring).1| ≤ 156*δ)
  have ef : totals f wiring = ((totals f wiring).2,(totals f wiring).2) :=
    Prod.ext p.1 rfl
  constructor
  · unfold row
    conv_lhs => arg 1; lhs; rw [ef]
    exact (abs_sub_le _ _ _).trans (add_le_add A B)
  · unfold row
    rw [ef,p.2]
    have z : 1/2^20 < 8*(2*a^3)/(16/11+8*(2*a^3)) :=
      (lt_div_iff₀ (by linarith)).mpr (by linarith)
    unfold readout clip shrinkTau
    dsimp only
    rw [if_pos z]
    exact (sub_pos.mpr z).ne'

lemma negative {f g h : Row} {a e δ : ℝ} (r : Tube a e δ f g h) :
    Tube a e δ (-f) (-g) (-h) := by
  refine ⟨r.range,r.err,r.kick,?_,?_,?_,?_⟩
  · intro t; simpa using r.alpha t
  · intro t; simpa using r.fixed t
  · intro t; rw [Pi.neg_apply,Pi.neg_apply,neg_sub_neg,abs_sub_comm]; exact r.cg t
  · intro t; rw [Pi.neg_apply,Pi.neg_apply,neg_sub_neg,abs_sub_comm]; exact r.ch t

theorem row_step {f g h : Row} {a e δ : ℝ} (r : Tube a e δ f g h) (p : Pattern a f) :
    |row f-row h| ≤ next e δ ∧ (row f = 0 → row h = 0) := by
  rcases p with p|p|p
  · obtain ⟨u,v,w⟩ := units r
    have hfh : close (e+δ) f h := fun t =>
      (abs_sub_le _ (g t) _).trans (add_le_add (r.cg t) (r.ch t))
    have b := (row_diff u w hfh wiring).1
    rw [p,zero_sub,abs_neg,show wiring.length = 52 by rfl] at b
    push_cast at b
    have l : row h = 0 := kill (s:=(totals h wiring).1) ((abs_nonneg _).trans (mass_bound h wiring))
      (by linarith [r.err.2,r.kick.2])
    have k : row f = 0 := by simp [row,readout,p]
    rw [k,l,sub_zero,abs_zero]
    exact ⟨add_nonneg (mul_nonneg (by norm_num [rate]) r.err.1)
      (mul_nonneg (by norm_num) r.kick.1),fun _ => rfl⟩
  · have b := live_step r p
    exact ⟨b.1,fun h => (b.2 h).elim⟩
  · have b := live_step (negative r) p
    rw [row_neg,row_neg,neg_sub_neg,abs_sub_comm,neg_ne_zero] at b
    exact ⟨b.1,fun h => (b.2 h).elim⟩

variable {n : ℕ}

def Ready (a : ℝ) (z : Board n) :=
  ∀ y x ch, Alphabet a (inputs z y x ch) ∧ Pattern a (inputs z y x ch)

lemma seed_ready (hn : 7 ≤ n) (m : Bool) {a : ℝ} (ha : 0 < a) :
    Ready a (init n m a) := by
  intro y x ch
  constructor
  · intro t
    cases m <;> cases ch <;> cases h : t.yChannel <;>
      simp [inputs,init,glyph,pixel,channel,h] <;> split_ifs <;> simp [abs_of_pos ha]
  obtain ⟨i,hi,hy⟩ := shadow_exists hn y
  obtain ⟨j,hj,hx⟩ := shadow_exists hn x
  let f := fun t : Tap => sample (glyph m (i+t.dy) (j+t.dx)) ch t.yChannel
  have hcast (t : Tap) (h : Near t) :
      inputs (init n m a) y x ch t = (f t : ℝ)*a := by
    unfold inputs init f
    simp only [glyph_shadow m hy hx _ _ h.1 h.2.1 h.2.2.1 h.2.2.2]
    cases ch <;> cases t.yChannel <;> simp [sample,channel]
  have test := certified
  simp only [List.all_eq_true] at test
  have ok := test m (by cases m <;> simp) ch (by cases ch <;> simp) i hi j hj
  let p := glyph m i (j-shift m)
  let v := if ch then p.1 else -p.2
  change validCount v (counts f wiring) = true at ok
  simp only [validCount,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at ok
  unfold Pattern Live
  rw [totals_neg, lift_counts _ f _ ha.le hcast _ bounds]
  rcases ok with ⟨_,h⟩|⟨⟨h|h,hs⟩,hd⟩
  · simp [h]
  · right; left; rw [h] at hs; norm_num [hs,hd]
  · right; right; rw [h] at hs; norm_num [hs,hd]

lemma ready_transport (m : Bool) {a : ℝ} {z : Board n} (r : Ready a z) :
    Ready a (transport m z) := by
  intro y x ch
  cases ch
  · have h0 : inputs (transport m z) y x false = -inputs z y (x-shift m) true := by
      funext t
      have e : x+t.dx-shift m = x-shift m+t.dx := by abel
      cases h : t.yChannel <;> simp [inputs,transport,J,channel,h,e]
    rw [h0]
    obtain ⟨al,p⟩ := r y (x-shift m) true
    refine ⟨fun t => by simpa using al t,?_⟩
    unfold Pattern
    rw [totals_neg,neg_neg,neg_eq_zero]
    exact p.imp_right Or.symm
  · have h1 : inputs (transport m z) y x true = inputs z y (x-shift m) false := by
      funext t
      have e : x+t.dx-shift m = x-shift m+t.dx := by abel
      cases h : t.yChannel <;> simp [inputs,transport,J,channel,h,e]
    rw [h1]
    exact r _ _ _

theorem orbit_ready (hn : 7 ≤ n) (m : Bool) {a : ℝ} (ha : Fixed a) (t : ℕ) :
    Ready a (evolve^[t] (init n m a)) := by
  rw [solution hn m ha]
  induction t with
  | zero => exact seed_ready hn m ha.1
  | succ t ih => rw [Function.iterate_succ_apply']; exact ready_transport m ih


def Covers (P : ℝ → ℝ → Prop) (z w : Board n) : Prop :=
  ∀ y x, P (z y x).1 (w y x).1 ∧ P (z y x).2 (w y x).2
def Tracks (e : ℝ) (z w : Board n) :=
  Covers (fun u v => |u-v| ≤ e ∧ (u = 0 → v = 0)) z w
def Disturb (δ : ℝ) (w h : Board n) :=
  Covers (fun u v => |u-v| ≤ δ) w h

theorem exact_support {a e : ℝ} {z w : Board n} (az : Ready a z) (ha : 88/100 ≤ a)
    (he : e ≤ radius) (b : Tracks e z w) :
    Covers (fun u v => u = 0 ↔ v = 0) z w := by
  intro y x
  have one (u v : ℝ) (h : u = 0 ∨ |u| = a) (k : |u-v| ≤ e ∧ (u = 0 → v = 0)) :
      u = 0 ↔ v = 0 := by
    refine ⟨k.2,?_⟩
    intro hv
    rcases h with rfl|h
    · rfl
    have := k.1
    rw [hv,sub_zero,h] at this
    unfold radius at he
    linarith
  obtain ⟨l,r⟩ := b y x
  exact ⟨one _ _ (by simpa [inputs,channel] using (az y x false).1 ⟨0,0,false⟩) l,
         one _ _ (by simpa [inputs,channel] using (az y x false).1 ⟨0,0,true⟩) r⟩

lemma fetch {P : ℝ → ℝ → Prop} {z w : Board n} (h : Covers P z w)
    (neg : ∀ u v, P u v → P (-u) (-v)) (y x : ZMod n) (ch : Bool) (t : Tap) :
    P (inputs z y x ch t) (inputs w y x ch t) := by
  obtain ⟨l,r⟩ := h (y+t.dy) (x+t.dx)
  cases ch <;> cases eq : t.yChannel <;> simp only [inputs,channel,eq,↓reduceIte,Bool.false_eq_true]
  · exact l
  · exact r
  · exact r
  · exact neg _ _ l

theorem tube_step {a e δ : ℝ} {z w h : Board n}
    (ha : a ∈ Set.Icc (88/100 : ℝ) (89/100)) (r : Ready a z)
    (he : e ∈ Set.Icc 0 radius) (hk : δ ∈ Set.Icc 0 (4*noise))
    (b : Tracks e z w) (k : Disturb δ w h) :
    Tracks (next e δ) (evolve z) (evolve h) := by
  intro y x
  have out (ch : Bool) := row_step
    (show Tube a e δ (inputs z y x ch) (inputs w y x ch) (inputs h y x ch) from by
      have c := fetch b (by
        intro u v p
        rw [neg_sub_neg,abs_sub_comm,neg_eq_zero,neg_eq_zero]
        exact p) y x ch
      exact ⟨ha,he,hk,(r y x ch).1,fun t => (c t).2,fun t => (c t).1,
        fetch k (by intro u v p; rw [neg_sub_neg,abs_sub_comm]; exact p) y x ch⟩)
    (r y x ch).2
  exact ⟨out false,out true⟩

def budget (e : ℝ) (δ : ℕ → ℝ) : ℕ → ℝ
  | 0 => e
  | t+1 => next (budget e δ t) (δ t)

/-- Four times the ordinary bound is also allowed on the first tick
if the initial state is exact. -/
def Allowed (e : ℝ) (δ : ℕ → ℝ) :=
  ∀ t, δ t ∈ Set.Icc 0 noise ∨ (t = 0 ∧ e = 0 ∧ δ t ∈ Set.Icc 0 (4*noise))

theorem budget_safe {e : ℝ} {δ : ℕ → ℝ} (he : e ∈ Set.Icc 0 radius)
    (h : Allowed e δ) (t : ℕ) : budget e δ t ∈ Set.Icc 0 radius := by
  induction t with
  | zero => exact he
  | succ t ih =>
    obtain ⟨a,b⟩ := ih
    rw [budget]
    rcases h t with ⟨c,d⟩ | ⟨rfl,rfl,c,d⟩
    · constructor <;> unfold next rate <;> unfold radius noise at * <;> linarith
    · rw [budget]
      constructor <;> unfold next rate <;> unfold radius noise at * <;> linarith

theorem first_pulse {δ : ℝ} (h : δ ∈ Set.Icc 0 (4*noise)) :
    next 0 δ ∈ Set.Icc 0 radius := by
  obtain ⟨a,b⟩ := h
  unfold noise at b
  unfold next rate
  constructor <;> norm_num [radius] <;> linarith

theorem recovery {δ : ℕ → ℝ} (e : ℝ) (T : ℕ) (off : ∀ t ≥ T, δ t = 0) (k : ℕ) :
    budget e δ (T+k) = rate^k * budget e δ T := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc,budget,ih,off _ (by omega),pow_succ]
    unfold next
    ring

/-- Arbitrary pre-update input states within the per-tick bound. The
support comparison is made after each autonomous update, before the next kick. -/
theorem direct_tracking (hn : 7 ≤ n) (m : Bool) {a e : ℝ}
    (ha : a ∈ Set.Icc (88/100 : ℝ) (89/100)) (fix : Fixed a)
    (he : e ∈ Set.Icc 0 radius) (δ : ℕ → ℝ) (hδ : Allowed e δ)
    (w h : ℕ → Board n) (init_ok : Tracks e (init n m a) (w 0))
    (pre : ∀ t, Disturb (δ t) (w t) (h t)) (update : ∀ t, w (t+1) = evolve (h t))
    (t : ℕ) :
    Tracks (budget e δ t) (evolve^[t] (init n m a)) (w t) ∧
    Covers (fun u v => u = 0 ↔ v = 0) (evolve^[t] (init n m a)) (w t) := by
  have tr (k : ℕ) : Tracks (budget e δ k) (evolve^[k] (init n m a)) (w k) := by
    induction k with
    | zero => exact init_ok
    | succ k ih =>
      rw [budget,Function.iterate_succ_apply',update]
      exact tube_step ha (orbit_ready hn m fix k) (budget_safe he hδ k)
        (by
          rcases hδ k with ⟨l,r⟩ | ⟨_,_,u⟩
          · exact ⟨l,by linarith⟩
          · exact u) ih (pre k)
  exact ⟨tr t,exact_support (orbit_ready hn m fix t) ha.1 (budget_safe he hδ t).2 (tr t)⟩

end
end Genesis.RecoveryLaws
