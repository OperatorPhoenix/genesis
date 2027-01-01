import Genesis.SquareLaws

-- Released under MIT + No Capture License (MITNC-1.1) as described in the file LICENSE.

/-!
# GENESIS • a single cubic wiring with a standing and a traveling clock

Coordinates are (row,column). All offsets are relative to the receiver.
The X list is the expansion of signed one-based orbits (2,19,-23,24,-33)
and (-2,-8,18,46) in the GENESIS search. Y reads the same list on (y,-x).
The integer certificate below checks the complete radius-two stencil, including
silent output and denominator counts. Both exact orbits use the same amplitude.
-/
namespace Genesis.MovingSquareLaws
open Genesis.SquareLaws
open Genesis.Core.Substrate

structure Tap where
  dy : ℤ
  dx : ℤ
  yChannel : Bool
  deriving DecidableEq

structure Cubic where
  positive : Bool
  a : Tap
  b : Tap
  c : Tap
  deriving DecidableEq

def wiring : List Cubic := [
  ⟨true, ⟨-1, -1, true⟩, ⟨0, 0, false⟩, ⟨0, 0, false⟩⟩,
  ⟨true, ⟨-1, 1, true⟩, ⟨0, 0, false⟩, ⟨0, 0, false⟩⟩,
  ⟨true, ⟨0, 0, false⟩, ⟨0, 0, false⟩, ⟨1, -1, true⟩⟩,
  ⟨true, ⟨0, 0, false⟩, ⟨0, 0, false⟩, ⟨1, 1, true⟩⟩,
  ⟨true, ⟨-1, 0, false⟩, ⟨0, -1, false⟩, ⟨0, 0, true⟩⟩,
  ⟨true, ⟨-1, 0, false⟩, ⟨0, 0, true⟩, ⟨0, 1, false⟩⟩,
  ⟨true, ⟨0, -1, false⟩, ⟨0, 0, true⟩, ⟨1, 0, false⟩⟩,
  ⟨true, ⟨0, 0, true⟩, ⟨0, 1, false⟩, ⟨1, 0, false⟩⟩,
  ⟨false, ⟨-1, 0, true⟩, ⟨0, -1, true⟩, ⟨0, 0, true⟩⟩,
  ⟨false, ⟨-1, 0, true⟩, ⟨0, 0, true⟩, ⟨0, 1, true⟩⟩,
  ⟨false, ⟨0, -1, true⟩, ⟨0, 0, true⟩, ⟨1, 0, true⟩⟩,
  ⟨false, ⟨0, 0, true⟩, ⟨0, 1, true⟩, ⟨1, 0, true⟩⟩,
  ⟨true, ⟨-1, -1, false⟩, ⟨-1, -1, false⟩, ⟨0, 0, true⟩⟩,
  ⟨true, ⟨-1, 1, false⟩, ⟨-1, 1, false⟩, ⟨0, 0, true⟩⟩,
  ⟨true, ⟨0, 0, true⟩, ⟨1, -1, false⟩, ⟨1, -1, false⟩⟩,
  ⟨true, ⟨0, 0, true⟩, ⟨1, 1, false⟩, ⟨1, 1, false⟩⟩,
  ⟨false, ⟨-1, -1, true⟩, ⟨-1, 0, false⟩, ⟨0, -1, false⟩⟩,
  ⟨false, ⟨-1, 0, false⟩, ⟨-1, 1, true⟩, ⟨0, 1, false⟩⟩,
  ⟨false, ⟨0, -1, false⟩, ⟨1, -1, true⟩, ⟨1, 0, false⟩⟩,
  ⟨false, ⟨0, 1, false⟩, ⟨1, 0, false⟩, ⟨1, 1, true⟩⟩,
  ⟨false, ⟨-2, 0, false⟩, ⟨-2, 0, false⟩, ⟨-1, -1, true⟩⟩,
  ⟨false, ⟨-2, 0, false⟩, ⟨-2, 0, false⟩, ⟨-1, 1, true⟩⟩,
  ⟨false, ⟨-1, -1, true⟩, ⟨0, -2, false⟩, ⟨0, -2, false⟩⟩,
  ⟨false, ⟨-1, 1, true⟩, ⟨0, 2, false⟩, ⟨0, 2, false⟩⟩,
  ⟨false, ⟨0, -2, false⟩, ⟨0, -2, false⟩, ⟨1, -1, true⟩⟩,
  ⟨false, ⟨0, 2, false⟩, ⟨0, 2, false⟩, ⟨1, 1, true⟩⟩,
  ⟨false, ⟨1, -1, true⟩, ⟨2, 0, false⟩, ⟨2, 0, false⟩⟩,
  ⟨false, ⟨1, 1, true⟩, ⟨2, 0, false⟩, ⟨2, 0, false⟩⟩,
  ⟨false, ⟨-2, -1, true⟩, ⟨-2, 0, false⟩, ⟨-1, 0, false⟩⟩,
  ⟨false, ⟨-2, 0, false⟩, ⟨-2, 1, true⟩, ⟨-1, 0, false⟩⟩,
  ⟨false, ⟨-1, -2, true⟩, ⟨0, -2, false⟩, ⟨0, -1, false⟩⟩,
  ⟨false, ⟨-1, 2, true⟩, ⟨0, 1, false⟩, ⟨0, 2, false⟩⟩,
  ⟨false, ⟨0, -2, false⟩, ⟨0, -1, false⟩, ⟨1, -2, true⟩⟩,
  ⟨false, ⟨0, 1, false⟩, ⟨0, 2, false⟩, ⟨1, 2, true⟩⟩,
  ⟨false, ⟨1, 0, false⟩, ⟨2, -1, true⟩, ⟨2, 0, false⟩⟩,
  ⟨false, ⟨1, 0, false⟩, ⟨2, 0, false⟩, ⟨2, 1, true⟩⟩,
  ⟨true, ⟨-2, -1, false⟩, ⟨-2, 0, false⟩, ⟨-1, -1, true⟩⟩,
  ⟨true, ⟨-2, 0, false⟩, ⟨-2, 1, false⟩, ⟨-1, 1, true⟩⟩,
  ⟨true, ⟨-1, -2, false⟩, ⟨-1, -1, true⟩, ⟨0, -2, false⟩⟩,
  ⟨true, ⟨-1, 1, true⟩, ⟨-1, 2, false⟩, ⟨0, 2, false⟩⟩,
  ⟨true, ⟨0, -2, false⟩, ⟨1, -2, false⟩, ⟨1, -1, true⟩⟩,
  ⟨true, ⟨0, 2, false⟩, ⟨1, 1, true⟩, ⟨1, 2, false⟩⟩,
  ⟨true, ⟨1, -1, true⟩, ⟨2, -1, false⟩, ⟨2, 0, false⟩⟩,
  ⟨true, ⟨1, 1, true⟩, ⟨2, 0, false⟩, ⟨2, 1, false⟩⟩,
  ⟨true, ⟨-2, -1, false⟩, ⟨-2, -1, true⟩, ⟨-1, 0, false⟩⟩,
  ⟨true, ⟨-2, 1, false⟩, ⟨-2, 1, true⟩, ⟨-1, 0, false⟩⟩,
  ⟨true, ⟨-1, -2, false⟩, ⟨-1, -2, true⟩, ⟨0, -1, false⟩⟩,
  ⟨true, ⟨-1, 2, false⟩, ⟨-1, 2, true⟩, ⟨0, 1, false⟩⟩,
  ⟨true, ⟨0, -1, false⟩, ⟨1, -2, false⟩, ⟨1, -2, true⟩⟩,
  ⟨true, ⟨0, 1, false⟩, ⟨1, 2, false⟩, ⟨1, 2, true⟩⟩,
  ⟨true, ⟨1, 0, false⟩, ⟨2, -1, false⟩, ⟨2, -1, true⟩⟩,
  ⟨true, ⟨1, 0, false⟩, ⟨2, 1, false⟩, ⟨2, 1, true⟩⟩]

def Near (p : Tap) : Prop := -2 ≤ p.dy ∧ p.dy ≤ 2 ∧ -2 ≤ p.dx ∧ p.dx ≤ 2
instance (p : Tap) : Decidable (Near p) := by unfold Near; infer_instance
def Admissible (e : Cubic) := Near e.a ∧ Near e.b ∧ Near e.c
instance (e : Cubic) : Decidable (Admissible e) := by unfold Admissible; infer_instance

theorem bounds : ∀ e ∈ wiring, Admissible e := by decide +kernel

abbrev Pixel := ℤ × ℤ

/-- The compass seeds, read clockwise TL, TR, BR, BL. -/
def pixel (move : Bool) (y x : Bool) : Pixel :=
  if move then
    if x then (-1,0) else if y then (1,-1) else (1,1)
  else if y then (if x then (-1,0) else (0,-1))
  else if x then (0,1) else (1,0)

def glyph {R : Type} [Zero R] [One R] [DecidableEq R] (move : Bool) (y x : R) : Pixel :=
  if (y = 0 ∨ y = 1) ∧ (x = 0 ∨ x = 1) then pixel move (decide (y=1)) (decide (x=1))
  else (0,0)

def sample (v : Pixel) (outY chan : Bool) : ℤ :=
  if outY then (if chan then -v.1 else v.2)
  else (if chan then v.2 else v.1)

def contrib {R : Type} [Mul R] [Neg R] (f : Tap → R) (e : Cubic) : R :=
  let p := f e.a * f e.b * f e.c
  if e.positive then p else -p

def counts (f : Tap → ℤ) : List Cubic → Pixel
  | [] => (0,0)
  | e::es =>
    let p := contrib f e
    let r := counts f es
    (p+r.1, |p| + r.2)

def validCount (v : ℤ) (r : Pixel) : Bool :=
  (v == 0 && r.1 == 0) ||
    ((v == 1 || v == -1) && r.1 == 2*v && r.2 == 2)

def shift (move : Bool) : ℤ := if move then 1 else 0

def testSite (move outY : Bool) (i j : ℤ) : Bool :=
  let p := glyph move i (j - shift move)
  validCount (if outY then p.1 else -p.2) (counts
    (fun t => sample (glyph move (i+t.dy) (j+t.dx)) outY t.yChannel) wiring)

def window : List ℤ := [-2,-1,0,1,2,3,4]

set_option maxHeartbeats 6000000 in
theorem certified :
    [false,true].all (fun m => [false,true].all (fun ch =>
      window.all (fun i => window.all (fun j => testSite m ch i j)))) = true := by
  decide +kernel

variable {n : ℕ}

/-- One representative in the finite window reproduces all tests for either
occupied coordinate (0 or 1). The value 4 represents all exterior residues. -/
def Shadow (x : ZMod n) (i : ℤ) : Prop :=
  ∀ d : ℤ, -2 ≤ d → d ≤ 2 → ∀ k : ℤ, 0 ≤ k → k ≤ 1 →
    (x + (d : ZMod n) = k ↔ i+d = k)

theorem shadow_exists (hn : 7 ≤ n) (x : ZMod n) :
    ∃ i ∈ window, Shadow x i := by
  by_cases h : ∃ i : ℤ, -2 ≤ i ∧ i ≤ 3 ∧ x = i
  · obtain ⟨i,l,u,rfl⟩ := h
    refine ⟨i, by simp [window]; omega, ?_⟩
    intro d dl du k kl ku
    rw [← Int.cast_add, ← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · intro hd
      have : i + d - k = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega)
      omega
    · intro he
      rw [he, sub_self]
      exact dvd_zero _
  · refine ⟨4,by decide,?_⟩
    intro d dl du k kl ku
    constructor
    · intro he
      exact (h ⟨k-d,by omega,by omega,by rw [Int.cast_sub]; exact eq_sub_of_add_eq he⟩).elim
    · omega

lemma glyph_shadow (m : Bool) {x y : ZMod n} {i j : ℤ} (hy : Shadow y i) (hx : Shadow x j)
    (a b : ℤ) (al : -2 ≤ a) (au : a ≤ 2) (bl : -2 ≤ b) (bu : b ≤ 2) :
    glyph m (y+a) (x+b) = glyph m (i+a) (j+b) := by
  have y0 := hy a al au 0 le_rfl (by decide)
  have y1 := hy a al au 1 (by decide) le_rfl
  have x0 := hx b bl bu 0 le_rfl (by decide)
  have x1 := hx b bl bu 1 (by decide) le_rfl
  simp only [Int.cast_zero, Int.cast_one] at y0 y1 x0 x1
  simp only [glyph,y0,y1,x0,x1]

noncomputable section

def totals (f : Tap → ℝ) : List Cubic → Cell
  | [] => (0,0)
  | e::es =>
    let p := contrib f e
    let r := totals f es
    (p+r.1, |p| + r.2)

/-- A real input with a single positive scale has exactly the counted
signed and absolute polynomial sums. No assumption that cancellations
remove the corresponding loads. -/
theorem lift_counts (f : Tap → ℝ) (v : Tap → ℤ) (a : ℝ) (ha : 0 ≤ a)
    (hv : ∀ t, Near t → f t = (v t : ℝ)*a) (es : List Cubic) (he : ∀ e ∈ es, Admissible e) :
    totals f es = (((counts v es).1 : ℝ)*a^3, ((counts v es).2 : ℝ)*a^3) := by
  induction es with
  | nil => simp [totals,counts]
  | cons e es ih =>
    obtain ⟨h1,h2,h3⟩ := he e (by simp)
    have ht : contrib f e = ((contrib v e : ℤ) : ℝ) * a^3 := by
      unfold contrib
      rw [hv _ h1,hv _ h2,hv _ h3]
      split <;> push_cast <;> ring
    have hi := ih (fun z hz => he z (List.mem_cons_of_mem _ hz))
    have hp : 0 ≤ a^3 := by positivity
    simp only [totals,counts,ht,hi,abs_mul,abs_of_nonneg hp,Int.cast_add,Int.cast_abs,add_mul]

def readout (p : Cell) := clip (8*p.1 / (16/11 + 8*p.2))

def Fixed (a : ℝ) : Prop := 0 < a ∧ gain (16*a^3) = a

theorem fixed_exists : ∃ a ∈ Set.Icc (88/100 : ℝ) (89/100), Fixed a := by
  let f (x : ℝ) := 16*x^3 - (x+1/2^20)*(16/11+16*x^3)
  have cont : Continuous f := by unfold f; fun_prop
  obtain ⟨a,ha,h⟩ := intermediate_value_Icc' (show (88:ℝ)/100 ≤ 89/100 by norm_num)
    cont.continuousOn (show 0 ∈ Set.Icc (f (89/100)) (f (88/100)) by
      constructor <;> norm_num [f])
  have pos : 0 < a := lt_of_lt_of_le (by norm_num) ha.1
  have eq : 16*a^3/(16/11+16*a^3) = a+1/2^20 := by
    apply (div_eq_iff (by positivity : (16/11+16*a^3 : ℝ) ≠ 0)).mpr
    exact sub_eq_zero.mp h
  refine ⟨a,ha,pos,?_⟩
  unfold gain clip shrinkTau
  rw [eq,if_pos (by linarith)]
  ring

lemma valid_readout {a b : ℝ} (ha : 0 < a ∧ gain (16*a^3) = b) {v : ℤ} {r : Pixel} (hv : validCount v r = true) :
    readout ((r.1 : ℝ)*a^3, (r.2 : ℝ)*a^3) = (v : ℝ)*b := by
  simp only [validCount,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at hv
  rcases hv with ⟨rfl,h⟩|⟨⟨hg,hs⟩,hd⟩
  · simp [readout,h]
  · rcases hg with rfl|rfl
    · norm_num [readout,hs,hd,← mul_assoc]
      exact ha.2
    · norm_num [readout,hs,hd,← mul_assoc,neg_div]
      exact ha.2

abbrev Board (n : ℕ) := ZMod n → ZMod n → Cell

def init (n : ℕ) (m : Bool) (a : ℝ) : Board n :=
  fun y x => let p := glyph m y x; (p.1*a, p.2*a)

def channel (z : Cell) (ch s : Bool) : ℝ :=
  if ch then (if s then -z.1 else z.2)
  else (if s then z.2 else z.1)

def inputs (z : Board n) (y x : ZMod n) (ch : Bool) (t : Tap) :=
  channel (z (y+t.dy) (x+t.dx)) ch t.yChannel

def row (f : Tap → ℝ) := readout (totals f wiring)

def evolve (z : Board n) : Board n := fun y x =>
  (row (inputs z y x false), row (inputs z y x true))

def J (z : Cell) : Cell := (-z.2,z.1)
def transport (m : Bool) (z : Board n) : Board n :=
  fun y x => J (z y (x - shift m))

lemma channel_at_seed (m ch : Bool) {a b : ℝ} (ha : 0 < a ∧ gain (16*a^3) = b)
    {y x : ZMod n} {i j : ℤ} (hy : Shadow y i) (hx : Shadow x j)
    (hi : i ∈ window) (hj : j ∈ window) :
    row (inputs (init n m a) y x ch) =
      if ch then (init n m b y (x-shift m)).1 else -(init n m b y (x-shift m)).2 := by
  let f := fun t : Tap => sample (glyph m (i+t.dy) (j+t.dx)) ch t.yChannel
  have hcast (t : Tap) (h : Near t) :
      inputs (init n m a) y x ch t = (f t : ℝ)*a := by
    unfold inputs init f
    simp only [glyph_shadow m hy hx _ _ h.1 h.2.1 h.2.2.1 h.2.2.2]
    cases ch <;> cases t.yChannel <;> simp [sample,channel]
  have test := certified
  simp only [List.all_eq_true] at test
  have hm : m ∈ [false,true] := by cases m <;> simp
  have hc : ch ∈ [false,true] := by cases ch <;> simp
  have result := valid_readout ha (test m hm ch hc i hi j hj)
  have off : glyph m y (x-shift m) = glyph m i (j-shift m) := by
    have hh := glyph_shadow m hy hx 0 (-shift m) (by decide) (by decide)
      (by cases m <;> decide) (by cases m <;> decide)
    simpa [sub_eq_add_neg] using hh
  unfold row
  rw [lift_counts _ f _ ha.1.le hcast _ bounds]
  rw [result]
  cases ch <;> simp [init,off]

theorem seed_scaled (hn : 7 ≤ n) (m : Bool) {a b : ℝ} (ha : 0 < a ∧ gain (16*a^3) = b) :
    evolve (init n m a) = transport m (init n m b) := by
  funext y x
  obtain ⟨i,hi,hy⟩ := shadow_exists hn y
  obtain ⟨j,hj,hx⟩ := shadow_exists hn x
  exact Prod.ext (channel_at_seed m false ha hy hx hi hj)
    (channel_at_seed m true ha hy hx hi hj)

theorem seed_step (hn : 7 ≤ n) (m : Bool) {a : ℝ} (ha : Fixed a) :
    evolve (init n m a) = transport m (init n m a) :=
  seed_scaled hn m ha

lemma totals_neg (f : Tap → ℝ) (es : List Cubic) :
    totals (-f) es = (-(totals f es).1,(totals f es).2) := by
  induction es with
  | nil => simp [totals]
  | cons e es ih =>
    have h : contrib (-f) e = -contrib f e := by
      unfold contrib
      split <;> simp
    simp only [totals,h,ih,abs_neg,neg_add]

lemma row_neg (f : Tap → ℝ) : row (-f) = -row f := by
  unfold row
  rw [totals_neg]
  simp [readout, neg_div]

theorem commutes (m : Bool) :
    Function.Commute (evolve (n:=n)) (transport m) := by
  intro z
  funext y x
  have h0 : inputs (transport m z) y x false = -inputs z y (x-shift m) true := by
    funext t
    have e : x+t.dx-shift m = x-shift m+t.dx := by abel
    cases h : t.yChannel <;> simp [inputs,transport,J,channel,h,e]
  have h1 : inputs (transport m z) y x true = inputs z y (x-shift m) false := by
    funext t
    have e : x+t.dx-shift m = x-shift m+t.dx := by abel
    cases h : t.yChannel <;> simp [inputs,transport,J,channel,h,e]
  change (row _,row _) = J _
  rw [h0,h1,row_neg]
  rfl

theorem solution (hn : 7 ≤ n) (m : Bool) {a : ℝ} (ha : Fixed a) (t : ℕ) :
    evolve^[t] (init n m a) = (transport m)^[t] (init n m a) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply',ih,(commutes m).iterate_right t
      (init n m a),seed_step hn m ha,Function.iterate_succ_apply]

def slide (d : ZMod n) (z : Board n) : Board n := fun y x => z y (x-d)

theorem slide_equivariant (d : ZMod n) (z : Board n) :
    evolve (slide d z) = slide d (evolve z) := by
  funext y x
  have h (ch) : inputs (slide d z) y x ch = inputs z y (x-d) ch := by
    funext t
    simp only [inputs,slide,show x+t.dx-d = x-d+t.dx by abel]
  simp only [evolve,slide]
  exact Prod.ext (congrArg row (h false)) (congrArg row (h true))

theorem period_four (hn : 7 ≤ n) (m : Bool) {a : ℝ} (ha : Fixed a) :
    evolve^[4] (init n m a) = slide (4 * (shift m : ZMod n)) (init n m a) := by
  rw [solution hn m ha]
  funext y x
  change (transport m (transport m (transport m (transport m (init n m a))))) y x = _
  simp only [transport,slide,J,neg_neg,Prod.mk.eta]
  rw [show x - shift m - shift m - shift m - shift m =
    x - 4 * (shift m : ZMod n) by ring]

/-- The resting and moving exact solutions coexist at one positive
amplitude on the same autonomous, translation-equivariant map.
The initially silent receiver at (0,2) distinguishes the two outcomes. -/
theorem coexistence (hn : 7 ≤ n) :
    ∃ a ∈ Set.Icc (88/100 : ℝ) (89/100), Fixed a ∧
    (∀ m t, evolve^[t] (init n m a) = (transport m)^[t] (init n m a)) ∧
    evolve^[4] (init n false a) = init n false a ∧
    evolve^[4] (init n true a) = slide 4 (init n true a) ∧
    init n true a 0 2 = 0 ∧ evolve (init n true a) 0 2 = (0,-a) := by
  obtain ⟨a,ha,hf⟩ := fixed_exists
  refine ⟨a,ha,hf,fun m t => solution hn m hf t,?_,?_,?_,?_⟩
  · rw [period_four hn false hf]
    funext y x
    simp [slide,shift]
  · simpa [shift] using period_four hn true hf
  · have nz : (2 : ZMod n) ≠ 0 := by
      have h := ZMod.intCast_zmod_eq_zero_iff_dvd 2 n
      norm_num at h
      intro eq
      have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (h.mp eq) (by omega)
      omega
    have no : (2 : ZMod n) ≠ 1 := by
      intro eq
      have : (1 : ZMod n) = 0 := add_right_cancel (show (1 : ZMod n)+1 = 0+1 by simpa [one_add_one_eq_two] using eq)
      exact nz (by rw [← one_add_one_eq_two,this,add_zero])
    simp [init,glyph,nz,no]
  · haveI : Fact (1 < n) := ⟨by omega⟩
    rw [seed_step hn true hf]
    simp [transport,J,shift,init,glyph,pixel,show (2:ZMod n)-1=1 by ring]

/-! ## Simultaneous on-site cubic regeneration -/

def rawGain (w x : ℝ) := w*x^3 / (16/11+w*x^3) - 1/2^20

lemma rawGain_eq {w x : ℝ} (h : 0 < rawGain w x) : gain (w*x^3) = rawGain w x := by
  unfold rawGain at h
  unfold gain clip shrinkTau
  rw [if_pos (sub_pos.mp h)]
  rfl

lemma rawGain_bound {x : ℝ} (hx : x ∈ Set.Icc (7/10 : ℝ) (8/10)) :
    0 < rawGain 16 x := by
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num) hx.1
  have h3 : (7/10 : ℝ)^3 ≤ x^3 := pow_le_pow_left₀ (by norm_num) hx.1 3
  unfold rawGain
  apply sub_pos.mpr
  apply (lt_div_iff₀ (by positivity : (0:ℝ) < 16/11+16*x^3)).mpr
  linarith

theorem amplitudes_exist :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ gain (16*a^3) = b ∧ gain (8*b^3) = a := by
  let I := Set.Icc (7/10 : ℝ) (8/10)
  have c1 : ContinuousOn (rawGain 16) I := by
    apply ContinuousOn.sub _ continuousOn_const
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le (by norm_num) hx.1
    positivity
  have c2 : ContinuousOn (fun x => rawGain 8 (rawGain 16 x)) I := by
    apply ContinuousOn.sub _ continuousOn_const
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro x hx
    have := rawGain_bound hx
    positivity
  obtain ⟨a,ha,eq⟩ := intermediate_value_Icc' (show (7:ℝ)/10 ≤ 8/10 by norm_num)
    (c2.sub continuousOn_id) (show 0 ∈ Set.Icc
      (rawGain 8 (rawGain 16 (8/10))-8/10)
      (rawGain 8 (rawGain 16 (7/10))-7/10) by
        constructor <;> norm_num [rawGain])
  have h : rawGain 8 (rawGain 16 a) = a := sub_eq_zero.mp eq
  have hp : 0 < a := lt_of_lt_of_le (by norm_num) ha.1
  exact ⟨a,_,hp,rawGain_bound ha,rawGain_eq (rawGain_bound ha),
    (rawGain_eq (h.symm ▸ hp : 0 < rawGain 8 (rawGain 16 a))).trans h⟩

def regen (x : ℝ) := clip (8*x^3 / (16/11+8*|x|^3))
@[simp] lemma regen_neg (x : ℝ) : regen (-x) = -regen x := by
  unfold regen
  rw [abs_neg,show (-x)^3 = -(x^3) by ring, mul_neg, neg_div, clip_neg]
@[simp] lemma regen_zero : regen 0 = 0 := by simp [regen]

def restore (z : Board n) : Board n := fun i j => (regen (z i j).1,regen (z i j).2)
def buffered (p : Board n × Board n) := (restore p.2, evolve p.1)
def dual (m : Bool) (p : Board n × Board n) := (transport m p.1,transport m p.2)

lemma restore_seed (m : Bool) {a b : ℝ} (hb : 0 < b) (h : gain (8*b^3) = a) :
    restore (init n m b) = init n m a := by
  have h0 : regen b = a := by simpa [regen,gain,abs_of_pos hb] using h
  funext i j
  cases m <;> simp [restore,init,glyph,pixel] <;> split_ifs <;> simp [h0]

lemma restore_transport (m : Bool) (z : Board n) :
    restore (transport m z) = transport m (restore z) := by
  funext i j
  simp [restore,transport,J]

theorem buffered_orbit (hn : 7 ≤ n) (m : Bool) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h1 : gain (16*a^3) = b) (h2 : gain (8*b^3) = a) (t : ℕ) :
    buffered^[2*t] (init n m a, init n m b) =
    (dual m)^[t] (init n m a, init n m b) := by
  have comm : Function.Commute (buffered (n:=n)) (dual m) := by
    intro p
    exact Prod.ext (restore_transport m _) (commutes m _)
  have step2 : buffered^[2] (init n m a, init n m b) =
      dual m (init n m a, init n m b) := by
    change (restore (evolve _), evolve (restore _)) = _
    rw [seed_scaled hn m (a:=a) (b:=b) ⟨ha,h1⟩, restore_transport,
      restore_seed m hb h2,seed_scaled hn m (a:=a) (b:=b) ⟨ha,h1⟩]
    rfl
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Nat.mul_succ, Function.iterate_add_apply, step2,
      comm.iterate_left (2*t) _,ih, Function.iterate_succ_apply']

end
end Genesis.MovingSquareLaws
