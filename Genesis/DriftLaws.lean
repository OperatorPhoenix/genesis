import Genesis.MovingSquareLaws

-- Released under MIT + No Capture License (MITNC-1.1) as described in the file LICENSE.

/-! GENESIS. Four-channel integer sign quotient for the signed cubic
trial 19424. Velocity and corrector use units of 1/57. The finite transition
certificate concerns two isolated full sites and no other inputs. -/
namespace Genesis.DriftLaws
noncomputable section

abbrev Q4 := Fin 4 → ℤ
def terms (u v : Q4) : Bool → Fin 4 → ℤ × ℤ
  | false, 0 => (-u 2*v 0*v 1, -u 0*u 3*v 3)
  | false, 1 => (u 3*v 0*v 3, u 0*u 2*v 1)
  | false, 2 => (u 3*v 0*v 3, u 0*u 2*v 1)
  | false, 3 => (u 2*v 0*v 3, u 0*u 3*v 1)
  | true, 0 => (u 1*v 2*v 3, -u 0*u 3*v 0)
  | true, 1 => (-u 1*u 3*v 2, u 0*v 0*v 3)
  | true, 2 => (u 1*u 3*v 2, -u 0*v 0*v 3)
  | true, 3 => (u 3*v 0*v 2, -u 0*u 1*v 3)
def signal (z : ℤ × ℤ) := z.1+z.2
def load (z : ℤ × ℤ) := |z.1|+|z.2|
def bit (m i : ℕ) : ℤ := if m.testBit i then -1 else 1
def L (m : ℕ) : Q4 := fun i => bit m i.val
def R (m : ℕ) : Q4 := fun i => bit m (4+i.val)
def A (v : Q4) := v 0*v 1*v 3
def B (v : Q4) := v 0*v 2*v 3
def current (m : ℕ) := B (L m)*A (R m)-A (L m)*B (R m)
def jump (m : ℕ) := current m / 2

structure Record where
  next : ℕ
  speed : ℤ
  chi : ℤ
  cycle : ℕ

def outside : Record := ⟨0,0,0,20⟩
def entry (m : ℕ) : Record :=
  if m < 16 then (if m < 8 then (if m < 4 then (if m < 2 then outside else (if m < 3 then ⟨81,3,-30,1⟩ else ⟨250,3,-114,2⟩)) else (if m < 6 then (if m < 5 then ⟨29,-19,0,3⟩ else ⟨40,3,-174,1⟩) else (if m < 7 then outside else ⟨143,0,0,4⟩))) else (if m < 12 then (if m < 10 then outside else (if m < 11 then ⟨227,3,6,2⟩ else ⟨183,-3,-72,6⟩)) else (if m < 14 then (if m < 13 then ⟨206,3,36,1⟩ else ⟨4,-19,38,3⟩) else outside))) else
  if m < 32 then (if m < 24 then (if m < 20 then (if m < 18 then (if m < 17 then outside else ⟨238,0,0,0⟩) else (if m < 19 then ⟨2,3,30,1⟩ else ⟨222,-3,-90,7⟩)) else (if m < 22 then (if m < 21 then ⟨167,19,-38,8⟩ else ⟨229,-3,-24,6⟩) else outside)) else (if m < 28 then (if m < 26 then outside else (if m < 27 then ⟨56,-3,-78,7⟩ else ⟨27,-57,0,9⟩)) else (if m < 30 then (if m < 29 then ⟨252,3,-54,1⟩ else ⟨65,-19,-38,3⟩) else outside))) else
  if m < 48 then (if m < 40 then (if m < 36 then (if m < 34 then (if m < 33 then ⟨21,-3,30,6⟩ else ⟨32,-3,-30,6⟩) else outside) else (if m < 38 then outside else (if m < 39 then ⟨89,19,0,10⟩ else ⟨242,-19,76,11⟩))) else (if m < 44 then (if m < 42 then (if m < 41 then ⟨198,3,-120,1⟩ else ⟨12,3,96,1⟩) else outside) else (if m < 46 then outside else (if m < 47 then ⟨235,19,38,12⟩ else ⟨191,19,-38,12⟩)))) else
  if m < 64 then (if m < 56 then (if m < 52 then (if m < 50 then (if m < 49 then ⟨175,-3,114,7⟩ else ⟨237,3,90,2⟩) else outside) else (if m < 54 then outside else (if m < 55 then ⟨10,3,66,2⟩ else ⟨214,3,42,2⟩))) else (if m < 60 then (if m < 58 then (if m < 57 then ⟨244,-3,-18,7⟩ else ⟨73,3,-66,2⟩) else outside) else (if m < 62 then outside else (if m < 63 then ⟨48,-3,54,7⟩ else ⟨19,-3,-36,7⟩)))) else
  if m < 80 then (if m < 72 then (if m < 68 then (if m < 66 then (if m < 65 then ⟨209,19,0,8⟩ else ⟨122,-19,38,3⟩) else outside) else (if m < 70 then outside else (if m < 71 then ⟨157,-19,38,13⟩ else ⟨168,19,38,8⟩))) else (if m < 76 then (if m < 74 then (if m < 73 then ⟨99,-3,-12,7⟩ else ⟨55,3,-12,2⟩) else outside) else (if m < 78 then outside else (if m < 79 then ⟨78,57,0,14⟩ else ⟨132,3,72,2⟩)))) else
  if m < 96 then (if m < 88 then (if m < 84 then (if m < 82 then (if m < 81 then ⟨130,-3,174,6⟩ else ⟨94,3,24,1⟩) else outside) else (if m < 86 then outside else (if m < 87 then ⟨39,-19,0,11⟩ else ⟨101,19,76,12⟩))) else (if m < 92 then (if m < 90 then (if m < 89 then ⟨184,19,0,12⟩ else ⟨155,19,38,10⟩) else outside) else (if m < 94 then outside else (if m < 95 then ⟨124,3,78,1⟩ else ⟨193,-3,-6,6⟩)))) else
  if m < 112 then (if m < 104 then (if m < 100 then (if m < 98 then outside else (if m < 99 then ⟨149,-19,0,15⟩ else ⟨160,-3,-66,7⟩)) else (if m < 102 then (if m < 101 then ⟨217,19,-38,16⟩ else ⟨114,19,0,12⟩) else (if m < 103 then ⟨153,0,0,17⟩ else outside))) else (if m < 108 then (if m < 106 then outside else (if m < 107 then ⟨70,-19,-38,13⟩ else ⟨140,-3,12,6⟩)) else (if m < 110 then (if m < 109 then ⟨107,-3,66,6⟩ else ⟨63,-3,-96,7⟩) else outside))) else
  if m < 128 then (if m < 120 then (if m < 116 then (if m < 114 then (if m < 113 then ⟨248,0,0,5⟩ else outside) else (if m < 115 then ⟨47,19,-76,12⟩ else ⟨109,-3,-42,7⟩)) else (if m < 118 then (if m < 117 then ⟨138,-19,-38,3⟩ else ⟨86,-19,-76,11⟩) else outside)) else (if m < 124 then (if m < 122 then outside else (if m < 123 then ⟨116,-19,0,3⟩ else ⟨201,3,12,1⟩)) else (if m < 126 then (if m < 125 then ⟨176,3,18,1⟩ else ⟨147,-3,120,7⟩) else outside))) else
  if m < 144 then (if m < 136 then (if m < 132 then (if m < 130 then outside else (if m < 131 then ⟨108,-3,120,6⟩ else ⟨79,3,18,2⟩)) else (if m < 134 then (if m < 133 then ⟨54,3,12,2⟩ else ⟨139,-19,0,11⟩) else outside)) else (if m < 140 then (if m < 138 then outside else (if m < 139 then ⟨169,-19,-76,3⟩ else ⟨117,-19,-38,11⟩)) else (if m < 142 then (if m < 141 then ⟨146,-3,-42,6⟩ else ⟨208,19,-76,8⟩) else (if m < 143 then outside else ⟨7,0,0,4⟩)))) else
  if m < 160 then (if m < 152 then (if m < 148 then (if m < 146 then outside else (if m < 147 then ⟨192,-3,-96,6⟩ else ⟨148,-3,66,7⟩)) else (if m < 150 then (if m < 149 then ⟨115,-3,12,7⟩ else ⟨185,-19,-38,15⟩) else outside)) else (if m < 156 then (if m < 154 then (if m < 153 then outside else ⟨102,0,0,17⟩) else (if m < 155 then ⟨141,19,0,8⟩ else ⟨38,19,-38,10⟩)) else (if m < 158 then (if m < 157 then ⟨95,-3,-66,6⟩ else ⟨106,-19,0,13⟩) else outside))) else
  if m < 176 then (if m < 168 then (if m < 164 then (if m < 162 then (if m < 161 then ⟨62,-3,-6,7⟩ else ⟨131,3,78,2⟩) else outside) else (if m < 166 then outside else (if m < 167 then ⟨100,19,38,16⟩ else ⟨71,19,0,8⟩))) else (if m < 172 then (if m < 170 then (if m < 169 then ⟨154,19,76,8⟩ else ⟨216,-19,0,3⟩) else outside) else (if m < 174 then outside else (if m < 175 then ⟨161,3,24,2⟩ else ⟨125,-3,174,7⟩)))) else
  if m < 192 then (if m < 184 then (if m < 180 then (if m < 178 then (if m < 177 then ⟨123,3,72,1⟩ else ⟨177,57,0,18⟩) else outside) else (if m < 182 then outside else (if m < 183 then ⟨200,3,-12,1⟩ else ⟨156,-3,-12,6⟩))) else (if m < 188 then (if m < 186 then (if m < 185 then ⟨87,19,38,12⟩ else ⟨98,-19,38,15⟩) else outside) else (if m < 190 then outside else (if m < 191 then ⟨133,-19,38,11⟩ else ⟨46,19,0,12⟩)))) else
  if m < 208 then (if m < 200 then (if m < 196 then (if m < 194 then (if m < 193 then ⟨236,-3,-36,6⟩ else ⟨207,-3,54,6⟩) else outside) else (if m < 198 then outside else (if m < 199 then ⟨182,3,-66,1⟩ else ⟨11,-3,-18,6⟩))) else (if m < 204 then (if m < 202 then (if m < 201 then ⟨41,3,42,1⟩ else ⟨245,3,66,1⟩) else outside) else (if m < 206 then outside else (if m < 207 then ⟨18,3,90,1⟩ else ⟨80,-3,114,6⟩)))) else
  if m < 224 then (if m < 216 then (if m < 212 then (if m < 210 then (if m < 209 then ⟨64,19,-38,8⟩ else ⟨20,19,38,8⟩) else outside) else (if m < 214 then outside else (if m < 215 then ⟨243,3,96,2⟩ else ⟨57,3,-120,2⟩))) else (if m < 220 then (if m < 218 then (if m < 217 then ⟨13,-19,76,3⟩ else ⟨166,19,0,16⟩) else outside) else (if m < 222 then outside else (if m < 223 then ⟨223,-3,-30,7⟩ else ⟨234,-3,30,7⟩)))) else
  if m < 240 then (if m < 232 then (if m < 228 then (if m < 226 then outside else (if m < 227 then ⟨190,-19,-38,11⟩ else ⟨3,3,-54,2⟩)) else (if m < 230 then (if m < 229 then ⟨228,-57,0,19⟩ else ⟨199,-3,-78,6⟩) else outside)) else (if m < 236 then (if m < 234 then outside else (if m < 235 then ⟨26,-3,-24,7⟩ else ⟨88,19,-38,12⟩)) else (if m < 238 then (if m < 237 then ⟨33,-3,-90,6⟩ else ⟨253,3,30,2⟩) else (if m < 239 then ⟨17,0,0,0⟩ else outside)))) else
  if m < 256 then (if m < 248 then (if m < 244 then (if m < 242 then outside else (if m < 243 then ⟨251,-19,38,11⟩ else ⟨49,3,36,2⟩)) else (if m < 246 then (if m < 245 then ⟨72,-3,-72,7⟩ else ⟨28,3,6,1⟩) else outside)) else (if m < 252 then (if m < 250 then (if m < 249 then ⟨112,0,0,5⟩ else outside) else (if m < 251 then ⟨215,3,-174,2⟩ else ⟨226,-19,0,11⟩)) else (if m < 254 then (if m < 253 then ⟨5,3,-114,1⟩ else ⟨174,3,-30,2⟩) else outside))) else
  outside

def valid (m : ℕ) : Bool := decide (m < 256) && decide ((entry m).cycle < 20)
def mask (m : ℕ) (i : ℤ) : Q4 := if i = 0 then L m else if i = 1 then R m else 0

def emitted (m : ℕ) (outer right : Bool) (i : Fin 4) :=
  if right then terms (L m) (R m) outer i else terms (R m) (L m) outer i

def position (outer right : Bool) : ℤ :=
  if right then (if outer then 2 else 1) else (if outer then -1 else 0)

def matchesCell (m : ℕ) (o d : Bool) (i : Fin 4) : Bool :=
  let z := emitted m o d i
  signal z == 2*mask (entry m).next (position o d - jump m) i && load z == 2

def check (m : ℕ) : Bool :=
  let r := entry m
  let s := entry r.next
  valid r.next && current m == 2*jump m && decide (-1 ≤ jump m) && decide (jump m ≤ 1) &&
  s.cycle == r.cycle && s.speed == r.speed && s.chi == r.chi + 57*jump m - r.speed &&
  [0,3,-3,19,-19,57,-57].contains r.speed &&
  [true,false].all (fun o => [true,false].all (fun d =>
    [0,1,2,3].all (fun i => matchesCell m o d i)))

set_option maxHeartbeats 9000000 in
theorem finite_certificate :
    ((List.range 256).filter valid).length = 136 ∧
    ((List.range 256).filter valid).all check = true := by decide +kernel

theorem checked {m : ℕ} (h : valid m = true) : check m = true := by
  apply List.all_eq_true.mp finite_certificate.2
  have live := h
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at live
  exact List.mem_filter.mpr ⟨List.mem_range.mpr live.1,h⟩

theorem transitions {m : ℕ} (h : valid m = true) :
    valid (entry m).next = true ∧
    current m = 2*jump m ∧ -1 ≤ jump m ∧ jump m ≤ 1 ∧
    (entry (entry m).next).cycle = (entry m).cycle ∧
    (entry (entry m).next).speed = (entry m).speed ∧
    (entry (entry m).next).chi = (entry m).chi + 57*jump m - (entry m).speed ∧
    (entry m).speed ∈ ([0,3,-3,19,-19,57,-57] : List ℤ) := by
  have c := checked h
  simp only [check,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.contains_iff_mem] at c
  tauto

theorem rows {m : ℕ} (h : valid m = true) (o d : Bool) (i : Fin 4) :
    signal (emitted m o d i) = 2*mask (entry m).next (position o d - jump m) i ∧
    load (emitted m o d i) = 2 := by
  have c := checked h
  rw [check,Bool.and_eq_true] at c
  have z := c.2
  simp only [List.all_eq_true,matchesCell,Bool.and_eq_true,beq_iff_eq] at z
  exact z o (by cases o <;> simp) d (by cases d <;> simp) i (by fin_cases i <;> simp)

abbrev Frame := ℤ × ℕ
def corrected (q : Frame) := 57*q.1-(entry q.2).chi
def step (q : Frame) : Frame := (q.1+jump q.2,(entry q.2).next)

theorem quotient (q : Frame) (h : valid q.2 = true) (t : ℕ) :
    valid (step^[t] q).2 = true ∧
    (entry (step^[t] q).2).speed = (entry q.2).speed ∧
    corrected (step^[t] q) = corrected q + t*(entry q.2).speed := by
  induction t with
  | zero => simp [h]
  | succ t ih =>
    obtain ⟨live,_,_,_,_,s,c,_⟩ := transitions ih.1
    rw [Function.iterate_succ_apply']
    refine ⟨live,s.trans ih.2.1,?_⟩
    have fact := ih.2.2
    unfold corrected at fact ⊢
    simp only [step,Nat.cast_succ,c]
    linarith [ih.2.1]

theorem telescope (q : Frame) (t : ℕ) :
    ∑ i ∈ Finset.range t, jump (step^[i] q).2 = (step^[t] q).1-q.1 := by
  have h (i : ℕ) : jump (step^[i] q).2 = (step^[i+1] q).1-(step^[i] q).1 := by
    rw [Function.iterate_succ_apply']
    simp [step]
  simp_rw [h]
  exact Finset.sum_range_sub (fun i => (step^[i] q).1) t

open Genesis.SquareLaws in
def amplitude (a : ℝ) := gain (16*a^3)

theorem trapped {a : ℝ} (ha : a ∈ Set.Icc (49/100:ℝ) 1) :
    amplitude a ∈ Set.Icc (49/100:ℝ) 1 := by
  have l := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 49/100) ha.1 3
  have d : 0 < 16/11+16*a^3 := by linarith
  have p : 49/100+1/2^20 ≤ 16*a^3/(16/11+16*a^3) :=
    (le_div_iff₀ d).mpr (by linarith)
  have u : 16*a^3/(16/11+16*a^3) < 1 := (div_lt_iff₀ d).mpr (by linarith)
  unfold amplitude Genesis.SquareLaws.gain Genesis.SquareLaws.clip
    Genesis.Core.Substrate.shrinkTau
  rw [if_pos (by linarith)]
  constructor <;> linarith

def emitReal (a : ℝ) (z : ℤ × ℤ) :=
  Genesis.SquareLaws.clip (8*(signal z:ℝ)*a^3/(16/11+8*(load z:ℝ)*a^3))

theorem uniform_readout (m : ℕ) (h : valid m = true) (o d : Bool) (i : Fin 4) (a : ℝ) :
    emitReal a (emitted m o d i) =
      (mask (entry m).next (position o d-jump m) i : ℝ)*amplitude a := by
  obtain ⟨s,l⟩ := rows h o d i
  unfold emitReal
  rw [s,l]
  have small (n : ℕ) (x : ℤ) : mask n x i = 0 ∨ mask n x i = 1 ∨ mask n x i = -1 := by
    unfold mask L R bit
    split_ifs <;> simp
  rcases small (entry m).next (position o d-jump m) with e|e|e <;>
    rw [e] <;> norm_num [amplitude,Genesis.SquareLaws.gain,neg_div,← neg_mul]
  simp only [neg_mul,neg_div,Genesis.SquareLaws.clip_neg,one_mul]

/-- Incoming mask pairs from the extinction check. The check of extinction
itself uses rational interval replay outside Lean. -/
def incident : List (ℕ × ℕ) := [(198,228), (200,4), (57,27), (55,251), (207,116), (207,157), (48,139), (48,98), (167,27), (71,252), (38,3), (88,228), (78,108), (217,252), (177,122), (81,27), (7,228), (112,139), (17,29), (71,102)]
def labels : List (ℕ × ℕ) := [(1,19), (1,3), (2,9), (2,11), (6,3), (6,13), (7,11), (7,15), (8,9), (8,1), (10,2), (12,19), (14,6), (16,1), (18,3), (1,9), (4,19), (5,11), (0,3), (8,17)]

theorem label_check :
    incident.map (fun p => ((entry p.1).cycle,(entry p.2).cycle)) = labels ∧
    incident.all (fun p => valid p.1 && valid p.2 &&
      decide ((entry p.1).speed > (entry p.2).speed)) = true := by decide +kernel

/-- Conditional obstruction for any real weight carried solely by the
isolated cycle label and additive on the listed incident states. -/
theorem extinction_obstruction (w : ℕ → ℝ)
    (h : ∀ p ∈ incident, w (entry p.1).cycle + w (entry p.2).cycle = 0) :
    ∀ j < 20, w j = 0 := by
  have all : ∀ q ∈ labels, w q.1 + w q.2 = 0 := by
    rw [← label_check.1]
    intro q hq
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
    exact h p hp
  have h0 : w 1 + w 19 = 0 := all (1,19) (by decide)
  have h1 : w 1 + w 3 = 0 := all (1,3) (by decide)
  have h2 : w 2 + w 9 = 0 := all (2,9) (by decide)
  have h3 : w 2 + w 11 = 0 := all (2,11) (by decide)
  have h4 : w 6 + w 3 = 0 := all (6,3) (by decide)
  have h5 : w 6 + w 13 = 0 := all (6,13) (by decide)
  have h6 : w 7 + w 11 = 0 := all (7,11) (by decide)
  have h7 : w 7 + w 15 = 0 := all (7,15) (by decide)
  have h8 : w 8 + w 9 = 0 := all (8,9) (by decide)
  have h9 : w 8 + w 1 = 0 := all (8,1) (by decide)
  have h10 : w 10 + w 2 = 0 := all (10,2) (by decide)
  have h11 : w 12 + w 19 = 0 := all (12,19) (by decide)
  have h12 : w 14 + w 6 = 0 := all (14,6) (by decide)
  have h13 : w 16 + w 1 = 0 := all (16,1) (by decide)
  have h14 : w 18 + w 3 = 0 := all (18,3) (by decide)
  have h15 : w 1 + w 9 = 0 := all (1,9) (by decide)
  have h16 : w 4 + w 19 = 0 := all (4,19) (by decide)
  have h17 : w 5 + w 11 = 0 := all (5,11) (by decide)
  have h18 : w 0 + w 3 = 0 := all (0,3) (by decide)
  have h19 : w 8 + w 17 = 0 := all (8,17) (by decide)
  intro j hj
  interval_cases j <;> linarith

def masks := (List.range 256).filter valid
def T (m : ℕ) := (entry m).next
def word (m : ℕ) : ℕ → List ℤ
  | 0 => []
  | n+1 => jump m :: word (T m) n

def words (n : ℕ) := masks.map (fun m => word m n)
def binary : ℕ → List (List ℤ)
  | 0 => [[]]
  | n+1 => (binary n).flatMap (fun w => [1::w,(-1)::w])

set_option maxRecDepth 4096
set_option maxHeartbeats 15000000 in
theorem word_sizes :
    ([1,2,3,4,5,6,7].map fun n => (words n).eraseDups.length) =
    [3,5,9,17,33,65,65] := by decide +kernel

set_option maxHeartbeats 9000000 in
theorem six_classes :
    (binary 6).length = 64 ∧ (binary 6).Nodup ∧
    (binary 6).all (fun w => (words 6).count w == 2) = true ∧
    (words 6).count [0,0,0,0,0,0] = 8 ∧ (masks.map T).Nodup := by decide +kernel

theorem five_fail : valid 11 = true ∧ valid 64 = true ∧
    word 11 5 = word 64 5 ∧ word 11 6 ≠ word 64 6 ∧
    jump 2 = 1 ∧ jump 81 = 1 ∧ jump (T 2) = 1 ∧ jump (T 81) = -1 := by
  decide +kernel

def advance (w : List ℤ) :=
  match masks.find? (fun m => word m 6 == w) with
  | some m => word (T m) 6
  | none => []

set_option maxHeartbeats 16000000 in
theorem advance_check :
    masks.all (fun m => advance (word m 6) == word (T m) 6) = true := by decide +kernel

theorem six_predict {m n : ℕ} (hm : valid m = true) (hn : valid n = true)
    (eq : word m 6 = word n 6) (t : ℕ) : jump (T^[t] m) = jump (T^[t] n) := by
  induction t generalizing m n with
  | zero =>
    change jump m :: word (T m) 5 = jump n :: word (T n) 5 at eq
    exact (List.cons.inj eq).1
  | succ t ih =>
    have forward (i : ℕ) (hi : valid i = true) : advance (word i 6) = word (T i) 6 := by
      have c := hi
      simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at c
      exact eq_of_beq (List.all_eq_true.mp advance_check i
        (List.mem_filter.mpr ⟨List.mem_range.mpr c.1,hi⟩))
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply]
    exact ih (transitions hm).1 (transitions hn).1 (by rw [← forward m hm,← forward n hn,eq])


/-! ## Two flanking histories
Tags are signed amplitude classes. At tick one, class 1 lives only
on isolated sites. Only class 2 can participate in a live cubic there. -/
def frame (swap : Bool) (t : ℕ) (x : ℤ) : Q4 :=
  match swap,t with
  | b,0 =>
    let p : Q4 := ![-1,-1,-1,-1]
    let q : Q4 := ![1,-1,-1,1]
    if x = -1 then (if b then q else p)
    else if x = 2 then (if b then p else q) else mask 7 x
  | false, 1 => if x = -2 then ![-1,-1,1,1] else
      if x = 0 then ![-2,0,-2,0] else
      if x = 1 then ![2,2,0,-2] else
      if x = 3 then ![-1,1,-1,-1] else 0
  | false, 2 => if x = -1 then ![-1,-1,1,-1] else
      if x = 1 then ![1,1,1,1] else
      if x = 2 then ![0,1,-1,0] else 0
  | false, 3 => if x = 0 then ![1,0,0,0] else
      if x = 1 then ![1,0,0,-1] else
      if x = 2 then ![0,1,1,1] else
      if x = 3 then ![0,1,-1,0] else 0
  | false, 4 => if x = -1 then ![1,0,0,0] else
      if x = 1 then ![1,-1,-1,-1] else
      if x = 2 then ![1,-1,1,-1] else
      if x = 4 then ![0,1,-1,0] else 0
  | true, 1 => if x = -2 then ![1,-1,1,-1] else
      if x = 0 then ![-2,-2,0,-2] else
      if x = 1 then ![2,0,2,0] else
      if x = 3 then ![1,1,-1,1] else 0
  | true, 2 => if x = -1 then ![0,1,-1,0] else
      if x = 0 then ![-1,-1,-1,1] else
      if x = 2 then ![-1,-1,1,-1] else 0
  | true, 3 => if x = -2 then ![0,-1,1,0] else
      if x = -1 then ![0,1,1,-1] else
      if x = 0 then ![1,0,0,1] else
      if x = 1 then ![-1,0,0,0] else 0
  | true, 4 => if x = -3 then ![0,1,-1,0] else
      if x = -1 then ![1,-1,1,1] else
      if x = 0 then ![1,-1,-1,1] else
      if x = 2 then ![1,0,0,0] else 0
  | false,5 => mask 161 (x-2)
  | true,5 => mask 149 (x+2)
  | _,_ => 0

def tag (x : ℤ) := if x < 0 then (-1:ℤ) else if x=0 then 0 else 1

def pairSum (u v : Q4) (o : Bool) (k : Fin 4) : ℤ × ℤ :=
  let z := terms u v o k
  (signal z,load z)

def countRow (f : ℤ → Q4) (x : ℤ) (k : Fin 4) : ℤ × ℤ :=
  pairSum (f (x-1)) (f x) false k + pairSum (f (x+1)) (f x) false k +
  pairSum (f (x-2)) (f (x-1)) true k + pairSum (f (x+2)) (f (x+1)) true k

def isolated (z : ℤ → Q4) (x : ℤ) : Bool :=
  let empty (i : ℤ) := [0,1,2,3].all fun k => z i k == 0
  [0,1,2,3].all fun k =>
    (z x k).natAbs != 1 || (empty (x-1) && empty (x+1))

def required (t : ℕ) (v : ℤ) : ℤ × ℤ :=
  if t=0 ∧ v.natAbs = 2 then (4*tag v,6)
  else if t=0 ∨ t=4 then (2*tag v,2) else (tag v,1)

def localCheck (b : Bool) (t : ℕ) (x : ℤ) : Bool :=
  let f := frame b t
  let signs := fun i k => tag (f i k)
  (t != 1 || isolated f x) &&
  [0,1,2,3].all fun k =>
    let z := countRow signs x k
    let v := frame b (t+1) x k
    if v=0 then z.1 == 0 else z == required t v

/- The five input frames are supported in [-3,4]. All terms span
a nearest-neighbor bond so [-5,6] covers their entire output. -/
set_option maxHeartbeats 9000000 in
theorem swap_counts :
    [false,true].all (fun b => (List.range 5).all fun t =>
      (List.range 12).all fun j => localCheck b t ((j:ℤ)-5)) = true ∧
    valid 7 = true ∧ (entry 7).speed = 0 ∧
    valid 161 = true ∧ (entry 161).speed = 3 ∧
    valid 149 = true ∧ (entry 149).speed = -19 := by decide +kernel

def output (s d a : ℝ) := s*a^3/(16/11+d*a^3)-1/2^20
def common (a : ℝ) :=
  output 16 16 (output 8 8 (output 8 8 (output 8 8 (output 32 48 a))))

lemma response_bound {s d l u a : ℝ} (ha : l ≤ a) (hl : 0<l)
    (hd : 0<d) (hs : s ≤ d) (hu : 0<u)
    (h : (u+1/2^20)*(16/11+d*l^3) ≤ s*l^3) :
    u ≤ output s d a ∧ output s d a < 1 := by
  have h0 := hl.trans_le ha
  have dl : 0 < 16/11+d*l^3 := by positivity
  have da : 0 < 16/11+d*a^3 := by positivity
  have sl := (mul_pos (show 0<u+1/2^20 by positivity) dl).trans_le h
  have sa : 0 < s := pos_of_mul_pos_left sl (by positivity)
  have t : s*l^3/(16/11+d*l^3) ≤ s*a^3/(16/11+d*a^3) := by
    rw [div_le_div_iff₀ dl da]
    linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl.le ha 3) sa.le]
  have a1 : s*a^3/(16/11+d*a^3) < 1 := by
    rw [div_lt_iff₀ da]
    linarith [mul_le_mul_of_nonneg_right hs (show 0 ≤ a^3 by positivity)]
  unfold output
  constructor <;> linarith [(le_div_iff₀ dl).mpr h]

theorem swap_amplitude {a : ℝ} (h : 88/100 ≤ a) :
    common a ∈ Set.Icc (49/100:ℝ) 1 := by
  have p := response_bound (s:=32) (d:=48) (u:=638/1000) h
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have q := response_bound (s:=8) (d:=8) (u:=588/1000) p.1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have r := response_bound (s:=8) (d:=8) (u:=527/1000) q.1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t := response_bound (s:=8) (d:=8) (u:=445/1000) r.1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have v := response_bound (s:=16) (d:=16) (u:=49/100) t.1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨v.1,v.2.le⟩

lemma frame_bound (b : Bool) (t : ℕ) (ht : t ≤ 5) (x : ℤ) (hx : x < -3 ∨ 4 < x) :
    frame b t x = 0 := by
  cases b <;> interval_cases t <;> simp only [frame,mask] <;>
    split_ifs <;> first | rfl | omega

theorem swap_all (b : Bool) (t : ℕ) (ht : t < 5) (x : ℤ) :
    localCheck b t x = true := by
  by_cases h : -5 ≤ x ∧ x ≤ 6
  · have c := swap_counts.1
    simp only [List.all_eq_true] at c
    have z := c b (by cases b <;> simp) t (List.mem_range.mpr ht)
      (x+5).toNat (List.mem_range.mpr (by omega))
    rwa [show (((x+5).toNat:ℤ)-5)=x by omega] at z
  have z (k : ℤ) (hk : -2 ≤ k ∧ k ≤ 2) : frame b t (x+k) = 0 :=
    frame_bound _ _ (by omega) _ (by omega)
  have e := frame_bound b (t+1) (by omega) x (by omega)
  have u := frame_bound b t (by omega) x (by omega)
  have v : frame b t (x-1) = 0 := frame_bound _ _ (by omega) _ (by omega)
  have w : frame b t (x-2) = 0 := frame_bound _ _ (by omega) _ (by omega)
  simp [localCheck,e,u,v,w,z 1 (by decide),z 2 (by decide),isolated,countRow,
    pairSum,tag,signal,terms]

theorem swap_drift (t : ℕ) :
    corrected (step^[t] (2,161)) = corrected (2,161)+3*t ∧
    corrected (step^[t] (-2,149)) = corrected (-2,149)-19*t := by
  have a := (quotient (2,161) (by decide +kernel) t).2.2
  have b := (quotient (-2,149) (by decide +kernel) t).2.2
  change _ = _ + _ * (entry 161).speed at a
  change _ = _ + _ * (entry 149).speed at b
  rw [show (entry 161).speed = 3 by decide +kernel] at a
  rw [show (entry 149).speed = -19 by decide +kernel] at b
  constructor <;> linarith

end
end Genesis.DriftLaws
