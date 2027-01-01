import Genesis.FabricLaws

-- Released under MIT + No Capture License (MITNC-1.1) as described in the file LICENSE.

/-! Raw negative-sign bits on X. The packed certificate drops two sites
from each edge per generation. Nothing is assumed about the exterior. -/
namespace Genesis.WitnessLaws
open Genesis.FabricLaws

theorem independent {a b : ℝ} (h : Ready a b) (f g : Field) (n : ℕ) :
    tick^[2*n] (scene a b f g) = scene a b (F^[n] f) (F^[n] g) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ,Nat.add_comm (2*n),Function.iterate_add_apply,ih,
      Function.iterate_succ_apply' F,Function.iterate_succ_apply' F]
    exact (congrArg tick (step_scene h _ _)).trans (step_scene h _ _)

theorem raw_even {a b : ℝ} (h : Ready a b) (f g : Field) (n : ℕ) (i : ℤ) :
    ((tick^[2*n] (scene a b (encode f) g)).1 i < 0) ↔ rule^[n] f i = true := by
  have eq : encode (F^[n] (encode f)) = rule^[n] f := by
    induction n with
    | zero => funext j; simp [encode]
    | succ n ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply' rule,← decode,ih]
  rw [independent h]
  change signed (encode (F^[n] (encode f)) i) a < 0 ↔ _
  rw [eq]
  cases rule^[n] f i <;> simp [signed,h.1,not_lt.mpr h.1.le]

def nine (m e : Bool) : List Bool := [true,false,false,m,true,true,true,e,true]
def five (m e : Bool) : List Bool := [!m,m,true,m || e,e]
def win (f : Field) (i : ℤ) (k : ℕ) := (List.range k).map fun j => f (i+j)

theorem motif (f : Field) (m e : Bool) (h : win f (-3) 9 = nine m e) :
    win (rule f) (-1) 5 = five m e ∧ rule (rule f) 1 = (m == e) := by
  have r9 : List.range 9 = [0,1,2,3,4,5,6,7,8] := rfl
  have r5 : List.range 5 = [0,1,2,3,4] := rfl
  norm_num [win,nine,r9] at h
  rcases h with ⟨a,b,c,d,k,l,r,s,t⟩
  cases m <;> cases e <;> norm_num [win,five,r5,rule,gate,a,b,c,d,k,l,r,s,t]

def sweep (w : ℕ) : ℕ :=
  let mix := w ^^^ (w >>> 1) ^^^ (w >>> 3)
  mix ^^^ ((w ^^^ (w >>> 4)) &&& (mix ^^^ (w >>> 2)))

theorem sweep_gate (w j : ℕ) :
    (sweep w).testBit j = gate (w.testBit j) (w.testBit (1+j)) (w.testBit (2+j))
      (w.testBit (3+j)) (w.testBit (4+j)) := by
  simp only [sweep,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_shiftRight]
  generalize w.testBit j = l
  generalize w.testBit (1+j) = a
  generalize w.testBit (2+j) = x
  generalize w.testBit (3+j) = b
  generalize w.testBit (4+j) = r
  cases l <;> cases a <;> cases x <;> cases b <;> cases r <;> rfl

def Fits (f : Field) (n w : ℕ) := ∀ j : ℕ, j < 2*n → f ((j:ℤ)-n) = w.testBit j

theorem next {f : Field} {n w : ℕ} (h : Fits f n w) :
    Fits (rule f) (n-2) (sweep w) := by
  intro j hj
  rw [sweep_gate]
  unfold rule
  congr 1 <;> (rw [← h _ (by omega)]; congr 1; omega)

theorem run {f : Field} {n w : ℕ} (h : Fits f n w) (t : ℕ) :
    Fits (rule^[t] f) (n-2*t) (sweep^[t] w) := by
  induction t with
  | zero => simpa
  | succ t ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply' sweep,
      show n-2*(t+1) = n-2*t-2 by omega]
    exact next ih

def invert (f : Field) (i : ℤ) : Bool := f i ^^ decide (i=1)

theorem invert_one {f : Field} {w : ℕ} (h : Fits f 14 w) :
    Fits (invert f) 14 (w ^^^ 2^15) := by
  intro j hj
  rw [invert,h j hj,Nat.testBit_xor,Nat.testBit_two_pow]
  congr 1
  simp only [decide_eq_decide]
  omega

def seed (past : Bool) : ℕ :=
  18091043619130531113 ^^^ (if past then 2^32 else 0)

def launch (past : Bool) (d : Fin 5) :=
  seed past ^^^ (if d.val = 0 then 0 else 2^(45+d.val))

def foil (past : Bool) :=
  seed past ^^^ (if past then 2^25 + 2^27 + 2^31 else 2^28 + 2^35 + 2^44)

def bitwin (w : ℕ) := (List.range 9).map fun j => w.testBit (15+j)

def Check (w : ℕ) (p m e : Bool) : Prop :=
  w.testBit 32 = p ∧ bitwin (sweep^[7] w) = nine m e ∧
  (sweep^[12] w).testBit 8 = (m == e) ∧
  (sweep^[3] ((sweep^[9] w) ^^^ 2^15)).testBit 8 = !(m == e)

instance (w : ℕ) (p m e : Bool) : Decidable (Check w p m e) := by
  unfold Check
  infer_instance

set_option maxHeartbeats 6000000 in
theorem ten (p : Bool) (d : Fin 5) :
    Check (launch p d) p p (p ^^ decide (d.val ≠ 0)) ∧
    (sweep (launch p d)).testBit 30 = true ∧
    (sweep^[2] (launch p d)).testBit 28 = true := by
  cases p <;> fin_cases d <;> decide +kernel

theorem foils (p : Bool) : Check (foil p) p (!p) (!p) := by
  cases p <;> decide +kernel

def Report (f : Field) (p m e : Bool) : Prop :=
  f 0 = p ∧ win (rule^[7] f) (-3) 9 = nine m e ∧
  win (rule^[8] f) (-1) 5 = five m e ∧ rule^[9] f 1 = (m == e) ∧
  rule^[12] f 0 = (m == e) ∧ rule^[3] (invert (rule^[9] f)) 0 = !(m == e)

theorem report {f : Field} {w : ℕ} {p m e : Bool} (h : Fits f 32 w)
    (c : Check w p m e) : Report f p m e := by
  obtain ⟨a,b,k,l⟩ := c
  have block : win (rule^[7] f) (-3) 9 = nine m e := by
    rw [← b]
    unfold bitwin
    change (List.range 9).map (fun j : ℕ => rule^[7] f (-3+(j:ℤ))) = _
    refine List.map_congr_left fun j hj => ?_
    have hj' := List.mem_range.mp hj
    rw [← run h 7 (15+j) (by omega)]
    exact congrArg (rule^[7] f) (by omega)
  obtain ⟨u,v⟩ := motif _ _ _ block
  have t8 : rule^[8] f = rule (rule^[7] f) := Function.iterate_succ_apply' _ 7 _
  have t9 : rule^[9] f = rule (rule (rule^[7] f)) := by
    rw [Function.iterate_succ_apply' rule 8,t8]
  refine ⟨?_,block,by rw [t8,u],by rw [t9,v],?_,?_⟩
  · simpa using (h 32 (by decide)).trans a
  · simpa using (run h 12 8 (by decide)).trans k
  · simpa using (run (invert_one (run h 9)) 3 8 (by decide)).trans l

theorem selected {f : Field} {p : Bool} {d : Fin 5} (h : Fits f 32 (launch p d)) :
    rule f 0 = true ∧ rule^[2] f 0 = true ∧
    Report f p p (p ^^ decide (d.val ≠ 0)) := by
  obtain ⟨a,b,c⟩ := ten p d
  exact ⟨by simpa using (next h 30 (by decide)).trans b,
    by simpa using (run h 2 28 (by decide)).trans c,report h a⟩

theorem false_confirmation {f : Field} {p : Bool} (h : Fits f 32 (foil p)) :
    Report f p (!p) (!p) ∧ rule^[9] f 1 = true ∧ rule^[12] f 0 = true := by
  have a := report h (foils p)
  exact ⟨a,by simpa using a.2.2.2.1,by simpa using a.2.2.2.2.1⟩

/-- The matching g7 word can correspond to opposite actual pasts. -/
theorem indistinguishable {f g : Field} {p : Bool}
    (a : Fits f 32 (foil p)) (b : Fits g 32 (launch (!p) 0)) :
    f 0 ≠ g 0 ∧ win (rule^[7] f) (-3) 9 = win (rule^[7] g) (-3) 9 ∧
    rule^[9] f 1 = rule^[9] g 1 ∧ rule^[12] f 0 = rule^[12] g 0 := by
  obtain ⟨u,v,w⟩ := false_confirmation a
  have k := (selected b).2.2
  rw [u.1,k.1,u.2.1,k.2.1,v,w,k.2.2.2.1,k.2.2.2.2.1]
  cases p <;> decide

def poke (z : State) : State :=
  (fun i => if i = 1 then -z.1 i else z.1 i,z.2)

theorem poke_scene (a b : ℝ) (f g : Field) :
    poke (scene a b (encode f) g) = scene a b (encode (invert f)) g := by
  apply Prod.ext
  · funext i
    by_cases e : i = 1
    · cases s : f i <;> simp [poke,scene,encode,invert,← e,s,signed]
    · simp [poke,scene,encode,invert,e]
  · rfl

theorem diagnostic {a b : ℝ} (h : Ready a b) {f : Field} (g : Field)
    {p m e : Bool} (r : Report f p m e) :
    let z := scene a b (encode f) g
    ((tick^[24] z).1 0 < 0 ↔ m = e) ∧
    ((tick^[6] (poke (tick^[18] z))).1 0 < 0 ↔ m ≠ e) := by
  have k (n : ℕ) : F^[n] (encode f) = encode (rule^[n] f) := by
    have aux (v : Field) : encode (encode v) = v := by funext; simp [encode]
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply' rule,ih]
      conv_rhs => rw [← aux (rule^[n] f),decode,aux]
  dsimp only
  rw [raw_even h f g 12, independent h _ _ 9, k,poke_scene,raw_even h _ _ 3,
    r.2.2.2.2.1,r.2.2.2.2.2]
  cases m <;> cases e <;> decide

end Genesis.WitnessLaws
