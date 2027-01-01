import Genesis.PredictionLaws
import Genesis.MergerLaws

-- Released under MIT + No Capture License (MITNC-1.1) as described in the file LICENSE.

/-! Bare trial 19424. A history starts six free ticks before contact.
The recorded timing table is a finite observation, not a proof of its
underlying interval simulation. Zero means the port was not sampled. -/
namespace Genesis.ProbeLaws
open Genesis.DriftLaws Genesis.PredictionLaws
set_option maxRecDepth 4096

def view (s : ℕ) := word s 6
def currentMask (s : ℕ) := T^[6] s
def free (s t : ℕ) := jump (T^[t] (currentMask s))

theorem free_predicts : Predicts view (fun s _ => valid s = true) free := by
  apply (common _ _ _).mpr
  intro s u t eq a b
  simpa [free,currentMask,Function.iterate_add_apply] using six_predict a b eq (t+6)

def mirror (m : ℕ) := m/16 + 16*(m%16)

/-- The two gap columns for the left probe. 18 means active through 17. -/
def observed (m : ℕ) : ℕ × ℕ :=
  if m < 256 then
    (if m < 128 then
    (if m < 64 then
    (if m < 32 then
    (if m < 16 then
    (if m < 8 then
    (if m < 4 then
    (if m < 2 then (0,0) else
    (if m < 3 then (8,14) else (18,12))) else
    (if m < 6 then
    (if m < 5 then (10,13) else (17,18)) else
    (if m < 7 then (0,0) else (0,12)))) else
    (if m < 12 then
    (if m < 10 then (0,0) else
    (if m < 11 then (11,12) else (10,12))) else
    (if m < 14 then
    (if m < 13 then (8,12) else (4,2)) else (0,0)))) else
    (if m < 24 then
    (if m < 20 then
    (if m < 18 then
    (if m < 17 then (0,0) else (0,18)) else
    (if m < 19 then (8,4) else (10,12))) else
    (if m < 22 then
    (if m < 21 then (18,18) else (18,3)) else (0,0))) else
    (if m < 28 then
    (if m < 26 then (0,0) else
    (if m < 27 then (10,18) else (9,17))) else
    (if m < 30 then
    (if m < 29 then (18,3) else (13,10)) else (0,0))))) else (0,0)) else
    (if m < 96 then (0,0) else
    (if m < 112 then
    (if m < 104 then
    (if m < 100 then
    (if m < 98 then (0,0) else
    (if m < 99 then (10,3) else (16,18))) else
    (if m < 102 then
    (if m < 101 then (13,18) else (5,5)) else
    (if m < 103 then (0,11) else (0,0)))) else
    (if m < 108 then
    (if m < 106 then (0,0) else
    (if m < 107 then (15,9) else (5,3))) else
    (if m < 110 then
    (if m < 109 then (7,9) else (18,16)) else (0,0)))) else
    (if m < 120 then
    (if m < 116 then
    (if m < 114 then
    (if m < 113 then (0,11) else (0,0)) else
    (if m < 115 then (12,18) else (18,11))) else
    (if m < 118 then
    (if m < 117 then (8,12) else (10,13)) else (0,0))) else
    (if m < 124 then
    (if m < 122 then (0,0) else
    (if m < 123 then (7,2) else (8,9))) else
    (if m < 126 then
    (if m < 125 then (10,14) else (4,10)) else (0,0))))))) else
    (if m < 192 then
    (if m < 160 then
    (if m < 144 then
    (if m < 136 then
    (if m < 132 then
    (if m < 130 then (0,0) else
    (if m < 131 then (4,3) else (8,15))) else
    (if m < 134 then
    (if m < 133 then (15,9) else (9,18)) else (0,0))) else
    (if m < 140 then
    (if m < 138 then (0,0) else
    (if m < 139 then (17,11) else (9,3))) else
    (if m < 142 then
    (if m < 141 then (9,16) else (13,18)) else
    (if m < 143 then (0,0) else (0,9))))) else
    (if m < 152 then
    (if m < 148 then
    (if m < 146 then (0,0) else
    (if m < 147 then (8,10) else (18,2))) else
    (if m < 150 then
    (if m < 149 then (8,11) else (10,10)) else (0,0))) else
    (if m < 156 then
    (if m < 154 then
    (if m < 153 then (0,0) else (0,17)) else
    (if m < 155 then (14,13) else (18,18))) else
    (if m < 158 then (8,15) else (0,0))))) else (0,0)) else
    (if m < 224 then (0,0) else
    (if m < 240 then
    (if m < 232 then
    (if m < 228 then
    (if m < 226 then (0,0) else (10,11)) else
    (if m < 230 then
    (if m < 229 then (6,2) else (8,12)) else (0,0))) else
    (if m < 236 then
    (if m < 234 then (0,0) else
    (if m < 235 then (8,12) else (18,15))) else
    (if m < 238 then
    (if m < 237 then (11,16) else (8,11)) else
    (if m < 239 then (0,11) else (0,0))))) else
    (if m < 248 then
    (if m < 244 then
    (if m < 242 then (0,0) else
    (if m < 243 then (9,5) else (10,9))) else
    (if m < 246 then
    (if m < 245 then (13,15) else (7,3)) else (0,0))) else
    (if m < 252 then
    (if m < 250 then
    (if m < 249 then (0,9) else (0,0)) else
    (if m < 251 then (18,18) else (7,6))) else
    (if m < 254 then
    (if m < 253 then (9,3) else (15,16)) else (0,0))))))))
  else (0,0)

/-- Bits are chronological, +1 represented by 1. This policy is a
function of the observed shifts alone. It selects a gap and a side. -/
def choose (w : List ℤ) : Bool × Bool × Bool :=
  let i := w.foldl (fun a j => 2*a + if j = 1 then 1 else 0) (0 : ℕ)
  let stop := w == [0,0,0,0,0,0]
  (w.getLast? == some 1, stop || Nat.testBit 11460023975094276345 i, stop)

def observe (table : ℕ → ℕ × ℕ) (m : ℕ) (probe : Bool × Bool × Bool) :=
  let a := if probe.1 then mirror m else m
  let col := table a
  (if probe.2.1 then col.2 else col.1, if probe.2.2 then (table (T a)).2 else 0)

def code (table : ℕ → ℕ × ℕ) (s : ℕ) :=
  (view s,observe table (currentMask s) (choose (view s)))

def legal (s : ℕ) : Bool :=
  let p := choose (view s)
  let k := (code observed s).2
  let j := jump (T^[5] s)
  (if p.2.2 then j == 0 && !p.1 && p.2.1 && 1 ≤ k.2 && k.2 ≤ 18
   else (if p.1 then j == 1 else j == -1) && k.2 == 0) &&
   1 ≤ k.1 && k.1 ≤ 18

set_option maxHeartbeats 35000000 in
theorem census : masks.length = 136 ∧ (masks.map view).eraseDups.length = 65 ∧
    (masks.map currentMask).Nodup ∧ (masks.map currentMask).all valid = true := by
  decide +kernel

set_option maxHeartbeats 45000000 in
theorem table_check : masks.all legal = true ∧ (masks.map (code observed)).Nodup := by
  decide +kernel

theorem identifies {s u : ℕ} (hs : s ∈ masks) (hu : u ∈ masks)
    (same : view s = view u)
    (test : observe observed (currentMask s) (choose (view s)) =
      observe observed (currentMask u) (choose (view s))) : currentMask s = currentMask u := by
  apply congrArg currentMask
  apply List.inj_on_of_nodup_map table_check.2 hs hu
  unfold code
  rw [← same,test]

theorem rest_split : valid 17 = true ∧ valid 238 = true ∧
    view 17 = view 238 ∧ currentMask 17 = 17 ∧ currentMask 238 = 238 ∧
    (code observed 17).2 = (18,11) ∧ (code observed 238).2 = (11,18) := by
  decide +kernel

theorem not_sufficient : ¬Predicts view (fun s (_ : Unit) => valid s = true)
    (fun s _ => (code observed s).2.1) := by
  obtain ⟨a,b,e,_,_,c,d⟩ := rest_split
  apply (obstruction _ _ _).mpr
  refine ⟨17,238,(),e,a,b,?_⟩
  rw [c,d]
  decide

/-- Any refinement of the six shifts predicting these selected tests
must distinguish the entire recurrent set. -/
theorem forced_resolution {V : Type*} (v : ℕ → V)
    (fine : ∀ i j, v i = v j → view i = view j)
    (ok : Predicts v (fun s (_ : Unit) => s ∈ masks) (fun s _ => (code observed s).2))
    {s u : ℕ} (hs : s ∈ masks) (hu : u ∈ masks) (eq : v s = v u) : s = u := by
  apply List.inj_on_of_nodup_map table_check.2 hs hu
  exact Prod.ext (fine s u eq) ((common _ _ _).mp ok s u () eq hs hu)

/-! Independent one-step obstruction using the integer cubic rows.
Each launch has the same positive amplitude, zero background and a
common partner on sites 3 and 4. No production history is assumed. -/
open Genesis.MergerLaws Genesis.SquareLaws

def contact (m : ℕ) := countRow (pattern ((0,m),(3,27))) 2 0

theorem fast : valid 177 = true ∧ valid 78 = true ∧ valid 27 = true ∧
    T 177 = 177 ∧ T 78 = 78 ∧ T 27 = 27 ∧
    view 177 = view 78 ∧ jump 177 = 1 ∧ jump 78 = 1 ∧ jump 27 = -1 ∧
    contact 177 = (-4,4) ∧ contact 78 = (0,4) := by decide +kernel

noncomputable def center (a : ℝ) (m : ℕ) :=
  clip (8*((contact m).1:ℝ)*a^3/(16/11+8*((contact m).2:ℝ)*a^3))

theorem split_center {a : ℝ} (ha : 49/100 ≤ a) :
    (∀ t, free 177 t = free 78 t) ∧ center a 177 < 0 ∧ center a 78 = 0 := by
  obtain ⟨h,k,_,_,_,_,e,_,_,_,u,v⟩ := fast
  refine ⟨fun t => (common _ _ _).mp free_predicts _ _ t e h k,?_⟩
  have l := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 49/100) ha 3
  have d : 0 < 16/11+8*(4:ℝ)*a^3 := by linarith
  have m : 8*(-4:ℝ)*a^3/(16/11+8*4*a^3) < -(1/2^20) :=
    (div_lt_iff₀ d).mpr (by linarith)
  unfold center
  rw [u,v]
  norm_num [clip, Genesis.Core.Substrate.shrinkTau]
  norm_num at m
  split_ifs <;> linarith

end Genesis.ProbeLaws
