import Genesis.DriftLaws

-- Released under MIT + No Capture License (MITNC-1.1) as described in the file LICENSE.

/-! Exterior transfer in the isolated two-site sign sector of trial 19424.
Bit zero is the sign of channel zero on the left. A set bit is negative.
All signals below are integer counts before normalization. -/
namespace Genesis.TransferLaws
open Genesis.DriftLaws
noncomputable section

def parity (m k : ℕ) : Bool :=
  ((List.range 8).filter (fun i => (m &&& k).testBit i)).length % 2 == 1

def flags (m : ℕ) := (parity m 189, parity m 219)

def activeAt (m : ℕ) (o d : Bool) : Bool :=
  if o then (if d then (flags m).2 else (flags m).1)
  else !(if d then (flags m).1 else (flags m).2)

def site (m : ℕ) (o d : Bool) : List ℤ :=
  ([0,1,2,3] : List (Fin 4)).map fun i => signal (emitted m o d i)

def bank (o : Bool) (m : ℕ) := (site m o false, site m o true)

set_option maxHeartbeats 12000000
set_option maxRecDepth 8000
theorem row_check :
    (List.range 256).all (fun m => [true,false].all fun o =>
      [true,false].all fun d => ([0,1,2,3] : List (Fin 4)).all fun i =>
        load (emitted m o d i) == 2 &&
        |signal (emitted m o d i)| == (if activeAt m o d then 2 else 0)) = true := by
  decide +kernel

theorem parity_transfer {m : ℕ} (h : m < 256) (o d : Bool) (i : Fin 4) :
    load (emitted m o d i) = 2 ∧
    |signal (emitted m o d i)| = (if activeAt m o d then 2 else 0) := by
  have a := List.all_eq_true.mp row_check m (List.mem_range.mpr h)
  have b := List.all_eq_true.mp a o (by cases o <;> simp)
  have c := List.all_eq_true.mp b d (by cases d <;> simp)
  simpa only [Bool.and_eq_true, beq_iff_eq] using
    List.all_eq_true.mp c i (by fin_cases i <;> decide)

theorem flip_check :
    (189 ||| 219 : ℕ) = 255 ∧
    (List.range 256).all (fun m => (List.range 8).all fun i =>
      decide ((m ^^^ 2^i) < 256) && flags m != flags (m ^^^ 2^i)) = true := by
  decide +kernel

theorem one_bit {m i : ℕ} (h : m < 256) (hi : i < 8) (k : Fin 4) :
    ∃ d, |signal (emitted m true d k)| ≠ |signal (emitted (m ^^^ 2^i) true d k)| := by
  have a := List.all_eq_true.mp flip_check.2 m (List.mem_range.mpr h)
  have b := List.all_eq_true.mp a i (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at b
  by_cases e : (flags m).1 = (flags (m ^^^ 2^i)).1
  · refine ⟨true, ?_⟩
    have ne : (flags m).2 ≠ (flags (m ^^^ 2^i)).2 := fun eq => b.2 (Prod.ext e eq)
    rw [(parity_transfer h true true k).2, (parity_transfer b.1 true true k).2]
    simp only [activeAt, if_true]
    revert ne
    cases (flags m).2 <;> cases (flags (m ^^^ 2^i)).2 <;> decide
  · refine ⟨false, ?_⟩
    rw [(parity_transfer h true false k).2, (parity_transfer b.1 true false k).2]
    simp only [activeAt, if_true, Bool.false_eq_true, if_false]
    revert e
    cases (flags m).1 <;> cases (flags (m ^^^ 2^i)).1 <;> decide

def branch (p q : Bool) := (List.range 256).filter fun m => flags m == (p,q)
def counts (p q : Bool) :=
  let ms := branch p q
  (ms.length, (ms.map (bank false)).eraseDups.length, (ms.map (bank true)).eraseDups.length,
   (ms.map fun m => (bank false m, bank true m)).eraseDups.length)

theorem branches :
    counts false true = (64,8,8,64) ∧ counts true false = (64,8,8,64) ∧
    counts true true = (64,1,16,16) ∧ counts false false = (64,16,1,16) := by
  decide +kernel


/-- Each cubic term needs two adjacent occupied sites. -/
theorem no_bond (f : ℤ → Q4) (h : ∀ x, f x = 0 ∨ f (x+1) = 0)
    (x : ℤ) (i : Fin 4) : countRow f x i = (0,0) := by
  have kill (u v : Q4) (z : u = 0 ∨ v = 0) (o : Bool) : pairSum u v o i = (0,0) := by
    rcases z with h | h <;> subst_vars <;> cases o <;> fin_cases i <;>
      simp [pairSum,terms,signal,load]
  have a := h (x-1)
  have b := h (x-2)
  have c := h (x+1)
  rw [show x-1+1=x by omega] at a
  rw [show x-2+1=x-1 by omega] at b
  rw [show x+1+1=x+2 by omega] at c
  rw [countRow, kill _ _ a, kill _ _ (h x).symm, kill _ _ b, kill _ _ c.symm]
  simp

theorem split_dark (f : ℤ → Q4) (h : ∀ x, x ≠ -1 → x ≠ 2 → f x = 0)
    (x : ℤ) (i : Fin 4) : countRow f x i = (0,0) := by
  apply no_bond f _ x i
  intro y
  by_cases a : y = -1 ∨ y = 2
  · right; apply h <;> omega
  · left; apply h <;> omega

/-- The separated pair has no occupied bond. Otherwise encode the ordered
two adjacent sites of the output in the same low-bit-first convention. -/
def signs (xs : List ℤ) : ℕ :=
  xs.foldr (fun s n => (if s < 0 then 1 else 0) + 2*n) 0

def nextMask (m : ℕ) :=
  signs ((if (flags m).1 then site m true false else site m false false) ++
         (if (flags m).2 then site m true true else site m false true))

def split (m : ℕ) := flags m == (true,true)
def delayed (m : ℕ) := flags m == (false,false) && split (nextMask m)

theorem sharp :
    34 ^^^ (35 : ℕ) = 1 ∧ 35 ^^^ (59 : ℕ) = 24 ∧
    split 34 = true ∧ delayed 35 = true ∧ delayed 59 = true ∧
    bank true 34 ≠ bank true 35 ∧ bank true 35 = bank true 59 ∧
    bank false 35 ≠ bank false 59 ∧
    bank true (nextMask 35) = bank true (nextMask 59) ∧
    bank false (nextMask 35) = bank false (nextMask 59) := by decide +kernel

def edges := (List.range 256).flatMap fun m =>
  ((List.range 8).filter fun i => !(m.testBit i)).map fun i => (m, m ^^^ 2^i)

theorem early_mergers :
    edges.length = 1024 ∧
    (edges.filter (fun e => (split e.1 && delayed e.2) ||
      (split e.2 && delayed e.1))).length = 128 := by decide +kernel

end
end Genesis.TransferLaws
