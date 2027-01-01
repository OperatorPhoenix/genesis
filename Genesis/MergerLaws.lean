import Genesis.DriftLaws

-- Released under MIT + No Capture License (MITNC-1.1) as described in the file LICENSE.

/-! Equal launch E14 control. Integer matter counts, plus the squared
emission history needed by the auxiliary channels, prior to field return.
These statements concern the common-amplitude reduction. -/
namespace Genesis.MergerLaws
open Genesis.DriftLaws
noncomputable section

abbrev Pair := Frame × Frame
def advance (p : Pair) : Pair := (step p.1, step p.2)
def pattern (p : Pair) (x : ℤ) : Q4 :=
  mask p.1.2 (x-p.1.1) + mask p.2.2 (x-p.2.1)

def a : Pair := ((0,3),(5,175))
def b : Pair := ((0,89),(5,108))
def window := (List.range 13).map fun j => (j:ℤ)-3

def free (p : Pair) (x : ℤ) (i : Fin 4) :=
  let z := countRow (pattern p) x i
  let wanted := pattern (advance p) x i
  z.1 == 2 * wanted && (wanted == 0 || z.2 == 2)

def compareAt (x : ℤ) (i : Fin 4) :=
  let u := advance (advance a)
  let v := advance (advance b)
  free a x i && free b x i && free (advance a) x i && free (advance b) x i &&
    countRow (pattern u) x i == countRow (pattern v) x i &&
    ([0,1,2] : List ℕ).all fun t =>
      pattern (advance^[t] a) x i ^ 2 == pattern (advance^[t] b) x i ^ 2

set_option maxHeartbeats 6000000 in
theorem count_certificate :
    window.all (fun x => ([0,1,2,3] : List (Fin 4)).all (compareAt x)) = true ∧
    ([0,1,2] : List ℕ).all (fun t =>
      window.any fun x => ([0,1,2,3] : List (Fin 4)).any fun i =>
        pattern (advance^[t] a) x i != pattern (advance^[t] b) x i) = true := by
  decide +kernel

theorem same_contact {x : ℤ} (hx : x ∈ window) (i : Fin 4) :
    countRow (pattern (advance (advance a))) x i =
      countRow (pattern (advance (advance b))) x i ∧
    ∀ t ∈ ([0,1,2] : List ℕ),
      pattern (advance^[t] a) x i ^ 2 = pattern (advance^[t] b) x i ^ 2 := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp count_certificate.1 x hx) i
    (by fin_cases i <;> decide)
  simp only [compareAt,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at h
  exact ⟨h.1.2,h.2⟩

/-- Every common-amplitude readout of the merged counts and squared
emissions agrees. Additional memory outside these arguments is excluded. -/
theorem common_readout {Y : Type*} (read : ℤ × ℤ → (Fin 3 → ℤ) → Y)
    {x : ℤ} (hx : x ∈ window) (i : Fin 4) :
    read (countRow (pattern (advance (advance a))) x i)
      (fun t => pattern (advance^[t.val] a) x i ^ 2) =
    read (countRow (pattern (advance (advance b))) x i)
      (fun t => pattern (advance^[t.val] b) x i ^ 2) := by
  have h := same_contact hx i
  have e : (fun t : Fin 3 => pattern (advance^[t.val] a) x i ^ 2) =
      (fun t : Fin 3 => pattern (advance^[t.val] b) x i ^ 2) := by
    funext t
    exact h.2 t.val (by fin_cases t <;> decide)
  rw [h.1,e]

end
end Genesis.MergerLaws
