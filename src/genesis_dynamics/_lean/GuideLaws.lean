import Genesis.PlaneLaws

-- Released under MIT + No Capture License (MITNC-1.1) as described in the file LICENSE.

/-! Infinite stationary guide in the scaled parity sector. The finite
encounter and the role census are separate from these solutions. -/
namespace Genesis.GuideLaws
open Genesis.FabricLaws Genesis.PlaneLaws
noncomputable section

def track : Plane := fun i j => decide (i ≤ j ∧ j ≤ i+1)
def guide := lift track

theorem physical (x y : ℤ) :
    guide x y = decide (x%2=1 ∧ (x+y = -1 ∨ x+y = 1)) := by
  unfold guide lift track
  split
  · rw [decide_eq_decide]; omega
  · symm; apply decide_eq_false; omega

theorem still : sy (sx track) = track := by
  have bit (l c r : Bool) : shiftBit l c r = true ↔
      (l = true ∧ r = false) ∨ (l = r ∧ c = true) := shift_spec _ _ _
  have a : sx track = fun i j => track (i-1) j := by
    funext i j
    apply Bool.eq_iff_iff.mpr
    simp only [sx,bit,track,decide_eq_true_eq,decide_eq_false_iff_not,decide_eq_decide]
    omega
  rw [a]
  funext i j
  apply Bool.eq_iff_iff.mpr
  simp only [sy,bit,track,decide_eq_true_eq,decide_eq_false_iff_not,decide_eq_decide]
  omega

theorem stationary (n : ℕ) : step^[n] guide = guide := by
  apply Function.iterate_fixed
  rw [guide,step,horizontal,vertical,still]

inductive Kind where
  | minus | plus | three | five

def shape : Kind → List (ℤ × ℤ)
  | .minus => [(0,-1)]
  | .plus => [(0,2)]
  | .three => [(0,-4),(0,-3),(-1,-4)]
  | .five => [(0,-4),(0,-3),(-1,-4),(-1,-3),(-1,-2)]

def wave (k : Kind) (t : ℤ) : Plane := fun i j =>
  track i j ^^ (shape k).contains (i-t,j-t)

theorem outside (k : Kind) {i j : ℤ}
    (h : ¬(-1 ≤ i ∧ i ≤ 0 ∧ -4 ≤ j ∧ j ≤ 2)) : wave k 0 i j = track i j := by
  have q : (i,j) ∉ shape k := by
    cases k <;> simp [shape] <;> omega
  simp [wave,q]

def check (k : Kind) : Bool :=
  (List.range 4).all fun i => (List.range 9).all fun j =>
    sy (sx (wave k 0)) (i-2:ℤ) (j-5:ℤ) == wave k 1 (i-2:ℤ) (j-5:ℤ)

theorem finite_cells (k : Kind) : check k = true := by cases k <;> decide +kernel

theorem first (k : Kind) : sy (sx (wave k 0)) = wave k 1 := by
  funext i j
  by_cases h : -2 ≤ i ∧ i ≤ 1 ∧ -5 ≤ j ∧ j ≤ 3
  · have a := List.all_eq_true.mp (finite_cells k) (i+2).toNat (List.mem_range.mpr (by omega))
    have b := List.all_eq_true.mp a (j+5).toNat (List.mem_range.mpr (by omega))
    rw [show ((i+2).toNat:ℤ)-2=i by omega,show ((j+5).toNat:ℤ)-5=j by omega] at b
    exact beq_iff_eq.mp b
  have a (y : ℤ) (p : j-1 ≤ y) (q : y ≤ j+1) :
      sx (wave k 0) i y = sx track i y := by
    rw [sx,outside _ (by omega),outside _ (by omega),outside _ (by omega)]
    rfl
  have e : wave k 1 i j = wave k 0 (i-1) (j-1) := by
    simp only [wave,sub_zero]
    rw [show track (i-1) (j-1) = track i j by rw [track,track,decide_eq_decide]; omega]
  rw [sy,a _ (by omega) (by omega),a _ (by omega) (by omega),a _ (by omega) (by omega),
    e,outside _ (by omega)]
  change sy (sx track) i j = _
  rw [still,track,track,decide_eq_decide]
  omega

theorem translated (k : Kind) (t i j : ℤ) :
    wave k t i j = wave k 0 (i-t) (j-t) := by
  simp only [wave,sub_zero]
  rw [show track (i-t) (j-t) = track i j by rw [track,track,decide_eq_decide]; omega]

theorem advance (k : Kind) (t : ℤ) :
    step (lift (wave k t)) = lift (wave k (t+1)) := by
  rw [step,horizontal,vertical]
  congr 1
  funext i j
  have a (y : ℤ) : sx (wave k t) i y = sx (wave k 0) (i-t) (y-t) := by
    rw [sx,translated k t,translated k t,translated k t,
      show i-1-t=i-t-1 by omega,show i+1-t=i-t+1 by omega]
    rfl
  rw [sy,a,a,a,show j-1-t=j-t-1 by omega,show j+1-t=j-t+1 by omega]
  change sy (sx (wave k 0)) (i-t) (j-t) = _
  rw [first,translated k 1,translated k (t+1),
      show i-t-1=i-(t+1) by omega,show j-t-1=j-(t+1) by omega]

theorem propagate (k : Kind) (t : ℤ) (n : ℕ) :
    step^[n] (lift (wave k t)) = lift (wave k (t+n)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,advance]
    simp [add_assoc]

theorem bare (x y : ℤ) (hx : x%2=1) (hy : y%2=0) (n : ℕ) :
    step^[n+1] (rect (single x) (single y)) =
      rect (pair (x-2-2*n)) (pair (y+2*n)) := by
  have h : rev (single (3-x)) = single x := by
    funext i
    simp only [rev,single,decide_eq_decide]
    omega
  have g : F (single x) = pair (x-2) := by
    rw [← h,reflect,expand _ (by omega),rev_pair,show 1-(3-x) = x-2 by omega]
  rw [product_run,Function.iterate_succ_apply,Function.iterate_succ_apply,g,expand _ hy,
    flight_left _ (by omega),flight _ hy]

def mark (x y : ℤ) : Plane := fun i j => guide i j ^^ decide (i=x ∧ j=y)

theorem mark_eq (x y : ℤ) (hx : x%2=1) (h : x+y = -3 ∨ x+y = 3) :
    mark x y = lift (wave (if x+y = -3 then .minus else .plus) ((-1-x)/2)) := by
  funext i j
  unfold mark guide lift
  split
  · unfold wave
    rcases h with h | h
    · rw [if_pos h]
      congr 1
      apply Bool.eq_iff_iff.mpr
      simp [shape]
      omega
    · rw [if_neg (by omega)]
      congr 1
      apply Bool.eq_iff_iff.mpr
      simp [shape]
      omega
  · simp [show ¬(i=x ∧ j=y) by omega]

theorem guided (x y : ℤ) (hx : x%2=1) (h : x+y = -3 ∨ x+y = 3) (n : ℕ) :
    step^[n] (mark x y) = mark (x-2*n) (y+2*n) := by
  rw [mark_eq x y hx h,propagate,mark_eq _ _ (by omega) (by omega),
    show x-2*n+(y+2*n)=x+y by omega,
    show (-1-(x-2*n))/2=(-1-x)/2+n by omega]

end
end Genesis.GuideLaws
