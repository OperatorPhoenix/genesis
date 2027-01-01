import Genesis.FabricLaws

-- Released under MIT + No Capture License (MITNC-1.1) as described in the file LICENSE.

/-! The ordered horizontal-then-vertical fabric reduction on ℤ².
There is no finite boundary and no identification of debris as a particle. -/
namespace Genesis.PlaneLaws
open Genesis.FabricLaws
noncomputable section
abbrev Plane := ℤ → ℤ → Bool
def across (z : Plane) : Plane := fun x y => F (fun i => z i y) x
def along (z : Plane) : Plane := fun x => F (z x)
def step (z : Plane) : Plane := along (across z)
def rect (f g : Field) : Plane := fun x y => f x && g y

theorem product_step (f g : Field) : step (rect f g) = rect (F f) (F g) := by
  have h : across (rect f g) = rect (F f) g := by
    funext x y
    unfold across rect
    cases g y <;> simp [F,localBit]
  rw [step,h]
  funext x y
  unfold along rect
  cases F f x <;> simp [F,localBit]

theorem product_run (f g : Field) (t : ℕ) :
    step^[t] (rect f g) = rect (F^[t] f) (F^[t] g) := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [Function.iterate_succ_apply',ih,product_step]

theorem line_local (f g : Field) (x : ℤ)
    (h : ∀ i, x-2 ≤ i → i ≤ x+2 → f i = g i) : F f x = F g x := by
  unfold F
  rw [h _ (by omega) (by omega),h _ (by omega) (by omega),h _ (by omega) (by omega),
      h _ (by omega) (by omega),h _ (by omega) (by omega)]

theorem locality (u v : Plane) (x y : ℤ) (t : ℕ)
    (h : ∀ i j, x-2*t ≤ i → i ≤ x+2*t → y-2*t ≤ j → j ≤ y+2*t → u i j = v i j) :
    step^[t] u x y = step^[t] v x y := by
  induction t generalizing x y with
  | zero => exact h _ _ (by simp) (by simp) (by simp) (by simp)
  | succ t ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    apply line_local
    intro j hj kj
    apply line_local
    intro i hi ki
    apply ih
    intro a b ha ka hb kb
    apply h <;> omega

/-- Coordinates i,j correspond to x=-1-2i, y=2j. -/
def lift (w : Plane) : Plane := fun x y =>
  if x%2=1 ∧ y%2=0 then w ((-1-x)/2) (y/2) else false
def shiftBit (l c r : Bool) := if l = r then c else l
def sx (w : Plane) : Plane := fun i j => shiftBit (w (i-1) j) (w i j) (w (i+1) j)
def sy (w : Plane) : Plane := fun i j => shiftBit (w i (j-1)) (w i j) (w i (j+1))

theorem horizontal (w : Plane) : across (lift w) = lift (sx w) := by
  funext x y
  by_cases p : x%2=1 ∧ y%2=0
  · have h : ∀ l c r, localBit true r false c false l = shiftBit l c r := by decide
    simp only [across,F,lift,sx,if_pos p,if_pos (show (x-2)%2=1 ∧ y%2=0 by omega),
      if_pos (show (x+2)%2=1 ∧ y%2=0 by omega),if_neg (show ¬((x-1)%2=1 ∧ y%2=0) by omega),
      if_neg (show ¬((x+1)%2=1 ∧ y%2=0) by omega),decide_eq_true p.1,h]
    rw [show (-1-(x-2))/2=(-1-x)/2+1 by omega,show (-1-(x+2))/2=(-1-x)/2-1 by omega]
  · simp only [across,F,lift,localBit,if_neg p,if_neg (show ¬((x-2)%2=1 ∧ y%2=0) by omega),
      if_neg (show ¬((x+2)%2=1 ∧ y%2=0) by omega),if_true]

theorem vertical (w : Plane) : along (lift w) = lift (sy w) := by
  funext x y
  by_cases p : x%2=1 ∧ y%2=0
  · have h : ∀ l c r, localBit false l false c false r = shiftBit l c r := by decide
    simp only [along,F,lift,sy,if_pos p,if_pos (show x%2=1 ∧ (y-2)%2=0 by omega),
      if_pos (show x%2=1 ∧ (y+2)%2=0 by omega),if_neg (show ¬(x%2=1 ∧ (y-1)%2=0) by omega),
      if_neg (show ¬(x%2=1 ∧ (y+1)%2=0) by omega),decide_eq_false (show y%2≠1 by omega),h]
    rw [show (y-2)/2=y/2-1 by omega,show (y+2)/2=y/2+1 by omega]
  · simp only [along,F,lift,localBit,if_neg p,if_neg (show ¬(x%2=1 ∧ (y-2)%2=0) by omega),
      if_neg (show ¬(x%2=1 ∧ (y+2)%2=0) by omega),if_true]

def wake (m : ℤ) : Plane := fun i j =>
  decide ((0 ≤ i ∧ i ≤ m-3 ∧ i ≤ j ∧ j ≤ i+1) ∨
    (i = m-2 ∧ m-3 ≤ j ∧ j ≤ m-2) ∨
    (m-1 ≤ i ∧ i ≤ m ∧ m-1 ≤ j ∧ j ≤ m))

def mid (m : ℤ) : Plane := fun i j => wake m (i-1) j || decide (i=0 ∧ j=0)

theorem shift_spec (l c r : Bool) :
    shiftBit l c r = true ↔ (l = true ∧ r = false) ∨ (l = r ∧ c = true) := by
  cases l <;> cases c <;> cases r <;> decide

set_option maxHeartbeats 1000000
theorem rows (m : ℤ) (h : 5 ≤ m) : sx (wake m) = mid m := by
  funext i j
  apply Bool.eq_iff_iff.mpr
  simp only [sx,shift_spec,mid,wake,Bool.or_eq_true,decide_eq_decide,decide_eq_true_eq,
    decide_eq_false_iff_not]
  omega

theorem columns (m : ℤ) (h : 5 ≤ m) : sy (mid m) = wake (m+1) := by
  funext i j
  apply Bool.eq_iff_iff.mpr
  have mid' (k : ℤ) : mid m i k = decide
      (((0 ≤ i-1 ∧ i-1 ≤ m-3 ∧ i-1 ≤ k ∧ k ≤ i-1+1) ∨
        (i-1 = m-2 ∧ m-3 ≤ k ∧ k ≤ m-2) ∨
        (m-1 ≤ i-1 ∧ i-1 ≤ m ∧ m-1 ≤ k ∧ k ≤ m)) ∨ (i=0 ∧ k=0)) := by
    apply Bool.eq_iff_iff.mpr
    simp only [mid,wake,Bool.or_eq_true,decide_eq_true_eq]
  simp only [sy,shift_spec,mid',wake,decide_eq_decide,decide_eq_true_eq,decide_eq_false_iff_not]
  omega

theorem wake_step (m : ℤ) (h : 5 ≤ m) : step (lift (wake m)) = lift (wake (m+1)) := by
  rw [step,horizontal,vertical,rows m h,columns m h]

theorem wake_forever (m : ℤ) (h : 5 ≤ m) (n : ℕ) :
    step^[n] (lift (wake m)) = lift (wake (m+n)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,wake_step _ (by omega)]
    simp [add_assoc]

/-- A row background differs from the reference background by a uniform
sign. Simultaneous reversal commutes with the relative rule. -/
theorem gauge (s : Bool) (f : Field) : F (fun i => s ^^ f i) = fun i => s ^^ F f i := by
  have c : ∀ s p l a x b r : Bool,
      localBit p (s ^^ l) (s ^^ a) (s ^^ x) (s ^^ b) (s ^^ r) =
        (s ^^ localBit p l a x b r) := by decide +kernel
  funext i
  exact c _ _ _ _ _ _ _

abbrev Sheet := ℤ → ℤ → ℝ
abbrev Four := Sheet × Sheet × Sheet × Sheet
def field (a : ℝ) (z : Plane) : Sheet :=
  fun x y => signed (bg x ^^ (bg y ^^ z x y)) a
def relay (u : Sheet) : Sheet := fun x y => (tick (u x,0)).2 y
def horizontalReal (u : Sheet) : Sheet := fun x y => (tick (0,fun i => u i y)).1 x
def verticalReal (u : Sheet) : Sheet := fun x y => (tick (0,u x)).1 y

/-- The four rails read only the preceding rail on the same tick. -/
def update (q : Four) : Four :=
  (verticalReal q.2.2.2, relay q.1, horizontalReal q.2.1, relay q.2.2.1)

theorem relay_step {a b : ℝ} (h : Ready a b) (z : Plane) :
    relay (field a z) = field b z := by
  funext x y
  change Genesis.SquareLaws.clip (8*signed (bg x ^^ (bg y ^^ z x y)) a /
    (16/11+8*|signed (bg x ^^ (bg y ^^ z x y)) a|)) = _
  rw [abs_signed _ h.1]
  have e (s : Bool) : 8*signed s a = signed s (8*a) := by cases s <;> simp [signed]
  rw [e]
  exact readout _ h.2.1 h.2.2.1

theorem line_step {a b : ℝ} (h : Ready a b) (s : Bool) (f : Field) (i : ℤ) :
    (tick (0,fun j => signed (bg j ^^ (s ^^ f j)) b)).1 i =
      signed (bg i ^^ (s ^^ F f i)) a := by
  have k := congrArg (fun q : State => q.1 i) (step_scene h empty (fun j => s ^^ f j))
  rw [gauge] at k
  exact k

theorem across_step {a b : ℝ} (h : Ready a b) (z : Plane) :
    horizontalReal (field b z) = field a (across z) := by
  funext x y
  exact line_step h (bg y) (fun i => z i y) x

theorem along_step {a b : ℝ} (h : Ready a b) (z : Plane) :
    verticalReal (field b z) = field a (along z) := by
  funext x y
  have s (u v w : Bool) : (u ^^ (v ^^ w)) = (v ^^ (u ^^ w)) := by
    cases u <;> cases v <;> cases w <;> decide
  unfold verticalReal field
  simp only [s (bg x)]
  exact line_step h (bg x) (z x) y

theorem strobe {a b : ℝ} (h : Ready a b) (q : Four) (z : Plane)
    (start : q.1 = field a z) (n : ℕ) :
    (update^[4*n] q).1 = field a (step^[n] z) := by
  induction n with
  | zero => exact start
  | succ n ih =>
    rw [Nat.mul_succ, Nat.add_comm (4*n) 4, Function.iterate_add_apply]
    change verticalReal (relay (horizontalReal (relay (update^[4*n] q).1))) = _
    rw [ih,relay_step h,across_step h,relay_step h,along_step h,Function.iterate_succ_apply']
    rfl

theorem diagonal (n : ℕ) :
    step^[n] (rect (pair (-32)) (pair 27)) =
      rect (pair (-32+2*n)) (pair (27-2*n)) := by
  rw [product_run,flight _ (by decide),flight_left _ (by decide)]

end
end Genesis.PlaneLaws
