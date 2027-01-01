import Genesis.MovingSquareLaws
import Genesis.Core.Substrate

-- Released under MIT + No Capture License (MITNC-1.1) as described in the file LICENSE.

/-! GENESIS. Spatial symmetries, moving frames and compass observations. -/
namespace Genesis.SquareFrameLaws
open Genesis.Core.Substrate
open Genesis.SquareLaws
open Genesis.MovingSquareLaws
noncomputable section
variable {n : ℕ}

def diagonal (t : Tap) : Tap := ⟨t.dx,t.dy,t.yChannel⟩
def mirror (t : Tap) : Tap := ⟨t.dy,-t.dx,t.yChannel⟩

set_option maxHeartbeats 4000000 in
lemma diagonal_row (f : Tap → ℝ) : row (f ∘ diagonal) = row f := by
  apply congrArg readout
  simp only [wiring, totals, contrib, Function.comp_apply, diagonal,
    ↓reduceIte, Bool.false_eq_true, mul_assoc, mul_left_comm, mul_comm]
  simp only [Prod.mk.injEq]
  constructor <;> abel

set_option maxHeartbeats 4000000 in
lemma mirror_row (f : Tap → ℝ) : row (f ∘ mirror) = row f := by
  apply congrArg readout
  simp only [wiring, totals, contrib, Function.comp_apply, mirror,neg_neg,neg_zero,
    ↓reduceIte, Bool.false_eq_true, mul_assoc, mul_left_comm, mul_comm]
  simp only [Prod.mk.injEq]
  constructor <;> abel

def D (z : Board n) : Board n := fun i j => z j i
def M (z : Board n) : Board n := fun i j => z i (-j)
theorem diagonal_equiv : Function.Commute (evolve (n:=n)) D := by
  intro z
  funext i j
  have h (ch) : inputs (D z) i j ch = inputs z j i ch ∘ diagonal := rfl
  simp only [evolve,D,h,diagonal_row]

theorem mirror_equiv : Function.Commute (evolve (n:=n)) M := by
  intro z
  funext i j
  have h (ch) : inputs (M z) i j ch = inputs z i (-j) ch ∘ mirror := by
    funext t
    simp [inputs,M,mirror,add_comm]
  simp only [evolve,M,h,mirror_row]

/-- An arbitrary symmetry word, including all four headings by reflecting
the column coordinate and interchanging axes. -/
inductive Isometry : (Board n → Board n) → Prop
  | ident : Isometry id
  | swap {R} : Isometry R → Isometry (D ∘ R)
  | flip {R} : Isometry R → Isometry (M ∘ R)
  | translate {R} (d : ZMod n) : Isometry R → Isometry (slide d ∘ R)

theorem isometry_equiv {R : Board n → Board n} (h : Isometry R) :
    Function.Commute evolve R := by
  induction h with
  | ident => exact fun _ => rfl
  | swap _ ih => exact diagonal_equiv.comp_right ih
  | flip _ ih => exact mirror_equiv.comp_right ih
  | translate d _ ih => exact (show Function.Commute evolve (slide d) from slide_equivariant d).comp_right ih

theorem headings (hn : 7 ≤ n) {R : Board n → Board n} (h : Isometry R)
    (m : Bool) {a : ℝ} (ha : Fixed a) (t : ℕ) :
    evolve^[t] (R (init n m a)) = R ((transport m)^[t] (init n m a)) := by
  rw [← solution hn m ha]
  exact Eq.symm (Genesis.Core.Substrate.project_ticks R
    evolve evolve (Function.Commute.symm (isometry_equiv h)) _ _)

def det (p q : Cell) := p.1*q.2-p.2*q.1
def dot (p q : Cell) := p.1*q.1+p.2*q.2
/-- Unit of angle is one eighth turn. Reject zero and antipodal edges.
Only the discrete compass alphabet is being measured. -/
def arc (p q : Cell) (k : ℤ) : Prop :=
  (k = 0 ∧ det p q = 0 ∧ 0 < dot p q) ∨
  (k = 1 ∧ 0 < det p q ∧ dot p q = det p q) ∨
  (k = 2 ∧ 0 < det p q ∧ dot p q = 0) ∨
  (k = 3 ∧ 0 < det p q ∧ dot p q = -det p q) ∨
  (k = -1 ∧ det p q < 0 ∧ dot p q = -det p q) ∨
  (k = -2 ∧ det p q < 0 ∧ dot p q = 0) ∨
  (k = -3 ∧ det p q < 0 ∧ dot p q = det p q)

theorem valid {p q : Cell} {k : ℤ} (h : arc p q k) :
    p ≠ 0 ∧ q ≠ 0 ∧ (det p q ≠ 0 ∨ 0 < dot p q) := by
  have g : det p q ≠ 0 ∨ 0 < dot p q := by unfold arc at h; grind
  refine ⟨?_,?_,g⟩ <;> intro e <;> simp [e,det,dot] at g

theorem unique {p q : Cell} {k l : ℤ} (h : arc p q k) (g : arc p q l) : k = l := by
  unfold arc at *
  grind

theorem reverse_arc {p q : Cell} {k : ℤ} (h : arc p q k) : arc q p (-k) := by
  unfold arc at *
  rw [show det q p = -det p q by unfold det; ring,
      show dot q p = dot p q by unfold dot; ring]
  grind

theorem rotate_arc {p q : Cell} {k : ℤ} (h : arc p q k) (t : ℕ) :
    arc (J^[t] p) (J^[t] q) k := by
  induction t with
  | zero => exact h
  | succ t ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    have d (x y : Cell) : det (J x) (J y) = det x y := by unfold det J; dsimp; ring
    have e (x y : Cell) : dot (J x) (J y) = dot x y := by unfold dot J; dsimp; ring
    simpa only [arc,d,e] using (show arc (J^[t] p) (J^[t] q) k from ih)

def winds (p q r s : Cell) (w : ℤ) :=
  ∃ i j k l, arc p q i ∧ arc q r j ∧ arc r s k ∧ arc s p l ∧ i+j+k+l = 8*w

theorem reverse_winding {p q r s : Cell} {w : ℤ} (h : winds p q r s w) :
    winds p s r q (-w) := by
  obtain ⟨i,j,k,l,a,b,c,d,e⟩ := h
  exact ⟨-l,-k,-j,-i,reverse_arc d,reverse_arc c,reverse_arc b,reverse_arc a,by omega⟩

theorem rotate_winding {p q r s : Cell} {w : ℤ} (h : winds p q r s w) (t : ℕ) :
    winds (J^[t] p) (J^[t] q) (J^[t] r) (J^[t] s) w := by
  obtain ⟨i,j,k,l,a,b,c,d,e⟩ := h
  exact ⟨i,j,k,l,rotate_arc a t,rotate_arc b t,rotate_arc c t,rotate_arc d t,e⟩

lemma init_winding (hn : 7 ≤ n) (m : Bool) {a : ℝ} (ha : 0 < a) :
    winds (init n m a 0 0) (init n m a 0 1) (init n m a 1 1) (init n m a 1 0) 1 := by
  haveI : Fact (1 < n) := ⟨by omega⟩
  have h : 0 < a*a := mul_pos ha ha
  cases m
  · refine ⟨2,2,2,2,?_⟩
    norm_num [arc,init,glyph,pixel,det,dot,h]
  · refine ⟨3,0,3,2,?_⟩
    norm_num [arc,init,glyph,pixel,det,dot,h]

def offset (n : ℕ) (m : Bool) (t : ℕ) : ZMod n := t • (shift m : ZMod n)

theorem tracked (hn : 7 ≤ n) (m : Bool) {a : ℝ} (ha : Fixed a) (t : ℕ) (y x : ZMod n) :
    evolve^[t] (init n m a) y (x+offset n m t) = J^[t] (init n m a y x) := by
  rw [solution hn m ha]
  induction t with
  | zero => simp [offset]
  | succ t ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply' J]
    simp only [transport,offset,add_smul,one_smul,← add_assoc,add_sub_cancel_right]
    exact congrArg J ih

theorem contour (hn : 7 ≤ n) (m : Bool) {a : ℝ} (ha : Fixed a) (t : ℕ) :
    let z := evolve^[t] (init n m a)
    let x := offset n m t
    winds (z 0 x) (z 0 (1+x)) (z 1 (1+x)) (z 1 x) 1 := by
  simpa only [← tracked hn m ha,zero_add] using rotate_winding (init_winding hn m ha.1) t

theorem quarter_clock (p : Cell) (hp : p ≠ 0) :
    dot p (J p) = 0 ∧ det p (J p) > 0 ∧ J^[4] p = p := by
  rcases p with ⟨x,y⟩
  have nz : x ≠ 0 ∨ y ≠ 0 := by simp [Prod.ext_iff] at hp; tauto
  refine ⟨by simp [dot,J]; ring,?_,by simp [Function.iterate_succ_apply,J]⟩
  simp [det,J]
  rcases nz with h|h <;> nlinarith [sq_pos_of_ne_zero h]

end
end Genesis.SquareFrameLaws
