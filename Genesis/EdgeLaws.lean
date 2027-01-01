import Genesis.PlaneLaws

-- Released under MIT + No Capture License (MITNC-1.1) as described in the file LICENSE.

/-! Support of absolute-amplitude discrepancies relative to the exact
X0 strobe amplitude. Arbitrary signs are allowed, including sign defects
outside the box. No lower bound on the size of a discrepancy. -/
namespace Genesis.EdgeLaws
open Genesis.FabricLaws Genesis.PlaneLaws Genesis.SquareLaws Genesis.Core.Substrate
noncomputable section

def unary (x : ℝ) := clip (8*x/(16/11+8*|x|))
def receive (l p x q r : ℝ) :=
  clip (cubic l p x q r /
      (16/11+4*|x|^3+2*|p|^2*|x|+2*|x| *|q|^2+
       8*|l| *|p| *|q|+8*|p| *|q| *|r|+8*|l| *|x| *|r|))

theorem clipped {a : ℝ} (ha : 0 < a) (x : ℝ) :
    |clip x| = a ↔ |x| = a + 1/2^20 := by
  unfold clip shrinkTau
  split_ifs <;> rw [abs_eq (by linarith : 0 ≤ a),abs_eq (by linarith : 0 ≤ a+1/2^20)] <;>
    constructor <;> intro h <;> rcases h with h | h <;> first | left; linarith | right; linarith

theorem unary_iff {a b : ℝ} (h : Ready a b) (x : ℝ) : |unary x| = b ↔ |x| = a := by
  obtain ⟨ha,hb,g,_⟩ := h
  rw [unary,clipped hb,abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<8),
    abs_of_pos (by positivity : 0 < 16/11+8*|x|)]
  unfold G at g
  rw [show b+1/2^20 = 8*a/(16/11+8*a) by linarith,
      div_eq_div_iff (by positivity) (by positivity)]
  constructor
  · intro e; nlinarith
  · intro e; rw [e]

theorem reflect_row (l p x q r : ℝ) : receive l p x q r = receive r q x p l := by
  unfold receive cubic
  congr 2 <;> ring

theorem signed_form {b z : ℝ} (h : |z| = b) : ∃ s, z = signed s b := by
  rcases (abs_eq (show 0 ≤ b by rw [← h]; positivity)).mp h with e|e
  · exact ⟨false,e⟩
  · exact ⟨true,e⟩

theorem extreme {b p x q r : ℝ} (hb : 0 < b)
    (hp : |p| = b) (hx : |x| = b) (hq : |q| = b) (hr : |r| = b) (u : ℝ) :
    |cubic u p x q r| = 16*b^3 ∨ |cubic u p x q r| = 16*b^2*|u| := by
  obtain ⟨s,rfl⟩ := signed_form hp
  obtain ⟨t,rfl⟩ := signed_form hx
  obtain ⟨v,rfl⟩ := signed_form hq
  obtain ⟨w,rfl⟩ := signed_form hr
  have h (l : ℝ) :
      |cubic l (signed s b) (signed t b) (signed v b) (signed w b)| = 16*b^3 ∨
      |cubic l (signed s b) (signed t b) (signed v b) (signed w b)| = 16*b^2*|l| := by
    have a : ∀ y : ℝ, |16*b^2*y| = 16*b^2*|y| := by
      intro y; rw [abs_mul,abs_of_pos (by positivity : 0 < 16*b^2)]
    cases s <;> cases t <;> cases v <;> cases w <;> simp only [signed,if_true,if_false,
      Bool.false_eq_true,cubic] <;>
      first | left; rw [abs_eq (by positivity)]; first | left; ring1 | right; ring1
            | right; rw [← a]; first | congr 1; ring1 | rw [← abs_neg (16*b^2*l)]; congr 1; ring1
  exact h u

theorem row_iff {a b p x q r : ℝ} (h : Ready a b)
    (hp : |p| = b) (hx : |x| = b) (hq : |q| = b) (hr : |r| = b) (u : ℝ) :
    |receive u p x q r| = a ↔ |u| = b := by
  obtain ⟨ha,hb,_,e⟩ := h
  unfold H at e
  rw [receive,clipped ha,abs_div,hp,hx,hq,hr,
      show 16/11+4*b^3+2*b^2*b+2*b*b^2+8*|u| *b*b+8*b*b*b+8*|u| *b*b =
        16/11+16*b^3+16*b^2*|u| by ring,
      abs_of_pos (by positivity : 0 < 16/11+16*b^3+16*b^2*|u|),
      show a+1/2^20=16*b^3/(16/11+32*b^3) by linarith,
      div_eq_div_iff (by positivity) (by positivity)]
  rcases extreme hb hp hx hq hr u with f|f <;> rw [f] <;> constructor
  · intro g
    apply mul_left_cancel₀ (show (256:ℝ)*b^5 ≠ 0 by positivity)
    linarith
  · intro g; rw [g]; ring
  · intro g
    apply mul_left_cancel₀ (show (16:ℝ)*b^2*(16/11+16*b^3) ≠ 0 by positivity)
    linarith
  · intro g; rw [g]; ring

def line (f : ℤ → ℝ) (i : ℤ) :=
  receive (unary (f (i-2))) (unary (f (i-1))) (unary (f i))
          (unary (f (i+1))) (unary (f (i+2)))

theorem rightmost {a b : ℝ} (h : Ready a b) (f : ℤ → ℝ) (x : ℤ)
    (e : ∀ j, x < j → |f j| = a) : |line f (x+2)| = a ↔ |f x| = a := by
  have p (j : ℤ) (g : x < j) := (unary_iff h (f j)).mpr (e j g)
  rw [line,row_iff h (p _ (by omega)) (p _ (by omega)) (p _ (by omega)) (p _ (by omega)),
    unary_iff h,show x+2-2=x by omega]

theorem leftmost {a b : ℝ} (h : Ready a b) (f : ℤ → ℝ) (x : ℤ)
    (e : ∀ j, j < x → |f j| = a) : |line f (x-2)| = a ↔ |f x| = a := by
  have p (j : ℤ) (g : j < x) := (unary_iff h (f j)).mpr (e j g)
  rw [line,reflect_row,row_iff h (p _ (by omega)) (p _ (by omega)) (p _ (by omega)) (p _ (by omega)),
    unary_iff h,show x-2+2=x by omega]

def axis (z : Sheet) : Sheet := fun x y => line (fun i => z i y) x
def tr (z : Sheet) : Sheet := fun i j => z j i
def full (z : Sheet) := tr (axis (tr (axis z)))

structure Box (a : ℝ) (z : Sheet) (l r d u : ℤ) : Prop where
  inside : ∀ i j, |z i j| ≠ a → l ≤ i ∧ i ≤ r ∧ d ≤ j ∧ j ≤ u
  left : ∃ j, |z l j| ≠ a
  right : ∃ j, |z r j| ≠ a
  bottom : ∃ i, |z i d| ≠ a
  top : ∃ i, |z i u| ≠ a

theorem turn {a : ℝ} {z : Sheet} {l r d u : ℤ} (p : Box a z l r d u) :
    Box a (tr z) d u l r := by
  refine ⟨?_,p.bottom,p.top,p.left,p.right⟩
  intro i j e
  have := p.inside j i e
  omega

theorem expand {a b : ℝ} (h : Ready a b) {z : Sheet} {l r d u : ℤ} (p : Box a z l r d u) :
    Box a (axis z) (l-2) (r+2) d u := by
  have active (y : ℤ) (live : ∃ i, |z i y| ≠ a) : ∃ i, |axis z i y| ≠ a := by
    obtain ⟨i,e,m⟩ := Int.exists_least_of_bdd (P:=fun x => |z x y| ≠ a)
      ⟨l,fun x v => (p.inside x y v).1⟩ live
    refine ⟨i-2,fun bad => e ((leftmost h (fun j => z j y) i ?_).mp bad)⟩
    intro j hj
    by_contra c
    exact (not_le.mpr hj) (m j c)
  refine ⟨?_,?_,?_,active d p.bottom,active u p.top⟩
  · intro i j e
    by_contra c
    have ok (x : ℤ) (g : i-2 ≤ x) (k : x ≤ i+2) : |unary (z x j)| = b := by
      apply (unary_iff h _).mpr
      by_contra v
      have := p.inside x j v
      omega
    apply e
    exact (row_iff h (ok (i-1) (by omega) (by omega)) (ok i (by omega) (by omega))
      (ok (i+1) (by omega) (by omega)) (ok (i+2) (by omega) (by omega))
      (unary (z (i-2) j))).mpr (ok (i-2) (by omega) (by omega))
  · obtain ⟨j,e⟩ := p.left
    refine ⟨j, fun bad => e ((leftmost h (fun x => z x j) l ?_).mp bad)⟩
    intro x hx
    by_contra c
    exact (not_le.mpr hx) (p.inside x j c).1
  · obtain ⟨j,e⟩ := p.right
    refine ⟨j, fun bad => e ((rightmost h (fun x => z x j) r ?_).mp bad)⟩
    intro x hx
    by_contra c
    exact (not_le.mpr hx) (p.inside x j c).2.1

theorem generation {a b : ℝ} (h : Ready a b) {z : Sheet} {l r d u : ℤ} (p : Box a z l r d u) :
    Box a (full z) (l-2) (r+2) (d-2) (u+2) :=
  turn (expand h (turn (expand h p)))

theorem four_ticks (q : Four) : (update^[4] q).1 = full q.1 := by
  have v (z : Sheet) : verticalReal (relay z) = tr (axis (tr z)) := by
    funext i j; rfl
  have u (z : Sheet) : horizontalReal (relay z) = axis z := by
    funext i j; rfl
  change verticalReal (relay (horizontalReal (relay q.1))) = _
  rw [v,u]
  rfl

theorem strobe_box {a b : ℝ} (h : Ready a b) (q : Four) {l r d u : ℤ}
    (p : Box a q.1 l r d u) (n : ℕ) :
    Box a (update^[4*n] q).1 (l-2*n) (r+2*n) (d-2*n) (u+2*n) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [Nat.mul_succ,Nat.add_comm (4*n) 4,Function.iterate_add_apply,four_ticks]
    rw [show l-2*((n+1:ℕ):ℤ)=l-2*n-2 by omega,show r+2*((n+1:ℕ):ℤ)=r+2*n+2 by omega,
        show d-2*((n+1:ℕ):ℤ)=d-2*n-2 by omega,show u+2*((n+1:ℕ):ℤ)=u+2*n+2 by omega]
    exact generation h ih

theorem no_return {a b : ℝ} (h : Ready a b) (q : Four) {l r d u : ℤ}
    (p : Box a q.1 l r d u) (n : ℕ) (hn : 0 < n) (x y : ℤ) :
    ¬∀ i j, |(update^[4*n] q).1 i j| = |q.1 (i-x) (j-y)| := by
  intro back
  have z := strobe_box h q p n
  obtain ⟨i,ei⟩ := z.left
  obtain ⟨j,ej⟩ := z.right
  rw [back] at ei ej
  have a1 := p.inside _ _ ei
  have a2 := p.inside _ _ ej
  omega

theorem finite_no_return {a b : ℝ} (h : Ready a b) (q : Four)
    (live : ∃ i j, |q.1 i j| ≠ a)
    (finite : Set.Finite {p : ℤ × ℤ | |q.1 p.1 p.2| ≠ a})
    (n : ℕ) (hn : 0 < n) (x y : ℤ) :
    ¬∀ i j, |(update^[4*n] q).1 i j| = |q.1 (i-x) (j-y)| := by
  classical
  let s := finite.toFinset
  have mem (i j : ℤ) : (i,j) ∈ s ↔ |q.1 i j| ≠ a := finite.mem_toFinset
  have ne : s.Nonempty := by
    obtain ⟨i,j,e⟩ := live
    exact ⟨(i,j),(mem i j).mpr e⟩
  have a1 := ne.image Prod.fst
  have a2 := ne.image Prod.snd
  apply no_return h q (l:=(s.image Prod.fst).min' a1) (r:=(s.image Prod.fst).max' a1)
    (d:=(s.image Prod.snd).min' a2) (u:=(s.image Prod.snd).max' a2) _ n hn x y
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i j e
    have t := (mem i j).mpr e
    have u := Finset.mem_image_of_mem Prod.fst t
    have v := Finset.mem_image_of_mem Prod.snd t
    exact ⟨Finset.min'_le _ _ u,Finset.le_max' _ _ u,Finset.min'_le _ _ v,Finset.le_max' _ _ v⟩
  · obtain ⟨⟨i,j⟩,e,k⟩ := Finset.mem_image.mp (Finset.min'_mem _ a1)
    rw [← k]; exact ⟨j,(mem i j).mp e⟩
  · obtain ⟨⟨i,j⟩,e,k⟩ := Finset.mem_image.mp (Finset.max'_mem _ a1)
    rw [← k]; exact ⟨j,(mem i j).mp e⟩
  · obtain ⟨⟨i,j⟩,e,k⟩ := Finset.mem_image.mp (Finset.min'_mem _ a2)
    rw [← k]; exact ⟨i,(mem i j).mp e⟩
  · obtain ⟨⟨i,j⟩,e,k⟩ := Finset.mem_image.mp (Finset.max'_mem _ a2)
    rw [← k]; exact ⟨i,(mem i j).mp e⟩

end
end Genesis.EdgeLaws
