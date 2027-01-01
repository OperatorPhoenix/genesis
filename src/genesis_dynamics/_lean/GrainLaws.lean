import Genesis.SourceLaws

-- Released under MIT + No Capture License (MITNC-1.1) as described in the file LICENSE.

/-! Information from a free power history. The interference test uses
a second frame for the channel powers. A moving one-sided boundary
gives a separate obstruction to coexisting ordered compact runs. -/
noncomputable section
namespace Genesis.GrainLaws
open Genesis.ReferenceLaws Genesis.SourceLaws

abbrev step := W (3/5) (4/5)
theorem local_power (z : State) (i : ℤ) :
    norm2 (step z i)=(z (i-1)).1^2+(z (i+1)).2^2 := by
  simp only [step,W,rotate,norm2]
  ring

theorem interference (a b c d : ℝ) (e : a*c=0) (f : b*d=0)
    (h : (3*a-4*b)*(3*c-4*d)=0) : (a=0 ∧ b=0) ∨ (c=0 ∧ d=0) := by
  rcases mul_eq_zero.mp e with u|u <;> rcases mul_eq_zero.mp f with v|v <;>
    rcases mul_eq_zero.mp h with t|t <;> (first | left; constructor <;> linarith | right; constructor <;> linarith)

def Cut (z : State) := ∃ n : ℤ, ∀ i, n < i → z i=0
def Match (z w : State) := ∀ i, norm2 (z i)=norm2 (w i)
def Rails (z w : State) := ∀ i, (z i).1^2=(w i).1^2 ∧ (z i).2^2=(w i).2^2

theorem resolve (z w : State) (a : Cut z) (b : Cut w)
    (h : Match z w) (k : Match (step z) (step w)) : Rails z w := by
  let S := {i | (z i).1^2≠(w i).1^2}
  obtain ⟨l,hl⟩ := a
  obtain ⟨r,hr⟩ := b
  have bound : BddAbove S := by
    refine ⟨max l r,?_⟩
    intro i hi
    by_contra! e
    apply hi
    rw [hl i (by omega),hr i (by omega)]
  have x (i : ℤ) : (z i).1^2=(w i).1^2 := by
    by_contra e
    have ne : S.Nonempty := ⟨i,e⟩
    have p := Int.csSup_mem ne bound
    have q := k (sSup S+1)
    rw [local_power,local_power,add_sub_cancel_right] at q
    have t := h (sSup S+1+1)
    unfold norm2 at t
    have v : sSup S+1+1 ∈ S := by
      intro m
      apply p
      linarith only [m,q,t]
    exact (show sSup S < sSup S+1+1 by omega).not_ge (le_csSup bound v)
  intro i
  have y := h i
  unfold norm2 at y
  exact ⟨x i,by linarith only [y,x i]⟩

theorem color (z w : State) (a : Rails z w) (b : Rails (step z) (step w)) (i : ℤ) :
    step z i=step w i ∨ step z i= -step w i := by
  let x := (z (i-1)).1
  let y := (z (i+1)).2
  let u := (w (i-1)).1
  let v := (w (i+1)).2
  have e : x^2=u^2 := (a _).1
  have f : y^2=v^2 := (a _).2
  have t : (3/5*x-4/5*y)^2=(3/5*u-4/5*v)^2 := (b i).1
  have p := interference (x-u) (y-v) (x+u) (y+v)
    (by linarith only [e]) (by linarith only [f]) (by linarith only [t])
  unfold x y u v at p
  rcases p with p|p
  · left; ext <;> simp [step,W,rotate] <;> linarith
  · right; ext <;> simp [step,W,rotate] <;> linarith

variable (z : ℕ → State) (e : ∀ t, z (t+1)=step (z t))
def Wall (t : ℕ) (r : ℤ) := ∀ n, t ≤ n → ∀ i, r < i → z n i=0
include e

theorem edge (t : ℕ) (r : ℤ) (h : Wall z t r) :
    (z t r).1=0 ∧ Wall z (t+1) (r-1) ∧
    (z (t+1) (r-1)).2=5/3*(z t r).2 := by
  have a (n : ℕ) (p : t ≤ n) : (z n r).1=0 := by
    have m := congrArg Prod.fst (h (n+1) (by omega) (r+1) (by omega))
    simp [e,step,W,rotate,h n p (r+1+1) (by omega)] at m
    linarith
  have b : Wall z (t+1) (r-1) := by
    intro n hn i hi
    by_cases k : r < i
    · exact h n (by omega) i k
    have f : i=r := by omega
    subst i
    obtain _|n := n
    · omega
    have m := a (n+1) (by omega)
    rw [e] at m ⊢
    simp [step,W,rotate,h n (by omega) (r+1) (by omega)] at m
    ext <;> simp [step,W,rotate,h n (by omega) (r+1) (by omega)] <;> linarith
  have c := congrArg Prod.fst (b (t+2) (by omega) r (by omega))
  rw [e (t+1)] at c
  simp [step,W,rotate,h (t+1) (by omega) (r+1) (by omega)] at c
  refine ⟨a t le_rfl,b,?_⟩
  rw [e t] at c ⊢
  simp [step,W,rotate] at c ⊢
  linarith

theorem escape (M : ℝ) (h : ∀ n j, |(z n j).2| ≤ M)
    (t : ℕ) (j : ℤ) (a : z t j≠0) (b : ℤ) :
    ∃ n i, t ≤ n ∧ b < i ∧ z n i≠0 := by
  by_contra! k
  let S := {i | ∃ n, t ≤ n ∧ z n i≠0}
  have ne : S.Nonempty := ⟨j,t,le_rfl,a⟩
  have bound : BddAbove S := by
    refine ⟨b,?_⟩
    rintro _ ⟨n,l,v⟩
    exact le_of_not_gt fun p => v (k n _ l p)
  obtain ⟨n,u,v⟩ := Int.csSup_mem ne bound
  have w : Wall z n (sSup S) := by
    intro m p i q
    by_contra r
    exact q.not_ge (le_csSup bound ⟨m,u.trans p,r⟩)
  have pos : 0 < |(z n (sSup S)).2| := by
    apply abs_pos.mpr
    intro g
    exact v (Prod.ext (edge z e n _ w).1 g)
  have f (l : ℕ) : Wall z (n+l) (sSup S-l) ∧
      |(z (n+l) (sSup S-l)).2|=(5/3:ℝ)^l*|(z n (sSup S)).2| := by
    induction l with
    | zero => simpa using w
    | succ l ih =>
      obtain ⟨_,p,q⟩ := edge z e _ _ ih.1
      rw [Nat.cast_succ,← sub_sub,← Nat.add_assoc]
      refine ⟨p,?_⟩
      rw [q,abs_mul,ih.2,pow_succ,abs_of_pos (by norm_num : (0:ℝ)<5/3)]
      ring
  obtain ⟨l,p⟩ := pow_unbounded_of_one_lt (M/|(z n (sSup S)).2|) (by norm_num : (1:ℝ)<5/3)
  rw [div_lt_iff₀ pos,← (f l).2] at p
  exact p.not_ge (h _ _)

def mirror (v : State) : State := fun i => ((v (-i)).2,-(v (-i)).1)

theorem escape_left (M : ℝ) (h : ∀ n j, |(z n j).1| ≤ M)
    (t : ℕ) (j : ℤ) (a : z t j≠0) (b : ℤ) :
    ∃ n i, t ≤ n ∧ i < b ∧ z n i≠0 := by
  have f (n : ℕ) : mirror (z (n+1))=step (mirror (z n)) := by
    rw [e]
    ext i <;> simp only [mirror,step,W,rotate,show -(i-1)= -i+1 by omega,
      show -(i+1)= -i-1 by omega] <;> ring
  have g (n i) : |(mirror (z n) i).2| ≤ M := by simpa [mirror] using h n (-i)
  have p : mirror (z t) (-j)≠0 := by
    intro r
    simp [mirror,Prod.mk_eq_zero] at r
    exact a (Prod.ext r.2 r.1)
  obtain ⟨n,i,r,l,v⟩ := escape (fun m => mirror (z m)) f M g t (-j) p (-b)
  refine ⟨n,-i,r,by omega,?_⟩
  intro m
  exact v (by simp [mirror,m])

theorem leading (M : ℝ) (h : ∀ n j, |(z n j).2| ≤ M) (j : ℤ) (a : z 0 j≠0)
    (c : Cut (z 0)) :
    ∃ t r, ∀ n : ℕ, (z (t+n) (r+n)).1≠0 ∧ ∀ i, r+(n:ℤ) < i → z (t+n) i=0 := by
  classical
  obtain ⟨b,f⟩ := c
  have ex : ∃ n, ∃ i, b < i ∧ z n i≠0 := by
    obtain ⟨n,i,_,u,v⟩ := escape z e M h 0 j a b
    exact ⟨n,i,u,v⟩
  obtain ⟨i,g,l⟩ := Nat.find_spec ex
  have nz : Nat.find ex≠0 := by
    intro q
    rw [q] at l
    exact l (f _ g)
  obtain ⟨t,p⟩ := Nat.exists_eq_succ_of_ne_zero nz
  have past (k : ℤ) (q : b < k) : z t k=0 := by
    by_contra m
    have r := Nat.find_min' ex (show ∃ u, b < u ∧ z t u≠0 from ⟨k,q,m⟩)
    omega
  have push (n : ℕ) (r : ℤ) (u : ∀ k, r < k → z n k=0)
      (k : ℤ) (v : r+1 < k) : z (n+1) k=0 := by
    rw [e]
    ext <;> simp [step,W,rotate,u (k-1) (by omega),u (k+1) (by omega)]
  rw [p] at l
  have ii : i=b+1 := by
    have q := le_of_not_gt fun m => l (push t b past i m)
    omega
  subst i
  refine ⟨t+1,b+1,?_⟩
  intro n
  induction n with
  | zero =>
    simp only [Nat.cast_zero,add_zero]
    refine ⟨?_,push t b past⟩
    intro v
    apply l
    rw [e] at v ⊢
    simp [step,W,rotate,past (b+1+1) (by omega)] at v
    ext <;> simp [step,W,rotate,past (b+1+1) (by omega)] <;> linarith
  | succ n ih =>
    rw [Nat.cast_succ,← add_assoc (b+1),← Nat.add_assoc]
    refine ⟨?_,push _ _ ih.2⟩
    rw [e]
    simp [step,W,rotate,ih.2 (b+1+n+1+1) (by omega),ih.1]

theorem unordered (u : ℕ → State) (f : ∀ t, u (t+1)=step (u t))
    (M : ℝ) (h : ∀ n j, |(z n j).2| ≤ M) (k : ∀ n j, |(u n j).1| ≤ M)
    (j : ℤ) (a : z 0 j≠0) (c : Cut (z 0))
    (order : ∀ n i l, z n i≠0 → u n l≠0 → i < l) :
    ∃ t, u t=0 := by
  obtain ⟨t,r,b⟩ := leading z e M h j a c
  refine ⟨t,?_⟩
  ext1 i
  by_contra g
  obtain ⟨n,l,p,q,v⟩ := escape_left u f M k t i g r
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le p
  have no : z (t+m) (r+m)≠0 := fun y => (b m).1 (congrArg Prod.fst y)
  have w := order _ _ _ no v
  omega

end Genesis.GrainLaws
