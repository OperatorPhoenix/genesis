import Genesis.SelectionLaws

-- Released under MIT + No Capture License (MITNC-1.1) as described in the file LICENSE.

/-! Isolated parity-chain link tests. The mixed contrasts and pair norms
must be preserved on the same samples. K is scaled here by 50/3. -/
noncomputable section
namespace Genesis.LinkLaws
open Genesis.SelectionLaws

def A (x y : ℝ) := -3*x^2-8*x*y+3*y^2
def B (x y : ℝ) := -8*x^2+6*x*y
def L (x y u v : ℝ) := -3*x*u-8*x*v+3*y*v

theorem basis (x y u v : ℝ) :
    (x^2+y^2)*L x y u v=A x y*(x*u+y*v)+B x y*(x*v-y*u) := by
  unfold A B L; ring

theorem input_lines (x y u v p q : ℝ) :
    (x*u+y*v)*(x*q-y*p)-(x*v-y*u)*(x*p+y*q)=(x^2+y^2)*(u*q-v*p) := by ring

theorem area (x y u v X Y U V : ℝ)
    (h : x^2+y^2=X^2+Y^2) (k : u^2+v^2=U^2+V^2)
    (d : x*u+y*v=X*U+Y*V) : (x*v-y*u)^2=(X*V-Y*U)^2 := by
  linear_combination (u^2+v^2)*h+(X^2+Y^2)*k-(x*u+y*v+X*U+Y*V)*d

def constraint (x y X Y d t : ℝ) :=
  Q ((A x y-A X Y)^2) (2*(A x y-A X Y)*B x y) ((B x y)^2-(B X Y)^2) d t=0

theorem link (x y u v X Y U V : ℝ)
    (h : x^2+y^2=X^2+Y^2) (k : u^2+v^2=U^2+V^2)
    (d : x*u+y*v=X*U+Y*V) (e : L x y u v=L X Y U V) :
    constraint x y X Y (x*u+y*v) (x*v-y*u) := by
  have l := basis x y u v
  rw [h,e,basis,← d] at l
  have b : (A x y-A X Y)*(x*u+y*v)+B x y*(x*v-y*u)=B X Y*(X*V-Y*U) := by
    linarith
  unfold constraint Q
  linear_combination (congrArg (fun z : ℝ => z^2) b) - (B X Y)^2 * area _ _ _ _ _ _ _ _ h k d

theorem gram (x y X Y : ℝ) (h : x^2+y^2=X^2+Y^2)
    (a : A x y=A X Y) (b : (B x y)^2=(B X Y)^2) :
    (X=x ∧ Y=y) ∨ (X= -x ∧ Y= -y) := by
  have r (s t : ℝ) : (A s t)^2+(B s t)^2=(s^2+t^2)*(73*s^2-48*s*t+9*t^2) := by
    unfold A B; ring
  by_cases z : X^2+Y^2=0
  · have r0 (a b : ℝ) (e : a^2+b^2=0) : a=0 ∧ b=0 := by
      constructor <;> apply sq_eq_zero_iff.mp <;> nlinarith [sq_nonneg a,sq_nonneg b]
    obtain ⟨e,f⟩ := r0 x y (h.trans z)
    obtain ⟨g,i⟩ := r0 X Y z
    simp [e,f,g,i]
  have m := r x y
  rw [a,b,h,r] at m
  have n := mul_left_cancel₀ z m
  unfold A at a
  have i : X^2=x^2 := by linarith
  have j : Y^2=y^2 := by linarith
  have k : X*Y=x*y := by linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp i with u|u <;>
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp j with v|v <;> subst X <;> subst Y <;>
      first | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩ |
        have g : x*y=0 := by linarith
        rcases mul_eq_zero.mp g with w|w <;> simp [w]

theorem rigid (x y X Y d t e s f r : ℝ)
    (h : x^2+y^2=X^2+Y^2)
    (i : d*s-t*e≠0) (j : d*r-t*f≠0) (k : e*r-s*f≠0)
    (l : constraint x y X Y d t) (m : constraint x y X Y e s)
    (n : constraint x y X Y f r) : (X=x ∧ Y=y) ∨ (X= -x ∧ Y= -y) := by
  unfold constraint at l m n
  obtain ⟨a,_,b⟩ := three _ _ _ _ _ _ _ _ _ i j k l m n
  exact gram _ _ _ _ h (sub_eq_zero.mp (sq_eq_zero_iff.mp a)) (sub_eq_zero.mp b)

theorem left (x y u v : ℝ) :
    Q (-3*(x*u+y*v)-L u v x y) (-8*(x*u+y*v)+6*(x*v-y*u))
      (3*(x*u+y*v)+8*(x*v-y*u)-L u v x y) x y = 0 := by
  unfold Q L
  ring

theorem candidates (d t k x y u v p q : ℝ)
    (nz : d≠0 ∨ t≠0)
    (i : x*v-y*u≠0) (j : x*q-y*p≠0) (l : u*q-v*p≠0)
    (a : Q (-3*d-k) (-8*d+6*t) (3*d+8*t-k) x y=0)
    (b : Q (-3*d-k) (-8*d+6*t) (3*d+8*t-k) u v=0)
    (c : Q (-3*d-k) (-8*d+6*t) (3*d+8*t-k) p q=0) : False := by
  obtain ⟨r,s,w⟩ := three _ _ _ _ _ _ _ _ _ i j l a b c
  rcases nz with g|g <;> apply g <;> linarith

theorem minimax (a b x y z w ε : ℝ)
    (same : x+y=z+w)
    (h : |x-a|≤ε) (i : |y-a|≤ε) (j : |z-b|≤ε) (k : |w-b|≤ε) :
    |a-b| ≤ 2*ε := by
  rw [abs_le] at *
  constructor <;> linarith

def flux (x y u v : ℝ) :=
  let dx := 3/10*(u-x)
  let dy := 3/10*(v-y)
  0 - ((-dx-4/5*v)*dx+(dy+4/5*x)*dy)

theorem isolate (x y u v : ℝ) :
    flux x y u v-flux (-x) (-y) u v-flux x y (-u) (-v)+flux (-x) (-y) (-u) (-v)
    = 4*(3/50)*L x y u v := by
  unfold flux L
  ring

end Genesis.LinkLaws
