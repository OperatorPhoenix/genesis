import Genesis.CurrentLaws

-- Released under MIT + No Capture License (MITNC-1.1) as described in the file LICENSE.

/-! Selection tests for a homogeneous two-component return. The
directions must sample the same return and have nonzero lengths.
The polynomial test is downstream of the constant signed permutation. -/
noncomputable section
namespace Genesis.SelectionLaws

def Q (a b c x y : ℝ) := a*x^2+b*x*y+c*y^2

theorem three (a b c x y u v p q : ℝ)
    (i : x*v-y*u ≠ 0) (j : x*q-y*p ≠ 0) (k : u*q-v*p ≠ 0)
    (h : Q a b c x y = 0) (l : Q a b c u v = 0) (m : Q a b c p q = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have r := mul_ne_zero (mul_ne_zero i j) k
  unfold Q at h l m
  have cancel (t : ℝ) (e : (x*v-y*u)*(x*q-y*p)*(u*q-v*p)*t=0) :=
    (mul_eq_zero.mp e).resolve_left r
  refine ⟨cancel _ ?_,cancel _ ?_,cancel _ ?_⟩
  · linear_combination v*q*(u*q-v*p)*h - y*q*(x*q-y*p)*l + y*v*(x*v-y*u)*m
  · linear_combination -(u*q+v*p)*(u*q-v*p)*h + (x*q+y*p)*(x*q-y*p)*l -
      (x*v+y*u)*(x*v-y*u)*m
  · linear_combination u*p*(u*q-v*p)*h - x*p*(x*q-y*p)*l + x*u*(x*v-y*u)*m

def preserves (a b c d x y : ℝ) :=
  (a*x+b*y)^2+(c*x+d*y)^2 = x^2+y^2

theorem orthogonal (a b c d x y u v p q : ℝ)
    (i : x*v-y*u ≠ 0) (j : x*q-y*p ≠ 0) (k : u*q-v*p ≠ 0)
    (h : preserves a b c d x y) (l : preserves a b c d u v) (m : preserves a b c d p q) :
    ∀ s t, preserves a b c d s t := by
  have f (s t) : preserves a b c d s t ↔
      Q (a^2+c^2-1) (2*(a*b+c*d)) (b^2+d^2-1) s t = 0 := by
    unfold preserves Q
    constructor <;> intro e <;> linarith only [e]
  obtain ⟨A,B,C⟩ := three _ _ _ _ _ _ _ _ _ i j k
    ((f x y).mp h) ((f u v).mp l) ((f p q).mp m)
  intro s t
  rw [f,A,B,C]
  simp [Q]

/-- Equal norm up to the scalar denominator, coefficient by coefficient,
after removing the signed permutation at zero. The quadratic column
cross term is retained. -/
theorem classify (a b c d e f j k g : ℝ) (hg : g = -1 ∨ g = 0 ∨ g = 1)
    (h1 : 2*a=0 ∧ 2*d=0 ∧ b+c=0)
    (h2 : 2*e+a^2+c^2=2*g ∧ 2*k+b^2+d^2=2*g ∧ f+j+a*b+c*d=0)
    (h3 : a*e+c*j=0) (h4 : e^2+j^2=g^2) :
    a=0 ∧ d=0 ∧ b= -c ∧ k=e ∧ f=0 ∧ j=0 ∧
    ((c=0 ∧ e=g) ∨ ((c=2 ∨ c= -2) ∧ g=1 ∧ e= -1)) := by
  obtain ⟨ha,hd,hb⟩ := h1
  have A : a = 0 := by linarith
  have D : d = 0 := by linarith
  have B : b = -c := by linarith
  subst a d b
  obtain ⟨l,r,t⟩ := h2
  have E : k=e := by linarith
  have J : j=0 := by
    rcases mul_eq_zero.mp (show c*j=0 by linarith) with z|z
    · subst c
      have ee : e=g := by linarith
      rw [ee] at h4
      nlinarith
    exact z
  refine ⟨rfl,rfl,rfl,E,by linarith,J,?_⟩
  subst j
  rcases mul_eq_zero.mp (show (e-g)*(e+g)=0 by linarith) with q|q
  · left
    exact ⟨by nlinarith,by linarith⟩
  rcases hg with hg|hg|hg
  · nlinarith [sq_nonneg c]
  · left; exact ⟨by nlinarith,by linarith⟩
  · right
    have w := mul_eq_zero.mp (show (c-2)*(c+2)=0 by linarith)
    exact ⟨w.imp (by intro z; linarith) (by intro z; linarith),hg,by linarith⟩

/-- Clearing h=1/65536. Assumes signed integer residual coefficients
in the open radix interval. No bound on the constant is needed. -/
theorem extract (a b c d e : ℤ)
    (b1 : |b| < 65536) (c1 : |c| < 65536) (d1 : |d| < 65536) (e1 : |e| < 65536)
    (zero : (((a*65536+b)*65536+c)*65536+d)*65536+e = 0) :
    a=0 ∧ b=0 ∧ c=0 ∧ d=0 ∧ e=0 := by
  have peel (x y : ℤ) (hy : |y| < 65536) (h : x*65536+y=0) : x=0 ∧ y=0 := by
    rw [abs_lt] at hy
    omega
  obtain ⟨h,E⟩ := peel _ _ e1 zero
  obtain ⟨h',D⟩ := peel _ _ d1 h
  obtain ⟨h'',C⟩ := peel _ _ c1 h'
  exact ⟨(peel _ _ b1 h'').1,(peel _ _ b1 h'').2,C,D,E⟩

theorem gram (a b c d e f j k g : ℝ) (hg : g = -1 ∨ g = 0 ∨ g = 1)
    (x : ∀ t : ℝ, (1+t*a+t^2*e)^2+(t*c+t^2*j)^2=(1+g*t^2)^2)
    (y : ∀ t : ℝ, (t*b+t^2*f)^2+(1+t*d+t^2*k)^2=(1+g*t^2)^2)
    (xy : ∀ t : ℝ, (1+t*a+t^2*e)*(t*b+t^2*f)+(t*c+t^2*j)*(1+t*d+t^2*k)=0) :
    a=0 ∧ d=0 ∧ b= -c ∧ k=e ∧ f=0 ∧ j=0 ∧
    ((c=0 ∧ e=g) ∨ ((c=2 ∨ c= -2) ∧ g=1 ∧ e= -1)) := by
  apply classify _ _ _ _ _ _ _ _ _ hg
  · refine ⟨?_,?_,?_⟩
    · linarith only [x 1,x (-1),x 2,x (-2)]
    · linarith only [y 1,y (-1),y 2,y (-2)]
    · linarith only [xy 1,xy (-1),xy 2,xy (-2)]
  · refine ⟨?_,?_,?_⟩
    · linarith only [x 1,x (-1),x 2,x (-2)]
    · linarith only [y 1,y (-1),y 2,y (-2)]
    · linarith only [xy 1,xy (-1),xy 2,xy (-2)]
  · linarith only [x 1,x (-1),x 2,x (-2)]
  · linarith only [x 1,x (-1),x 2,x (-2)]

theorem legs (x y : ℤ) (hx : |x| ≤ 4) (hy : |y| ≤ 4) (n : x^2+y^2=25) :
    (|x|=3 ∧ |y|=4) ∨ (|x|=4 ∧ |y|=3) := by
  rw [abs_le] at hx hy
  obtain ⟨l,r⟩ := hx
  obtain ⟨m,n'⟩ := hy
  interval_cases x <;> interval_cases y <;> norm_num at *

theorem odd_det (d w : ℤ) (h : |d| ≤ 2) (n : (d*w)^2=625) : d^2=1 := by
  have e := mul_eq_zero.mp (show (d*w-25)*(d*w+25)=0 by linarith)
  rw [abs_le] at h
  obtain ⟨l,r⟩ := h
  interval_cases d <;> norm_num at * <;> omega

/-- The inverse image of a row under the adjugate. With W scaled
by five, a two-entry inverse row would have squared length fifty. -/
theorem inverse_row (a b x y X Y Z V d : ℤ) (nz : a≠0 ∨ b≠0)
    (u : X^2+Y^2=25) (v : Z^2+V^2=25) (t : X*Z+Y*V=0)
    (s : d^2=1) (p : a*X+b*Z=d*x) (q : a*Y+b*V=d*y)
    (hx : |x| ≤ 4) (hy : |y| ≤ 4) :
    a^2+b^2=1 ∧ x^2+y^2=25 := by
  have e : x^2+y^2=25*(a^2+b^2) := by
    calc
      _ = (d*x)^2+(d*y)^2 := by rw [mul_pow,mul_pow,s]; ring
      _ = _ := by
        rw [← p,← q]
        linear_combination a^2*u + b^2*v + 2*a*b*t
  have ne : a^2+b^2 ≠ 0 := by
    intro z
    rcases nz with h|h
    · exact h (by nlinarith [sq_nonneg b])
    · exact h (by nlinarith [sq_nonneg a])
  rw [abs_le] at hx hy
  have xx : x^2 ≤ 16 := by nlinarith
  have yy : y^2 ≤ 16 := by nlinarith
  have pos := add_nonneg (sq_nonneg a) (sq_nonneg b)
  constructor <;> omega

theorem constant_block (a b c d x y z w : ℤ)
    (h : |a*d-b*c| ≤ 2) (hx : |x| ≤ 4) (hy : |y| ≤ 4) (hz : |z| ≤ 4) (hw : |w| ≤ 4)
    (u : (a*x+b*z)^2+(a*y+b*w)^2=25) (v : (c*x+d*z)^2+(c*y+d*w)^2=25)
    (t : (a*x+b*z)*(c*x+d*z)+(a*y+b*w)*(c*y+d*w)=0) :
    (a*d-b*c)^2=1 ∧ b^2+d^2=1 ∧ a^2+c^2=1 ∧ x^2+y^2=25 ∧ z^2+w^2=25 := by
  have det : ((a*d-b*c)*(x*w-y*z))^2=625 := by
    calc
      _ = ((a*x+b*z)^2+(a*y+b*w)^2)*((c*x+d*z)^2+(c*y+d*w)^2) -
        ((a*x+b*z)*(c*x+d*z)+(a*y+b*w)*(c*y+d*w))^2 := by ring
      _ = _ := by rw [u,v,t]; norm_num
  have s := odd_det _ _ h det
  have n : d≠0 ∨ -b≠0 := by
    by_contra! r
    rw [r.1,neg_eq_zero.mp r.2] at s
    norm_num at s
  have m : -c≠0 ∨ a≠0 := by
    by_contra! r
    rw [r.2,neg_eq_zero.mp r.1] at s
    norm_num at s
  have r := inverse_row _ _ _ _ _ _ _ _ _ n u v t s (by ring) (by ring) hx hy
  have l := inverse_row _ _ _ _ _ _ _ _ _ m u v t s (by ring) (by ring) hz hw
  exact ⟨s,by linarith only [r.1],by linarith only [l.1],r.2,l.2⟩

end Genesis.SelectionLaws
