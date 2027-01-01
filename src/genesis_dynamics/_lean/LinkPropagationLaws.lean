import Genesis.LinkLaws

-- Released under MIT + No Capture License (MITNC-1.1) as described in the file LICENSE.

/-! Propagation along unchanged links. No continuum of choices remains
on a connected variation if both the radius and a nonzero link are fixed. -/
noncomputable section
namespace Genesis.LinkPropagationLaws
open Genesis.LinkLaws

theorem pencil (x y u v : ℝ) :
    L x y u v-3*(x*u+y*v)= -2*x*(3*u+4*v) ∧
    L x y u v+3*(x*u+y*v)=2*(-4*x+3*y)*v := by
  unfold L; constructor <;> ring

theorem forward (x y u v r s : ℝ) (h : x*(3*u+4*v)≠0) (k : (-4*x+3*y)*v≠0)
    (d : x*u+y*v=x*r+y*s) (l : L x y u v=L x y r s) : u=r ∧ v=s := by
  obtain ⟨i,j⟩ := pencil x y u v
  rw [l,d,(pencil x y r s).1] at i
  rw [l,d,(pencil x y r s).2] at j
  have a := mul_left_cancel₀ (mul_ne_zero_iff.mp h).1
    (show x*(3*u+4*v)=x*(3*r+4*s) by linarith)
  have b := mul_left_cancel₀ (mul_ne_zero_iff.mp k).1
    (show (-4*x+3*y)*v=(-4*x+3*y)*s by linarith)
  exact ⟨by linarith,b⟩

theorem backward (x y u v r s : ℝ) (h : x*(3*u+4*v)≠0) (k : (-4*x+3*y)*v≠0)
    (d : x*u+y*v=r*u+s*v) (l : L x y u v=L r s u v) : x=r ∧ y=s := by
  obtain ⟨i,j⟩ := pencil x y u v
  rw [l,d,(pencil r s u v).1] at i
  rw [l,d,(pencil r s u v).2] at j
  have a := mul_right_cancel₀ (mul_ne_zero_iff.mp h).2
    (show x*(3*u+4*v)=r*(3*u+4*v) by linarith)
  have b := mul_right_cancel₀ (mul_ne_zero_iff.mp k).2
    (show (-4*x+3*y)*v=(-4*r+3*s)*v by linarith)
  exact ⟨a,by linarith⟩

variable {T : Type} [TopologicalSpace T] [PreconnectedSpace T]

theorem path (f : T → ℝ) (hf : Continuous f) (h : ∀ i j, f i^2=f j^2)
    (s t : T) : f s=f t := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (h s t) with e|e
  · exact e
  have u : ∃ i, f i=0 := by
    rcases le_total (f s) (f t) with a|a
    · exact intermediate_value_univ s t hf (show (0:ℝ) ∈ Set.Icc (f s) (f t) from
        ⟨by linarith,by linarith⟩)
    · exact intermediate_value_univ t s hf (show (0:ℝ) ∈ Set.Icc (f t) (f s) from
        ⟨by linarith,by linarith⟩)
  obtain ⟨i,hi⟩ := u
  have z := h s i
  rw [hi] at z
  have q := sq_eq_zero_iff.mp (show f s^2=0 by simpa using z)
  linarith

theorem circle (x y : T → ℝ) (hx : Continuous x) (hy : Continuous y)
    (a b c r : ℝ) (nz : c≠0)
    (line : ∀ i, a*x i+b*y i=c) (radius : ∀ i, x i^2+y i^2=r)
    (s t : T) : x s=x t ∧ y s=y t := by
  have det : a^2+b^2≠0 := by
    intro z
    have a0 : a=0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg b])
    have b0 : b=0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg a])
    exact nz (by simpa [a0,b0] using (line s).symm)
  have eq (i : T) : (a*y i-b*x i)^2=(a^2+b^2)*r-c^2 := by
    rw [← line i,← radius i]; ring
  have w := path (fun i => a*y i-b*x i) (by fun_prop)
    (fun i j => (eq i).trans (eq j).symm) s t
  have q := (line s).trans (line t).symm
  constructor
  · apply mul_left_cancel₀ det
    linear_combination a*q-b*w
  · apply mul_left_cancel₀ det
    linear_combination b*q+a*w

theorem span_test (a b u v w x y : ℝ) (hb : b≠0)
    (comm : b*(u-w)=a*v) (nz : u≠0 ∨ v≠0 ∨ w≠0)
    (p : u*x+v*y=0) (q : w*y=0) (r : u*x=0) (s : v*x+w*y=0) :
    x=0 ∧ y=0 := by
  by_cases h : v=0
  · have g := sub_eq_zero.mp ((mul_eq_zero.mp (show b*(u-w)=0 by rw [comm,h,mul_zero])).resolve_left hb)
    have k : u≠0 := by simp [← g,h] at nz; exact nz
    rw [← g] at q
    exact ⟨(mul_eq_zero.mp r).resolve_left k,(mul_eq_zero.mp q).resolve_left k⟩
  exact ⟨(mul_eq_zero.mp (show v*x=0 by linarith)).resolve_left h,
    (mul_eq_zero.mp (show v*y=0 by linarith)).resolve_left h⟩

/-- Two test inputs span the source plane. Their images force the output
measurements to span too. The response on all other samples follows. -/
theorem recover (a b c d A B C D u v p q : ℝ) (nz : a*d-b*c≠0)
    (e : A*u+B*v=a) (f : C*u+D*v=c)
    (g : A*p+B*q=b) (h : C*p+D*q=d)
    (x y X Y : ℝ) (i : A*X+B*Y=a*x+b*y) (j : C*X+D*Y=c*x+d*y) :
    X=u*x+p*y ∧ Y=v*x+q*y := by
  have det : (A*D-B*C)*(u*q-v*p)=a*d-b*c := by
    rw [← e,← f,← g,← h]; ring
  have k := (mul_ne_zero_iff.mp (det.symm ▸ nz : (A*D-B*C)*(u*q-v*p)≠0)).1
  have r : A*(X-(u*x+p*y))+B*(Y-(v*x+q*y))=0 := by
    linear_combination i-x*e-y*g
  have s : C*(X-(u*x+p*y))+D*(Y-(v*x+q*y))=0 := by
    linear_combination j-x*f-y*h
  constructor
  · apply mul_left_cancel₀ k
    linear_combination D*r-B*s
  · apply mul_left_cancel₀ k
    linear_combination A*s-C*r


/-- One linked covector on two independent samples suffices to
identify both component multipliers. -/
theorem common (a b c x y u v : ℝ) (nz : x*v-y*u≠0)
    (l : 3*(a*x)+4*(b*y)=c*(3*x+4*y)) (r : 3*(a*u)+4*(b*v)=c*(3*u+4*v)) :
    a=c ∧ b=c := by
  constructor
  · apply mul_left_cancel₀ nz
    linear_combination v/3*l-y/3*r
  · apply mul_left_cancel₀ nz
    linear_combination x/4*r-u/4*l

end Genesis.LinkPropagationLaws
