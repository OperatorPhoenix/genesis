import Genesis.WingLaws

-- Released under MIT + No Capture License (MITNC-1.1) as described in the file LICENSE.

/-! Algebra of the paired-reader obstruction. Time labels are A frames.
The incident and outgoing formulas are assumptions on the dispersed samples.
No positivity, differentiability or continuity assumption on the correction. -/
noncomputable section
namespace Genesis.CenterRepairLaws
open Genesis.WingLaws

def Affine (x : ℕ → ℝ) := ∃ c v : ℝ, ∀ n, x n = c+n*v

theorem determine {x y : ℕ → ℝ} (hx : Affine x) (hy : Affine y)
    (n : ℕ) (a : x n=y n) (b : x (n+1)=y (n+1)) : x=y := by
  obtain ⟨c,v,f⟩ := hx
  obtain ⟨d,w,g⟩ := hy
  rw [f,g] at a b
  push_cast at b
  have k : v=w := by linarith
  subst w
  have e : c=d := by linarith
  subst d
  funext i
  rw [f,g]

theorem bounded {x : ℕ → ℝ} (h : Affine x) (C : ℝ) (p : ∀ n, |x n| ≤ C) :
    ∀ n, x n=x 0 := by
  obtain ⟨c,v,f⟩ := h
  have a (n : ℕ) := abs_le.mp (p n)
  have e : v=0 := by
    apply even_part (C+|c|)
    intro n
    have s := a n
    rw [f] at s
    constructor <;> linarith [le_abs_self c,neg_le_abs c]
  intro n
  simp [f,e]

theorem contrast {p m o : ℕ → ℝ} (hp : Affine p) (hm : Affine m) (ho : Affine o) :
    Affine (fun n => (p n+m n)/2-o n) := by
  obtain ⟨c,v,f⟩ := hp
  obtain ⟨d,w,g⟩ := hm
  obtain ⟨e,t,r⟩ := ho
  refine ⟨(c+d)/2-e,(v+w)/2-t,fun n => ?_⟩
  simp only [f,g,r]; ring

theorem wings {E : Type} [AddCommGroup E] (f : ℕ → E → ℝ) (x u v : E)
    (h : ∀ z ∈ ({x,x+u,x+v,x+u+v} : Set E), Affine (fun n => f n z)) (n : ℕ)
    (a : mixed (f n) x u v=0) (b : mixed (f (n+1)) x u v=0) :
    mixed (f 0) x u v=0 := by
  have m : Affine (fun t => mixed (f t) x u v) := by
    obtain ⟨c,r,p⟩ := h (x+u+v) (by simp)
    obtain ⟨d,s,q⟩ := h (x+u) (by simp)
    obtain ⟨e,t,j⟩ := h (x+v) (by simp)
    obtain ⟨g,w,k⟩ := h x (by simp)
    refine ⟨c-d-e+g,r-s-t+w,fun i => ?_⟩
    unfold mixed
    simp only [p,q,j,k]
    ring
  have z : Affine (fun _ => 0) := ⟨0,0,by simp⟩
  exact congrFun (determine m z n a b) 0

def form (u w v x y : ℝ) := u*x^2+2*w*x*y+v*y^2

/-- Compare B(W e₀ˣ, e₁ᵢ) with B(e₀ˣ, W⁻¹ e₁ᵢ) for i=x,y.
k is B(e₀ˣ,e₂ʸ). -/
theorem onsite (u w v k f κ : ℝ)
    (hx : 3*u+4*w=3*u-4*k) (hy : 3*w+4*v=4*u+3*k) :
    form u w v (κ*(2+f)) (κ*(1-2*f))=form u w v (κ*(2-f)) (κ*(1+2*f)) := by
  have a : 4*(u-v)=6*w := by linarith
  unfold form
  linear_combination 2*κ^2*f*a

def moment (x y : ℝ) := (2/5)*(4/5*(x^2-y^2)-6/5*x*y)

theorem jump (κ f : ℝ) :
    moment (κ*(2+f)) (κ*(1-2*f))-moment (κ*(2-f)) (κ*(1+2*f))=8*κ^2*f := by
  unfold moment; ring

theorem obstruction (p m o : ℕ → ℝ) (hp : Affine p) (hm : Affine m) (ho : Affine o)
    (u w v k f κ d speed : ℝ) (pos : 0<f) (nz : κ≠0)
    (hx : 3*u+4*w=3*u-4*k) (hy : 3*w+4*v=4*u+3*k)
    (i j : ℕ)
    (early : ∀ n ∈ ({i,i+1} : Set ℕ), (p n+m n)/2-o n =
      d+n*speed+moment (κ*(2-f)) (κ*(1+2*f))+form u w v (κ*(2-f)) (κ*(1+2*f)))
    (late : (p j+m j)/2-o j =
      d+j*speed+moment (κ*(2+f)) (κ*(1-2*f))+form u w v (κ*(2+f)) (κ*(1-2*f))) :
    False := by
  let y := fun n : ℕ => d+n*speed+moment (κ*(2-f)) (κ*(1+2*f))+form u w v (κ*(2-f)) (κ*(1+2*f))
  have h : Affine y := by
    refine ⟨y 0,speed,fun n => ?_⟩
    simp [y]; ring
  have a := congrFun (determine (contrast hp hm ho) h i (early i (by simp))
    (early (i+1) (by simp))) j
  dsimp [y] at a
  rw [onsite u w v k f κ hx hy] at late
  have r : 0<8*κ^2*f := by positivity
  linarith [jump κ f]

end Genesis.CenterRepairLaws
