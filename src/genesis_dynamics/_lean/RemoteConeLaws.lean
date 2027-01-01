import Mathlib

-- Released under MIT + No Capture License (MITNC-1.1) as described in the file LICENSE.

/-! Finite tests on a geometric wing. The link direction and the
exterior eigenmode hypotheses are supplied separately. -/
noncomputable section
namespace Genesis.RemoteConeLaws

open Polynomial

def weight (a b : ℝ) (p : ℝ[X]) := C a*p+C b*(X*derivative p)

theorem coeff_weight (a b : ℝ) (p : ℝ[X]) (k : ℕ) :
    (weight a b p).coeff k=(a+b*k)*p.coeff k := by
  cases k with
  | zero => simp [weight]
  | succ k =>
    rw [weight,coeff_add,coeff_C_mul,coeff_C_mul,coeff_X_mul,coeff_derivative]
    push_cast; ring

theorem lower (a b m : ℝ) (p : ℝ[X]) (d : ℕ)
    (h : (X-C m)^(d+1) ∣ p) : (X-C m)^d ∣ weight a b p := by
  obtain ⟨p,rfl⟩ := h
  rw [weight,derivative_mul,derivative_pow_succ]
  refine ⟨C a*(X-C m)*p+C b*X*(C (d+1:ℝ)*derivative (X-C m)*p+(X-C m)*derivative p),?_⟩
  rw [pow_succ]; ring

theorem moments (a b m : ℝ) (p : ℝ[X]) (d q n : ℕ)
    (h : (X-C m)^(d+1) ∣ p) (hq : q≤d) (size : p.natDegree<n) :
    (∑ k ∈ Finset.range n, (a+b*k)^q*p.coeff k*m^k)=0 := by
  induction q generalizing p d with
  | zero =>
    simp only [pow_zero,one_mul,← eval_eq_sum_range' size]
    obtain ⟨g,rfl⟩ := h
    simp
  | succ q ih =>
    cases d with
    | zero => omega
    | succ d =>
      have r : (weight a b p).natDegree<n := by
        by_contra! h'
        have t := coeff_weight a b p (weight a b p).natDegree
        rw [coeff_eq_zero_of_natDegree_lt (size.trans_le h'),mul_zero] at t
        have z := leadingCoeff_eq_zero.mp t
        rw [z,natDegree_zero] at h'
        omega
      rw [← ih (weight a b p) d (lower _ _ _ _ _ h) (by omega) r]
      apply Finset.sum_congr rfl
      intro i _
      rw [coeff_weight,pow_succ]; ring

theorem isolate (α β γ δ x y z w : ℂ)
    (p : α≠β) (q : α≠γ) (r : α≠δ)
    (h : ∀ k : ℕ, k<4 → x*α^k+y*β^k+z*γ^k+w*δ^k=0) : x=0 := by
  have e : x*((α-β)*(α-γ)*(α-δ))=0 := by
    linear_combination (h 3 (by decide)) - (β+γ+δ)*(h 2 (by decide)) +
      (β*γ+γ*δ+δ*β)*(h 1 (by decide)) - β*γ*δ*(h 0 (by decide))
  exact (mul_eq_zero.mp e).resolve_right (mul_ne_zero
    (mul_ne_zero (sub_ne_zero.mpr p) (sub_ne_zero.mpr q)) (sub_ne_zero.mpr r))

theorem survives (α β γ δ m x y z w : ℂ) (d : ℕ)
    (p : α≠β) (q : α≠γ) (r : α≠δ) (s : α≠m) (nz : x≠0) :
    ∃ k : ℕ, k<4 ∧ x*(α-m)^d*α^k+y*(β-m)^d*β^k+z*(γ-m)^d*γ^k+w*(δ-m)^d*δ^k≠0 := by
  by_contra! h
  exact mul_ne_zero nz (pow_ne_zero d (sub_ne_zero.mpr s)) (isolate _ _ _ _ _ _ _ _ p q r h)

theorem guard (x y c f : ℝ) :
    (c*x-f*y)^2+(c*y+f*x)^2=(c^2+f^2)*(x^2+y^2) := by ring

theorem cross (x y u v : ℝ) :
    (x+u)*(y+v)-(x-u)*(y-v)=2*(x*v+u*y) := by ring

/-- A complex spatial mode cannot be proportional to a real vector.
Here x,y are that proposed vector and u,v its inverse real rotation. -/
theorem angular (root s : ℂ) (x y u v : ℝ) (nz : x*y≠0)
    (nonreal : (root^2).im≠0)
    (l : (x:ℂ)=s*root*u) (r : s*y=root*v) : False := by
  have a : ((x*y:ℝ):ℂ)=root^2*((u*v:ℝ):ℂ) := by
    push_cast
    rw [l]
    linear_combination root*(u:ℂ)*r
  have i := congrArg Complex.im a
  simp at i
  have z : u*v=0 := by
    exact mul_eq_zero.mpr (i.resolve_left nonreal)
  rw [z,Complex.ofReal_zero,mul_zero] at a
  exact nz (Complex.ofReal_eq_zero.mp a)

/-- A nonzero left null row cannot annihilate a replacement column
when the replaced matrix is onto. -/
theorem port {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (A : E →ₗ[ℝ] F) (l : F →ₗ[ℝ] ℝ) (v : F)
    (h : ∀ x, l (A x)=0) (nz : l≠0)
    (span : ∀ y, ∃ x t, A x+(t:ℝ) • v=y) : l v≠0 := by
  intro z
  apply nz
  ext y
  obtain ⟨x,t,rfl⟩ := span y
  simp [h,z]

end Genesis.RemoteConeLaws
