import Mathlib

-- Released under MIT + No Capture License (MITNC-1.1) as described in the file LICENSE.

/-! Periodic probes. Flux concerns complex amplitudes at a single cut.
Edge uniqueness and existence of a matched family are separate hypotheses. -/
noncomputable section
namespace Genesis.TransferPortLaws

theorem coin (a b h : ℝ) (w : a^2+b^2=1) :
    ((a*(1-h^2)+2*b*h)/(1+h^2))^2 + ((b*(1-h^2)-2*a*h)/(1+h^2))^2 = 1 := by
  field_simp
  linear_combination (1+h^2)^2 * w

theorem transfer (c s p x y v : ℂ) (h : c^2+s^2=1) (hc : c ≠ 0) :
    (x=c*p-s*v ∧ y=s*p+c*v) ↔ (c*v=y-s*p ∧ c*x=p-s*y) := by
  constructor
  · rintro ⟨rfl,rfl⟩
    constructor
    · ring
    · linear_combination p*h
  · rintro ⟨e,f⟩
    constructor
    · apply mul_left_cancel₀ hc
      linear_combination f + s*e - p*h
    · linear_combination -e

theorem unitary (c s : ℝ) (h : c^2+s^2=1) (p v : ℂ) :
    ‖(c:ℂ)*p-s*v‖^2+‖(s:ℂ)*p+c*v‖^2=‖p‖^2+‖v‖^2 := by
  simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
  linear_combination (p.re^2+p.im^2+v.re^2+v.im^2)*h

theorem period {I : Type} [Fintype I] (next : Equiv.Perm I) (q : ℂ) (hq : ‖q‖=1)
    (c s : I → ℝ) (p x y v : I → ℂ) (h : ∀ i, c i^2+s i^2=1)
    (a : ∀ i, q*x (next i)=c i*p i-s i*v i)
    (b : ∀ i, q*y (next i)=s i*p i+c i*v i) :
    (∑ i, (‖p i‖^2-‖y i‖^2)) = ∑ i, (‖x i‖^2-‖v i‖^2) := by
  have e (i : I) : ‖x (next i)‖^2+‖y (next i)‖^2=‖p i‖^2+‖v i‖^2 := by
    have k := unitary _ _ (h i) (p i) (v i)
    rwa [← a i,← b i,norm_mul,norm_mul,hq,one_mul,one_mul] at k
  have d := Finset.sum_congr (rfl : (Finset.univ : Finset I) = Finset.univ) (fun i _ => e i)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,
    Equiv.sum_comp next (fun i => ‖x i‖^2), Equiv.sum_comp next (fun i => ‖y i‖^2)] at d
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib]
  linarith

theorem twin {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u v : E)
    (active : 0 < ‖u‖^2+‖v‖^2) :
    ((‖u‖^2-‖v‖^2)/(‖u‖^2+‖v‖^2))^2 +
    ((‖u+v‖^2-‖u-v‖^2)/(‖u+v‖^2+‖u-v‖^2))^2 ≤ 1 := by
  rw [norm_add_sq_real,norm_sub_sq_real]
  have k := abs_real_inner_le_norm u v
  have q := pow_le_pow_left₀ (abs_nonneg _) k 2
  rw [sq_abs] at q
  rw [show ‖u‖^2+2*inner ℝ u v+‖v‖^2+(‖u‖^2-2*inner ℝ u v+‖v‖^2)
    = 2*(‖u‖^2+‖v‖^2) by ring]
  field_simp
  nlinarith only [q]

/-- Monic dispersion relation after clearing q and z. The left cut has p=1. -/
theorem mode (a b q z r : ℂ) (h : a^2+b^2=1) (hb : b ≠ 0) (hq : q ≠ 0) :
    (q*z=a-b*(z*r) ∧ q*r=b+a*(z*r)) ↔
    ((q^2+1)*z=a*q*(z^2+1) ∧ q*b*r=1-a*q*z) := by
  constructor
  · rintro ⟨x,y⟩
    have k : q*b*r=1-a*q*z := by linear_combination b*y+a*x+h
    exact ⟨by linear_combination q*x-z*k, k⟩
  · rintro ⟨d,k⟩
    have x : q*z=a-b*(z*r) := by
      apply mul_left_cancel₀ hq
      linear_combination d+z*k
    exact ⟨x,by apply mul_left_cancel₀ hb; linear_combination k-a*x-h⟩

/-- S=sin ω, t=sin k. On shell the real part of the numerator cancels. -/
theorem speedratio (a b S t : ℝ) (r : ℂ) (hb : 0 < b) (hs : 0 < S)
    (h : S^2=b^2+a^2*t^2) (amp : r.re=0) (im : b*r.im=S-a*t) :
    |a*t/S| < 1 ∧ ‖r‖^2=(1-a*t/S)/(1+a*t/S) := by
  have bound : |a*t| < S := by
    nlinarith [sq_abs (a*t),abs_nonneg (a*t)]
  have lo := (abs_lt.mp bound).1
  have k : 0 < 1+a*t/S := by
    have : -1 < a*t/S := (lt_div_iff₀ hs).mpr (by linarith)
    linarith
  constructor
  · rw [abs_div,abs_of_pos hs,div_lt_iff₀ hs,one_mul]
    exact bound
  · rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,amp,eq_div_iff k.ne']
    field_simp
    have g : b^2*(r.im*r.im)*(S+a*t)=b^2*(S-a*t) := by
      linear_combination (S+a*t)*(b*r.im+S-a*t)*im+(S-a*t)*h
    apply mul_left_cancel₀ (show b^2 ≠ 0 by positivity)
    linear_combination g

theorem endpoints (z : ℝ) :
    ((3*z^2-6*z+3=0 ↔ z=1) ∧
     (3*z^2-8*z+3=0 ↔ z=(4-Real.sqrt 7)/3 ∨ z=(4+Real.sqrt 7)/3)) := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 7)
  have g : 3*z^2-8*z+3=3*(z-(4-Real.sqrt 7)/3)*(z-(4+Real.sqrt 7)/3) := by
    linear_combination h/3
  rw [g,show 3*z^2-6*z+3=3*(z-1)^2 by ring]
  simp [mul_eq_zero,sub_eq_zero]

open Filter Topology

/-- At the edge the forcing columns are the negatives of the coincident
outgoing columns. J inserts the reflected channels with zero transmission
and zero interior entries. The invertibility test itself is external. -/
theorem edge {I : Type} [Fintype I] [DecidableEq I]
    (A : ℝ → Matrix I I ℂ) (B : ℝ → Matrix I I ℂ) (J : Matrix I I ℂ)
    (a : ContinuousAt A 0) (b : ContinuousAt B 0) (ok : (A 0).det ≠ 0)
    (coincide : B 0 = -(A 0 * J)) :
    (A 0)⁻¹ * B 0 = -J ∧
    Tendsto (fun t => (A t)⁻¹ * B t) (𝓝[>] (0:ℝ)) (𝓝 (-J)) := by
  have v : (A 0)⁻¹ * B 0 = -J := by
    rw [coincide,Matrix.mul_neg,Matrix.nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr ok)]
  have h : ContinuousAt (Ring.inverse : ℂ → ℂ) (A 0).det := by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ ok
  have k := (continuousAt_matrix_inv (A 0) h).comp a
  have w := k.mul b
  refine ⟨v, ?_⟩
  rw [← v]
  exact w.continuousWithinAt

end Genesis.TransferPortLaws
