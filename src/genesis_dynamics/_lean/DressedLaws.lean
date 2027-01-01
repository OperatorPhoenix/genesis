import Genesis.VelocityLaws
import Mathlib

-- Released under MIT + No Capture License (MITNC-1.1) as described in the file LICENSE.

/-! Power-centroid corrections through arbitrary sitewise power-preserving
turns. No conservation for the driven velocity is assumed. -/
noncomputable section
namespace Genesis.DressedLaws
open Finset

theorem square {E : Type} [Ring E] (L J W U R : E)
    (h : L*L= -J) (a : R*L= -(L*R)) (b : R*W=U*R)
    (c : W*L=L*W) (u : W*U=1) :
    (-(L*W*R))*(-(L*W*R)) = J*(R*R) := by
  rw [neg_mul_neg,← mul_assoc,← mul_assoc,mul_assoc (L*W) R L,a,
    mul_neg,neg_mul,neg_mul,← mul_assoc (L*W) L R,mul_assoc _ R W,b]
  simp only [← mul_assoc]
  rw [mul_assoc L W L,c,← mul_assoc L L,h,mul_assoc _ W U,u]
  simp [mul_assoc]

theorem anti {E : Type} [Ring E] (L W R V : E) (a : R*V= -(V*R))
    (c : W*V=V*W) (l : L*V=V*L) :
    (-(L*W*R))*V= -(V*(-(L*W*R))) := by
  rw [neg_mul,mul_assoc (L*W),a,mul_neg,neg_neg,mul_neg,neg_neg,
    ← mul_assoc,mul_assoc L,c,← mul_assoc,l]
  simp only [mul_assoc]

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

theorem impulse (Q : X →ₗ[ℝ] X) (sym : ∀ x y, inner ℝ (Q x) y=inner ℝ x (Q y))
    (z w : X) :
    inner ℝ (z-w) (Q (z+w)) = inner ℝ z (Q z)-inner ℝ w (Q w) := by
  rw [map_add,inner_sub_left,inner_add_right,inner_add_right,
    ← sym w z,real_inner_comm z (Q w)]
  ring

/-- C denotes 2b times the endpoint operator. -/
theorem envelope (V C : X →ₗ[ℝ] X) (a t : ℝ)
    (v : ∀ x y, inner ℝ (V x) y=inner ℝ x (V y))
    (c : ∀ x y, inner ℝ (C x) y=inner ℝ x (C y))
    (flip : ∀ x, V (C x)= -C (V x))
    (cc : ∀ x, C (C x)=x-V (V x)-(V (V x)-V (V (V (V x)))))
    (bound : ∀ x, ‖V x‖ ≤ a*‖x‖) (h : t^2=2-a^2) (x : X) :
    |inner ℝ x (C x)| + |t*inner ℝ x (V x)| ≤ ‖x‖^2 := by
  have cross : inner ℝ (C x) (V x)=0 := by
    have k := v (C x) x
    rw [flip,inner_neg_left,c,real_inner_comm (C x) (V x)] at k
    linarith
  have s : ‖C x‖^2=‖x‖^2-2*‖V x‖^2+‖V (V x)‖^2 := by
    have k := c x (C x)
    rw [cc,inner_sub_right,inner_sub_right,inner_sub_right,← v x (V x),
      ← v x (V (V (V x))),← v (V x) (V (V x))] at k
    simp only [real_inner_self_eq_norm_sq] at k
    linarith
  have aux (r : ℝ) (p : r^2=t^2) : |inner ℝ x (C x)+r*inner ℝ x (V x)| ≤ ‖x‖^2 := by
    have k : ‖C x+r • V x‖ ≤ ‖x‖ := by
      apply le_of_sq_le_sq _ (norm_nonneg _)
      rw [norm_add_sq_real,real_inner_smul_right,cross,norm_smul,Real.norm_eq_abs,
        mul_pow,sq_abs,p,h,s]
      linarith only [pow_le_pow_left₀ (norm_nonneg _) (bound (V x)) 2]
    have g := abs_real_inner_le_norm x (C x+r • V x)
    rw [inner_add_right,real_inner_smul_right] at g
    exact g.trans (by rw [sq];gcongr)
  have k := abs_le.mp (aux t rfl)
  have l := abs_le.mp (aux (-t) (by ring))
  rw [neg_mul] at l
  rw [abs_eq_max_neg,abs_eq_max_neg]
  grind

theorem history (M B V I J : ℕ → ℝ)
    (h : ∀ i, M (i+1)+B (i+1)-(M i+B i)=V i+J i)
    (k : ∀ i, V (i+1)-V i=I i) (n : ℕ) :
    M n+B n-(M 0+B 0)=n*V 0+∑ i ∈ range n, (J i+((n:ℝ)-1-i)*I i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have p := sum_range_sub V n
    simp_rw [k] at p
    have e (i : ℕ) : J i+((n:ℝ)+1-1-i)*I i=(J i+((n:ℝ)-1-i)*I i)+I i := by ring
    rw [sum_range_succ,Nat.cast_succ,sum_congr (rfl : range n=range n)
      (fun i _ => e i),sum_add_distrib,p]
    linarith [h n]

theorem interpolate (X t : Fin 3 → ℝ) (c v E : ℝ)
    (p : t 0 ≤ t 1) (q : t 1 ≤ t 2) (k : t 0 < t 2)
    (h : ∀ i, |X i-(c+v*t i)| ≤ E) :
    |X 1-((t 2-t 1)*X 0+(t 1-t 0)*X 2)/(t 2-t 0)| ≤ 2*E := by
  have a := sub_nonneg.mpr p
  have b := sub_nonneg.mpr q
  have d := sub_pos.mpr k
  have l := abs_le.mp (h 0)
  have m := abs_le.mp (h 1)
  have r := abs_le.mp (h 2)
  rw [abs_le]
  constructor
  · rw [le_sub_comm,div_le_iff₀ d]
    linarith only [mul_le_mul_of_nonneg_left l.2 b,mul_le_mul_of_nonneg_left r.2 a,
      mul_le_mul_of_nonneg_left m.1 d.le]
  · rw [sub_le_comm,le_div_iff₀ d]
    linarith only [mul_le_mul_of_nonneg_left l.1 b,mul_le_mul_of_nonneg_left r.1 a,
      mul_le_mul_of_nonneg_left m.2 d.le]

theorem free (X B : ℕ → ℝ) (v : ℝ) (h : ∀ i, X (i+1)-X i=v+B i-B (i+1))
    (b : ∀ i, |B i| ≤ 5/8) (i j k : ℕ) (p : i ≤ j) (q : j ≤ k) (r : i < k) :
    |X j-(((k:ℝ)-j)*X i+((j:ℝ)-i)*X k)/((k:ℝ)-i)| ≤ 5/4 := by
  have a (n : ℕ) : |X n-(X 0+B 0+v*n)| ≤ 5/8 := by
    rw [show X n-(X 0+B 0+v*n)= -B n by
      linarith only [Genesis.VelocityLaws.drift X B v h n],abs_neg]
    exact b n
  have m := interpolate ![X i,X j,X k] ![(i:ℝ),j,k] (X 0+B 0) v (5/8)
    (by simpa using p) (by simpa using q) (by simpa using r)
    (by intro n; fin_cases n <;> exact a _)
  norm_num at m
  exact m

theorem balance (V B : X →ₗ[ℝ] X)
    (v : ∀ x y, inner ℝ (V x) y=inner ℝ x (V y))
    (b : ∀ x y, inner ℝ (B x) y=inner ℝ x (B y))
    (z w y : X) (m n : ℝ)
    (freeV : inner ℝ w (V w)=inner ℝ z (V z))
    (freeM : n-m=inner ℝ z (V z)+inner ℝ z (B z)-inner ℝ w (B w)) :
    inner ℝ y (V y)-inner ℝ z (V z)=inner ℝ (y-w) (V (y+w)) ∧
    n+inner ℝ y (B y)-(m+inner ℝ z (B z)) =
      inner ℝ z (V z)+inner ℝ (y-w) (B (y+w)) := by
  rw [impulse V v,impulse B b,freeV]
  exact ⟨rfl,by linarith⟩

/-- Allow errors on all three readings. The maximal possible chord
deviation grows by at most twice the uniform measurement error. -/
theorem observed (X t : Fin 3 → ℝ) (c v ε : ℝ)
    (p : t 0 ≤ t 1) (q : t 1 ≤ t 2) (k : t 0 < t 2)
    (h : ∀ i, |X i-(c+v*t i)| ≤ 5/8+ε) :
    |X 1-((t 2-t 1)*X 0+(t 1-t 0)*X 2)/(t 2-t 0)| ≤ 5/4+2*ε := by
  linarith only [interpolate X t c v (5/8+ε) p q k h]

end Genesis.DressedLaws
