import Genesis.VelocityLaws

-- Released under MIT + No Capture License (MITNC-1.1) as described in the file LICENSE.

/-! Localized scattering in an operator norm. The projection hypotheses encode
separation of the output interval and its translates. -/
noncomputable section
namespace Genesis.ScatterBoundLaws
open Finset
variable {E : Type} [NormedRing E]

theorem block (f : ℕ → ℕ → E) (n : ℕ) :
    (∑ i ∈ range n, ∑ j ∈ range n, (f i j-f i (j+1)-(f (i+1) j-f (i+1) (j+1)))) =
    f 0 0-f 0 n-(f n 0-f n n) := by
  have aux (g : ℕ → E) : (∑ i ∈ range n, (g i-g (i+1))) = g 0-g n := by
    rw [← neg_sub (g n), ← sum_range_sub g, ← sum_neg_distrib]
    simp only [neg_sub]
  exact by
    simp_rw [show ∀ i, (∑ j ∈ range n, (f i j-f i (j+1)-(f (i+1) j-f (i+1) (j+1)))) =
      (f i 0-f i n)-(f (i+1) 0-f (i+1) n) from fun i => by
        rw [sum_sub_distrib,aux (f i),aux (f (i+1))]]
    exact aux (fun i => f i 0-f i n)

theorem sandwich (t u x : E) (h : ‖t‖ ≤ 1) (k : ‖u‖ ≤ 1) :
    ‖t*x*u‖ ≤ ‖x‖ := by
  calc
    _ ≤ ‖t*x‖ * ‖u‖ := norm_mul_le _ _
    _ ≤ ‖t*x‖ := mul_le_of_le_one_right (norm_nonneg _) k
    _ ≤ ‖t‖ * ‖x‖ := norm_mul_le _ _
    _ ≤ _ := mul_le_of_le_one_left (norm_nonneg _) h

def tile (t l d : E) (i j : ℕ) := t^i*(t^j*d*t^j)*l^i

theorem cell (t l d : E) (hl : t*l=1) (hr : l*t=1) (i j : ℕ) :
    tile t l d i j-tile t l d i (j+1)-
      (tile t l d (i+1) j-tile t l d (i+1) (j+1)) =
    tile t l (t*((t+l)*d-d*(t+l))) i j := by
  have push (n : ℕ) : t^n*t=t*t^n := by rw [← pow_succ, pow_succ']
  have pull (n : ℕ) : t^n*l=l*t^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ,mul_assoc,hl,mul_one,← mul_assoc,← ih,mul_assoc]
      rw [hr,mul_one]
  unfold tile
  rw [pow_succ t i,pow_succ' l i,pow_succ t j]
  have e (x : E) : t*(t^j*x*t^j)*l = t^j*(t*x*l)*t^j := by
    rw [← mul_assoc,← mul_assoc,← push j]
    simp only [mul_assoc, pull]
  have eq : t^j*t*d*(t^j*t)=t^j*(t*d*t)*t^j := by
    rw [push j]
    simp only [mul_assoc]
    rw [← mul_assoc, ← push j, mul_assoc]
  rw [eq,show t*((t+l)*d-d*(t+l))=d-t*d*t-(t*d*l-t*(t*d*t)*l) by
    rw [show t*(t*d*t)*l=t*t*d by rw [← mul_assoc, mul_assoc _ t l, hl,mul_one,mul_assoc]]
    rw [mul_sub,add_mul,mul_add d,mul_add,← mul_assoc t l,hl]
    noncomm_ring]
  simp only [mul_sub, sub_mul, ← e]
  noncomm_ring

theorem window (t l d p : E) (n : ℕ) (hl : t*l=1) (hr : l*t=1)
    (ht : ‖t‖ ≤ 1) (hk : ‖l‖ ≤ 1) (hp : ‖p‖ ≤ 1)
    (keep : p*d=d) (kill : p*(t^n*d)=0) (far : p*(t^(n+n)*d)=0) :
    ‖d‖ ≤ (n:ℝ)^2 * ‖(t+l)*d-d*(t+l)‖ := by
  let x := t*((t+l)*d-d*(t+l))
  have a := block (tile t l d) n
  simp_rw [cell t l d hl hr] at a
  have k : p*(∑ i ∈ range n, ∑ j ∈ range n, tile t l x i j)=d := by
    unfold x
    rw [a]
    unfold tile
    simp only [pow_zero,one_mul,mul_one,mul_sub,keep,← mul_assoc,
      show p*t^n*d=0 by rw [mul_assoc,kill],
      show p*t^n*t^n*d=0 by rw [mul_assoc p,← pow_add,mul_assoc,far],
      zero_mul,sub_zero]
  have s (a b y : E) (h : ‖a‖ ≤ 1) (g : ‖b‖ ≤ 1) (m : ℕ) :
      ‖a^m*y*b^m‖ ≤ ‖y‖ := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ' a,pow_succ b, mul_assoc a, ← mul_assoc, mul_assoc a]
      exact (sandwich _ _ _ h g).trans ih
  have one (i j : ℕ) : ‖tile t l x i j‖ ≤ ‖(t+l)*d-d*(t+l)‖ :=
    (s t l _ ht hk i).trans ((s t t _ ht ht j).trans
      ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ht)))
  calc
    ‖d‖ = ‖p*(∑ i ∈ range n, ∑ j ∈ range n, tile t l x i j)‖ := by rw [k]
    _ ≤ ‖∑ i ∈ range n, ∑ j ∈ range n, tile t l x i j‖ :=
      (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hp)
    _ ≤ ∑ _i ∈ range n, ∑ _j ∈ range n, ‖(t+l)*d-d*(t+l)‖ :=
      norm_sum_le_of_le _ (fun i _ => norm_sum_le_of_le _ (fun j _ => one i j))
    _ = _ := by simp [sq,mul_assoc]

variable [NormedAlgebra ℝ E]

theorem upper (H V U L : E) (a b : ℝ)
    (h : ‖H‖ ≤ 1) (v : ‖V‖ ≤ a) (unit : U*L=1) (u : ‖U‖ ≤ 1)
    (left : H*(V*V)=H-b^2 • (1:E)) (right : V*V*H=H-b^2 • (1:E)) :
    b^2*‖H*U-U*H‖ ≤ 2*a*‖L*V*U-V‖ := by
  have ident : H*(V*V*U-U*(V*V))*H=b^2 • (H*U-U*H) := by
    rw [mul_sub, ← mul_assoc H (V*V), left, sub_mul,
      mul_assoc H (U*(V*V)),mul_assoc U (V*V) H,right]
    simp only [sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,smul_sub,mul_assoc]
    abel
  have q : ‖V*U-U*V‖ ≤ ‖L*V*U-V‖ := by
    calc
      _ = ‖U*(L*V*U-V)‖ := by rw [mul_sub,← mul_assoc,← mul_assoc,unit,one_mul]
      _ ≤ _ := (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) u)
  calc
    _ = ‖H*(V*V*U-U*(V*V))*H‖ := by
      rw [ident,norm_smul,Real.norm_of_nonneg (sq_nonneg b)]
    _ ≤ ‖V*V*U-U*(V*V)‖ := sandwich _ _ _ h h
    _ = ‖V*(V*U-U*V)+(V*U-U*V)*V‖ := by congr 1; noncomm_ring
    _ ≤ ‖V*(V*U-U*V)‖+‖(V*U-U*V)*V‖ := norm_add_le _ _
    _ ≤ a*‖L*V*U-V‖+‖L*V*U-V‖*a :=
      add_le_add ((norm_mul_le _ _).trans (mul_le_mul v q (norm_nonneg _) ((norm_nonneg _).trans v)))
        ((norm_mul_le _ _).trans (mul_le_mul q v (norm_nonneg _) (norm_nonneg _)))
    _ = _ := by ring

theorem obstruction (t l p H V U L : E) (n : ℕ) (a b c : ℝ) (ha : 0 < a)
    (hl : t*l=1) (hr : l*t=1) (ht : ‖t‖ ≤ 1) (hk : ‖l‖ ≤ 1) (hp : ‖p‖ ≤ 1)
    (keep : p*(U-1)=U-1) (kill : p*(t^n*(U-1))=0) (far : p*(t^(n+n)*(U-1))=0)
    (stencil : H=c • (1:E)-(a^2/4) • (t+l))
    (h : ‖H‖ ≤ 1) (v : ‖V‖ ≤ a) (unit : U*L=1) (u : ‖U‖ ≤ 1)
    (left : H*(V*V)=H-b^2 • (1:E)) (right : V*V*H=H-b^2 • (1:E)) :
    a*b^2*‖U-1‖ ≤ 8*(n:ℝ)^2*‖L*V*U-V‖ := by
  have w := window t l (U-1) p n hl hr ht hk hp keep kill far
  have q := upper H V U L a b h v unit u left right
  have e : U*H-H*U=(a^2/4) • ((t+l)*(U-1)-(U-1)*(t+l)) := by
    rw [stencil]
    simp only [mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,one_mul,mul_one,smul_sub]
    abel
  rw [norm_sub_rev,e,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ a^2/4)] at q
  apply le_of_mul_le_mul_left _ ha
  linarith only [mul_le_mul_of_nonneg_left w (show 0 ≤ a^2*b^2 by positivity),
    mul_le_mul_of_nonneg_left q (sq_nonneg (n:ℝ))]

end Genesis.ScatterBoundLaws
