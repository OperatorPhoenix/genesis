import Mathlib

-- Released under MIT + No Capture License (MITNC-1.1) as described in the file LICENSE.

/-! Return through one active cut and the effort of an anti-return.
The norm comparisons concern normalized waves, not consumption of fuel. -/
noncomputable section
namespace Genesis.TurnFloorLaws

def a (h : ℝ) := (3*(1-h^2)+8*h)/(5*(1+h^2))
def c (h : ℝ) := (4*(1-h^2)-6*h)/(5*(1+h^2))

theorem active (h : ℝ) (lo : 0≤h) (hi : h≤33/100) :
    0<a h ∧ 7/25<c h ∧ (a h)^2+(c h)^2=1 := by
  have p : 0<5*(1+h^2) := by positivity
  unfold a c
  refine ⟨(div_pos ?_ p), (lt_div_iff₀ p).mpr ?_, ?_⟩
  · nlinarith
  · nlinarith
  · field_simp; ring

def power (r s x y : ℝ) := (r*x-s*y)^2+(s*x+r*y)^2

theorem first (x l h r s u v : ℝ) (lo : 0≤h) (hi : h≤33/100)
    (live : r^2+s^2=1) (cut : u^2+v^2=1) :
    power r s l (c h*x+a h*0)-power u v l 0=(c h)^2*x^2 ∧
    (7/25)^2*x^2 ≤ (c h)^2*x^2 ∧ c h*x+a h*(-c h*x/a h)=0 := by
  obtain ⟨p,q,_⟩ := active h lo hi
  refine ⟨?_,mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg x),?_⟩
  · unfold power
    linear_combination (l^2+(c h)^2*x^2)*live-l^2*cut
  · field_simp; ring

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def effort (z : ℕ → E) (i : ℕ) := ‖z (i+2)-z i‖^2/4

theorem pair (z : ℕ → E) (N : ℝ) (anti : ∀ i, z (i+4)= -z i)
    (stock : ∀ i, ‖z i‖^2=N) (i : ℕ) : effort z i+effort z (i+2)=N := by
  unfold effort
  rw [show i+2+2=i+4 by omega,anti,neg_sub_left,norm_neg]
  have p := parallelogram_law_with_norm ℝ (z (i+2)) (z i)
  rw [stock,stock] at p
  linarith

theorem eight (z : ℕ → E) (N : ℝ) (anti : ∀ i, z (i+4)= -z i)
    (stock : ∀ i, ‖z i‖^2=N) :
    (∑ i ∈ Finset.range 8, effort z i)=4*N := by
  have f := pair z N anti stock
  have k := f 0
  have l := f 1
  have m := f 4
  have n := f 5
  norm_num [Finset.sum_range_succ] at k l m n ⊢
  linarith

omit [InnerProductSpace ℝ E] in
/-- Apply to the concatenated temporal sum and difference vectors,
with the free counterparts U and V and total squared norm N. -/
theorem floor (S D U V : E) (N : ℝ)
    (s : ‖S‖^2=N/2) (d : ‖D‖^2=N/2)
    (free : ‖U‖^2+‖V‖^2=N) (cap : ‖U‖^2≤9/25*N) :
    (2-7*Real.sqrt 2/5)*N ≤ ‖S-U‖^2+‖D-V‖^2 := by
  have h : ‖D‖=‖S‖ := by nlinarith [norm_nonneg S,norm_nonneg D]
  have a : ‖U‖*‖V‖≤12/25*N := by
    have e : (‖U‖*‖V‖)^2 ≤ (12/25*N)^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr cap)
        (show 0≤16/25*N-‖U‖^2 by linarith [sq_nonneg ‖U‖]),
        congrArg (fun x : ℝ => x*‖U‖^2) free]
    nlinarith [sq_nonneg ‖U‖,sq_nonneg ‖V‖]
  have b : (‖U‖+‖V‖)^2≤49/25*N := by linarith
  have k : 2*‖S‖*(‖U‖+‖V‖) ≤ 7*Real.sqrt 2/5*N := by
    have w : (2*‖S‖*(‖U‖+‖V‖))^2 ≤ (7*Real.sqrt 2/5*N)^2 := by
      rw [mul_pow,mul_pow,s]
      have g := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
      nlinarith [mul_le_mul_of_nonneg_left b (show 0≤N by linarith [sq_nonneg ‖S‖]),
        congrArg (fun x : ℝ => x*N^2) g]
    have p : 0≤N := by linarith [sq_nonneg ‖S‖]
    nlinarith [show 0≤7*Real.sqrt 2/5*N by positivity]
  have lower (x y : E) : (‖x‖-‖y‖)^2 ≤ ‖x-y‖^2 := by
    simpa using pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le x y) 2
  have r := lower D V
  rw [h] at r
  nlinarith [lower S U]

theorem sharp (U V X Y : E) (q N D : ℝ)
    (u : ‖U‖^2=N) (v : ‖V‖^2=N)
    (x : ‖X‖^2=N-D) (y : ‖Y‖^2=N+9/16*D)
    (t : ‖q • U+q • V‖^2=N) (w : ‖(3/5:ℝ) • X+(4/5:ℝ) • Y‖^2=N)
    (i : inner ℝ U Y=0) (j : inner ℝ V X=0) :
    ‖(q • U+q • V)-((3/5:ℝ) • X+(4/5:ℝ) • Y)‖^2 =
      (2-2*q*(3/5+4/5))*N+q*(3/5)*(1-3/4)*D+
      q*(3/5)*‖U-X‖^2+q*(4/5)*‖V-Y‖^2 := by
  simp only [norm_sub_sq_real,t,w,u,v,x,y,inner_add_left,inner_add_right,
    real_inner_smul_left,real_inner_smul_right,i,j]
  ring

theorem peak (H N e : ℝ) (live : 0<N) (p : 0≤H)
    (cap : e ≤ 4*H^2/(1+H^2)*N)
    (floorCost : (2-7*Real.sqrt 2/5)*N ≤ e) :
    5*Real.sqrt 2-7 ≤ H := by
  have k := le_of_mul_le_mul_right (floorCost.trans cap) live
  rw [le_div_iff₀ (by positivity)] at k
  have r := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have s : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have a : 0 ≤ (2+7*Real.sqrt 2/5)*(H^2-(5*Real.sqrt 2-7)^2) := by
    linear_combination k + (-48 + 35*Real.sqrt 2)*r
  have b := nonneg_of_mul_nonneg_right a (by positivity : 0<2+7*Real.sqrt 2/5)
  nlinarith

theorem strict (H N e : ℝ) (live : 0<N) (p : 0≤H)
    (cap : e ≤ 4*H^2/(1+H^2)*N)
    (floorCost : (2-7*Real.sqrt 2/5)*N < e) :
    5*Real.sqrt 2-7 < H := by
  refine lt_of_le_of_ne (peak H N e live p cap floorCost.le) ?_
  intro m
  have h := lt_of_mul_lt_mul_right (floorCost.trans_le cap) live.le
  rw [lt_div_iff₀ (by positivity)] at h
  have r := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have a : 0 < (2+7*Real.sqrt 2/5)*(H^2-(5*Real.sqrt 2-7)^2) := by
    linear_combination h + (-48 + 35*Real.sqrt 2)*r
  rw [m] at a
  simp at a

end Genesis.TurnFloorLaws
