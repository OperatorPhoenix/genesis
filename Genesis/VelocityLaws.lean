import Genesis.CurrentLaws

-- Released under MIT + No Capture License (MITNC-1.1) as described in the file LICENSE.

/-! Free power drift. Ring identities are stated on a common operator
domain, with the inverse and commutations made explicit. -/
noncomputable section
namespace Genesis.VelocityLaws

section algebra
variable {R : Type} [Ring R]

theorem anti (T Z V J G : R) (tz : T*Z+Z*T= -(2*G))
    (j : J*T*T= -1) (comm : T*J=J*T) (g : G*T=T*G) (v : V=J*T*G) :
    T*(Z-V)+(Z-V)*T=0 := by
  have a : T*V= -G := by
    rw [v,← mul_assoc,← mul_assoc,comm,j,neg_one_mul]
  have b : V*T= -G := by
    rw [v,mul_assoc,g,← mul_assoc,j,neg_one_mul]
  rw [mul_sub,sub_mul,a,b]
  calc
    _ = (T*Z+Z*T)+2*G := by noncomm_ring
    _ = 0 := by rw [tz,neg_add_cancel]

theorem corrector (T W U J R₀ B : R)
    (left : U*W=1) (comm : W*(J*T)=J*T*W)
    (j : J*T*T= -1) (r : T*R₀+R₀*T=0)
    (c : (W-T)*R₀=R₀*(W-T)) (b : 2*B= -(J*T*W*R₀)) :
    2*(B-U*B*W)=2*R₀ := by
  have h : U*(J*T*W)=J*T := by rw [← comm,← mul_assoc,left,one_mul]
  have a : W*R₀-R₀*W=T*R₀+T*R₀ := by
    rw [sub_mul,mul_sub] at c
    rw [show R₀*W = W*R₀-T*R₀+R₀*T by rw [c]; abel]
    have s := eq_neg_of_add_eq_zero_left r
    rw [s]
    abel
  calc
    _ = 2*B-U*(2*B)*W := by noncomm_ring
    _ = -(J*T)*(W*R₀-R₀*W) := by
      rw [b,mul_neg,← mul_assoc U,h]
      noncomm_ring
    _ = 2*R₀ := by rw [a,neg_mul,mul_add,← mul_assoc,j]; noncomm_ring

theorem coboundary (T W U J R₀ B half : R)
    (left : U*W=1) (comm : W*(J*T)=J*T*W)
    (j : J*T*T= -1) (r : T*R₀+R₀*T=0)
    (c : (W-T)*R₀=R₀*(W-T)) (b : 2*B= -(J*T*W*R₀)) (d : half*2=1) :
    B-U*B*W=R₀ := by
  have p := congrArg (fun x => half*x) (corrector T W U J R₀ B left comm j r c b)
  simpa only [← mul_assoc,d,one_mul] using p

end algebra

def kernel (j : ℤ) : ℝ := 5/4*(1/9:ℝ)^j.natAbs

theorem green (j : ℤ) :
    41/50*kernel j-9/100*(kernel (j-1)+kernel (j+1)) = if j=0 then 1 else 0 := by
  by_cases h : j=0
  · subst j; norm_num [kernel]
  rw [if_neg h]
  unfold kernel
  rcases lt_or_gt_of_ne h with n|n
  · rw [show (j-1).natAbs=(j+1).natAbs+2 by omega,
      show j.natAbs=(j+1).natAbs+1 by omega,pow_add,pow_add]
    ring
  · rw [show (j+1).natAbs=(j-1).natAbs+2 by omega,
      show j.natAbs=(j-1).natAbs+1 by omega,pow_add,pow_add]
    ring

theorem block :
    9/100*(2*kernel 0-kernel 1-kernel (-1))=1/5 ∧
    6/25*(kernel 0-kernel 1)=4/15 := by norm_num [kernel]

open Filter Topology

theorem drift (m b : ℕ → ℝ) (v : ℝ)
    (h : ∀ n, m (n+1)-m n=v+b n-b (n+1)) (n : ℕ) :
    m n-m 0=n*v+b 0-b n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    linarith only [ih,h n]

theorem velocity (m b : ℕ → ℝ) (v C : ℝ)
    (h : ∀ n, m (n+1)-m n=v+b n-b (n+1)) (bound : ∀ n, |b n| ≤ C) :
    Tendsto (fun n : ℕ => (m n-m 0)/n) atTop (𝓝 v) := by
  have z : Tendsto (fun n : ℕ => (2*C)/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [z.eventually (gt_mem_nhds hε),eventually_gt_atTop (0:ℕ)] with n hn hp
  have p : (0:ℝ)<n := by exact_mod_cast hp
  have e : (m n-m 0)/n-v=(b 0-b n)/n := by
    rw [drift m b v h n]
    field_simp
    ring
  rw [Real.dist_eq,e,abs_div,abs_of_pos p]
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right
    (show |b 0-b n| ≤ 2*C by linarith [abs_sub (b 0) (b n),bound 0,bound n]) p.le) hn

end Genesis.VelocityLaws
