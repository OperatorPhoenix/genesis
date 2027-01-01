import Genesis.CarryLaws

-- Released under MIT + No Capture License (MITNC-1.1) as described in the file LICENSE.

/-! Energy and signed transport on a permutation ring. The centroid
identity includes a coordinate chart hypothesis on occupied links. -/
noncomputable section
namespace Genesis.CurrentLaws
open Genesis.CarryLaws

variable {I : Type} (s : Equiv.Perm I) (z : Wave I)

def walk := transport s.symm s z
def grad : Wave I :=
  (fun i => 3/10*(z.1 (s i)-z.1 (s.symm i)),fun i => 3/10*(z.2 (s i)-z.2 (s.symm i)))
def time : Wave I :=
  (fun i => -(grad s z).1 i - 4/5*z.2 (s i),fun i => (grad s z).2 i + 4/5*z.1 (s.symm i))

theorem commute_grad : grad s (walk s z) = walk s (grad s z) := by
  ext i <;> simp [grad,walk,transport,xout,yout] <;> ring

theorem commute_time : time s (walk s z) = walk s (time s z) := by
  ext i <;> simp [time,grad,walk,transport,xout,yout] <;> ring

def hx (i : I) := ((time s z).1 i ^ 2 + (grad s z).1 i ^ 2 + 16/25*z.1 i ^ 2)/2
def hy (i : I) := ((time s z).2 i ^ 2 + (grad s z).2 i ^ 2 + 16/25*z.2 i ^ 2)/2

theorem positive (i : I) : 0 ≤ hx s z i ∧ 0 ≤ hy s z i := by
  unfold hx hy
  constructor <;> positivity

theorem balance (i : I) :
    hx s (walk s z) i + hy s (walk s z) i = hx s z (s.symm i) + hy s z (s i) := by
  unfold hx hy
  rw [commute_time,commute_grad]
  simp only [walk,transport,xout,yout]
  ring

variable [Fintype I]

def dot (u v : Wave I) := ∑ i, (u.1 i * v.1 i + u.2 i * v.2 i)
def E := energy (time s z)
def P := -dot (time s z) (grad s z)

theorem orthogonal (u v : Wave I) : dot (walk s u) (walk s v) = dot u v := by
  have rot (a b c d : ℝ) : xout a b*xout c d + yout a b*yout c d = a*c+b*d := by
    unfold xout yout; ring
  simp only [dot,walk,transport,rot,Finset.sum_add_distrib]
  rw [Equiv.sum_comp s.symm (fun i => u.1 i*v.1 i),Equiv.sum_comp s (fun i => u.2 i*v.2 i)]

theorem invariant : E s (walk s z) = E s z ∧ P s (walk s z) = P s z := by
  unfold E P
  rw [commute_time,commute_grad,orthogonal]
  exact ⟨conserved _ _ _,rfl⟩

/-- The cross terms telescope because the two streams shift oppositely. -/
theorem split_energy : E s z = energy (grad s z) + 16/25*energy z := by
  let f := fun i => 16/25*z.2 i ^ 2 + 12/25*z.1 i*z.2 i
  let g := fun i => 16/25*z.1 i ^ 2 - 12/25*z.1 i*z.2 i
  have localEq (i : I) :
      (time s z).1 i ^ 2 + (time s z).2 i ^ 2 =
      ((grad s z).1 i ^ 2 + (grad s z).2 i ^ 2) + f (s i) + g (s.symm i) := by
    simp only [time,grad,f,g]
    ring
  unfold E energy
  simp only [localEq,Finset.sum_add_distrib]
  rw [Equiv.sum_comp s f,Equiv.sum_comp s.symm g]
  simp only [f,g,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,mul_assoc]
  ring

theorem total : ∑ i, (hx s z i + hy s z i) = E s z := by
  have eq (i : I) : hx s z i + hy s z i =
      (((time s z).1 i ^ 2 + (time s z).2 i ^ 2) +
        ((grad s z).1 i ^ 2 + (grad s z).2 i ^ 2) +
        16/25*(z.1 i ^ 2 + z.2 i ^ 2))/2 := by unfold hx hy; ring
  simp_rw [eq]
  rw [← Finset.sum_div,Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum]
  change (E s z + energy (grad s z) + 16/25*energy z)/2 = E s z
  linarith only [split_energy s z]

theorem current : ∑ i, (hx s z i - hy s z i) = P s z := by
  have eq (i : I) : hx s z i - hy s z i =
      -((time s z).1 i * (grad s z).1 i + (time s z).2 i * (grad s z).2 i) +
      8/25*(z.1 i^2 + z.2 (s i)^2) - 8/25*(z.1 (s.symm i)^2 + z.2 i^2) := by
    simp only [hx,hy,time]
    ring
  simp_rw [eq]
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_neg_distrib,
    ← Finset.mul_sum,← Finset.mul_sum,Finset.sum_add_distrib (f := fun i => z.1 i ^ 2),
    Finset.sum_add_distrib (f := fun i => z.1 (s.symm i) ^ 2),
    Equiv.sum_comp s (fun i => z.2 i^2),Equiv.sum_comp s.symm (fun i => z.1 i^2)]
  unfold P dot
  ring


theorem energy_pos (u : Wave I) : 0 ≤ energy u := by
  unfold energy
  exact Finset.sum_nonneg fun _ _ => by positivity

/-- Scalar Cauchy for two real rails, derived from the norm of u + t v. -/
theorem cauchy (u v : Wave I) : dot u v ^ 2 ≤ energy u * energy v := by
  have quadratic (t : ℝ) : 0 ≤ energy u + 2*t*dot u v + t^2*energy v := by
    unfold energy dot
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_nonneg
    intro i _
    nlinarith only [sq_nonneg (u.1 i + t*v.1 i),sq_nonneg (u.2 i + t*v.2 i)]
  rcases (energy_pos v).eq_or_lt with h|h
  · rw [← h,mul_zero]
    have z : dot u v = 0 := by
      unfold dot
      refine Finset.sum_eq_zero fun i _ => ?_
      have a : v.1 i ^ 2 + v.2 i ^ 2 ≤ energy v :=
        Finset.single_le_sum (f := fun j => v.1 j ^ 2 + v.2 j ^ 2)
          (fun _ _ => by positivity) (Finset.mem_univ i)
      rw [show v.1 i = 0 by nlinarith [sq_nonneg (v.2 i)],
        show v.2 i = 0 by nlinarith [sq_nonneg (v.1 i)]]
      ring
    rw [z]; norm_num
  · have q := quadratic (-dot u v / energy v)
    field_simp at q
    nlinarith only [q]

theorem mass_bound : 16/25 * E s z * energy z ≤ E s z ^ 2 - P s z ^ 2 := by
  have h : P s z ^ 2 ≤ E s z * energy (grad s z) := by
    unfold P E
    rw [neg_sq]
    exact cauchy _ _
  nlinarith only [h,congrArg (fun q => E s z * q) (split_energy s z)]

theorem grad_bound : energy (grad s z) ≤ 9/25*energy z := by
  have h (a b : ℝ) : (3/10*(a-b))^2 ≤ 9/50*(a^2+b^2) := by
    nlinarith [sq_nonneg (a+b)]
  calc
    energy (grad s z) ≤ ∑ i, (9/50*(z.1 (s i)^2 + z.1 (s.symm i)^2) +
        9/50*(z.2 (s i)^2 + z.2 (s.symm i)^2)) :=
      Finset.sum_le_sum fun i _ => add_le_add (h _ _) (h _ _)
    _ = _ := by
      unfold energy
      simp only [Finset.sum_add_distrib,← Finset.mul_sum]
      rw [Equiv.sum_comp s (fun i => z.1 i^2),Equiv.sum_comp s.symm (fun i => z.1 i^2),
        Equiv.sum_comp s (fun i => z.2 i^2),Equiv.sum_comp s.symm (fun i => z.2 i^2)]
      ring

theorem speed : |P s z| ≤ 3/5 * E s z := by
  have h : E s z ≤ energy z := by linarith only [split_energy s z,grad_bound s z]
  have he : 0 ≤ E s z := energy_pos _
  nlinarith only [he,mass_bound s z,mul_le_mul_of_nonneg_left h he,sq_abs (P s z),abs_nonneg (P s z)]

def reverse (z : Wave I) : Wave I := (z.2,fun i => -z.1 i)

theorem parity : walk s.symm (reverse z) = reverse (walk s z) ∧
    E s.symm (reverse z) = E s z ∧ P s.symm (reverse z) = -P s z := by
  refine ⟨?_,?_,?_⟩
  · ext i <;> simp [walk,transport,xout,yout,reverse] <;> ring
  · unfold E energy
    apply Finset.sum_congr rfl
    intro i _
    simp [time,grad,reverse]
    ring
  · unfold P dot
    rw [neg_neg,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp [time,grad,reverse]
    ring

def moment (f : I → ℝ) := ∑ i, f i * (hx s z i + hy s z i)

/-- No periodic chart can advance by one on every edge. State the
hypothesis only on occupied links, or account for wrap separately. -/
theorem advance (f : I → ℝ)
    (right : ∀ i, hx s z i ≠ 0 → f (s i) = f i + 1)
    (left : ∀ i, hy s z i ≠ 0 → f (s.symm i) = f i - 1) :
    moment s (walk s z) f = moment s z f + P s z := by
  unfold moment
  simp_rw [balance]
  rw [← current,← Finset.sum_add_distrib]
  have a := Equiv.sum_comp s (fun i => f i * hx s z (s.symm i))
  have b := Equiv.sum_comp s.symm (fun i => f i * hy s z (s i))
  simp only [Equiv.symm_apply_apply,Equiv.apply_symm_apply] at a b
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib,← a,← b,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases x : hx s z i = 0 <;> by_cases y : hy s z i = 0 <;>
    simp [x,y,right i,left i] <;> ring


theorem centroid (f : I → ℝ)
    (right : ∀ i, hx s z i ≠ 0 → f (s i) = f i + 1)
    (left : ∀ i, hy s z i ≠ 0 → f (s.symm i) = f i - 1) (he : 0 < E s z) :
    moment s (walk s z) f / E s (walk s z) - moment s z f / E s z = P s z / E s z ∧
    |P s z / E s z| ≤ 3/5 := by
  rw [advance s z f right left,(invariant s z).1,add_div,abs_div,abs_of_pos he]
  exact ⟨by ring,(div_le_iff₀ he).mpr (speed s z)⟩

omit [Fintype I] in
theorem square : time s (time s z) =
    grad s (grad s z) - (16/25 : ℝ) • z := by
  ext i <;> simp [time,grad] <;> ring

def sign (v : Wave I) : Wave I := (v.1,fun i => -v.2 i)

omit [Fintype I] in
theorem anti : time s (sign z) + sign (time s z) = (-2:ℝ) • grad s z := by
  ext i <;> simp [time,grad,sign] <;> ring

theorem shift (f g : I → ℝ) :
    ∑ i, f (s i) * g i = ∑ i, f i * g (s.symm i) := by
  simpa using Equiv.sum_comp s (fun i => f i * g (s.symm i))

theorem skew (v : Wave I) : dot (grad s z) v = -dot z (grad s v) ∧
    dot (time s z) v = -dot z (time s v) := by
  have scalar (f g : I → ℝ) :
      (∑ i, 3/10*(f (s i)-f (s.symm i))*g i) = -∑ i, f i*(3/10*(g (s i)-g (s.symm i))) := by
    simp only [mul_assoc,sub_mul,← Finset.mul_sum,Finset.sum_sub_distrib]
    rw [shift s,shift s.symm]
    simp only [Equiv.symm_symm]
    simp_rw [show ∀ i, f i * (3/10*(g (s i)-g (s.symm i))) =
      3/10*(f i*g (s i) - f i*g (s.symm i)) from fun i => by ring]
    rw [← Finset.mul_sum,Finset.sum_sub_distrib]
    ring
  constructor
  · simp only [dot,grad,Finset.sum_add_distrib,scalar]
    ring
  · unfold dot
    simp only [time,Finset.sum_add_distrib,sub_mul,add_mul,mul_sub,mul_add,
      neg_mul,mul_neg,Finset.sum_sub_distrib,Finset.sum_neg_distrib]
    have cross (k : Equiv.Perm I) (f g : I → ℝ) :
        (∑ i, 4/5*f (k i)*g i) = ∑ i, f i*(4/5*g (k.symm i)) := by
      simp_rw [mul_assoc,← Finset.mul_sum,shift k]
      simp_rw [show ∀ i, f i * (4/5*g (k.symm i)) =
        4/5*(f i*g (k.symm i)) from fun i => by ring]
      rw [Finset.mul_sum]
    rw [cross s,cross s.symm]
    simp only [Equiv.symm_symm,grad,scalar]
    ring


/-- Equality in the speed bound on a quarter-wave pattern. -/
theorem sharp (v : I → ℝ) (h : ∀ i, v (s (s i)) = -v i) :
    let w : Wave I := (v,fun i => v i/2)
    P s w = 3/5 * E s w := by
  dsimp only
  unfold P E dot energy
  rw [← Finset.sum_neg_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have e : v (s i) = -v (s.symm i) := by simpa using h (s.symm i)
  simp only [time,grad,e]
  ring

theorem carried (h : energy z ≤ 1/100) (n : ℕ) :
    (step s.symm s)^[n] (encode z) = encode ((walk s)^[n] z) ∧
    E s ((walk s)^[n] z) = E s z ∧ P s ((walk s)^[n] z) = P s z := by
  refine ⟨(forever s.symm s z h n).1,?_⟩
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply',(invariant s _).1,(invariant s _).2]
    exact ih

end Genesis.CurrentLaws
