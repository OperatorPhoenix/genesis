import Genesis.SourceLaws

-- Released under MIT + No Capture License (MITNC-1.1) as described in the file LICENSE.

/-! Positive representatives of the two extremal energy-current combinations.
The sign labels a conserved combination and does not prescribe a ray direction. -/
noncomputable section
namespace Genesis.StreamLaws
open Genesis.CarryLaws Genesis.CurrentLaws
variable {I : Type} (s : Equiv.Perm I) (z : Wave I) (w : ℝ)

def avg : Wave I :=
  (fun i => (z.1 (s i)+z.1 (s.symm i))/2,fun i => (z.2 (s i)+z.2 (s.symm i))/2)
def diff : Wave I :=
  (fun i => (time s z).1 i-w*(5/3)*(grad s z).1 i,
   fun i => (time s z).2 i-w*(5/3)*(grad s z).2 i)

theorem commute : avg s (walk s z)=walk s (avg s z) ∧
    diff s (walk s z) w=walk s (diff s z w) := by
  constructor
  · ext i <;> simp [avg,walk,transport,xout,yout] <;> ring
  · unfold diff
    rw [commute_time,commute_grad]
    ext i <;> simp only [walk,transport,xout,yout] <;> ring

def right (i : I) := ((diff s z w).1 i^2+16/25*(avg s z).1 i^2)/2
def left (i : I) := ((diff s z w).2 i^2+16/25*(avg s z).2 i^2)/2
def mass (i : I) := right s z w i+left s z w i
def flux (i : I) := right s z w i-left s z w (s i)

theorem positive_rails (i : I) : 0 ≤ right s z w i ∧ 0 ≤ left s z w i := by
  unfold right left
  constructor <;> positivity

theorem local_balance (i : I) :
    mass s (walk s z) w i=right s z w (s.symm i)+left s z w (s i) := by
  unfold mass right left
  rw [(commute s z w).1,(commute s z w).2]
  simp only [walk,transport,xout,yout]
  ring

theorem continuity (i : I) :
    mass s (walk s z) w i-mass s z w i = flux s z w (s.symm i)-flux s z w i := by
  rw [local_balance]
  simp only [mass,flux,Equiv.apply_symm_apply]
  ring

theorem boundary (j : ℕ → I) (hj : ∀ n, s (j n)=j (n+1)) (n : ℕ) :
    ∑ t ∈ Finset.range n, (mass s (walk s z) w (j (t+1))-mass s z w (j (t+1))) =
      flux s z w (j 0)-flux s z w (j n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,continuity,← hj,Equiv.symm_apply_apply]
    ring

def lap (v : I → ℝ) (i : I) := v (s i)^2+v (s.symm i)^2-2*v i^2

theorem improve (sg : w=1 ∨ w= -1) (i : I) :
    right s z w i = hx s z i-w*(5/3)*(time s z).1 i*(grad s z).1 i+4/25*lap s z.1 i ∧
    left s z w i = hy s z i-w*(5/3)*(time s z).2 i*(grad s z).2 i+4/25*lap s z.2 i := by
  rcases sg with rfl|rfl <;> constructor <;>
    simp only [right,left,hx,hy,diff,avg,grad,lap] <;> ring

variable [Fintype I]
theorem lap_zero (v : I → ℝ) : ∑ i, lap s v i=0 := by
  simp only [lap,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum]
  rw [Equiv.sum_comp s (fun i => v i^2),Equiv.sum_comp s.symm (fun i => v i^2)]
  ring

theorem totals (sg : w=1 ∨ w= -1) :
    ∑ i, mass s z w i = E s z + w*(5/3)*P s z ∧
    ∑ i, flux s z w i = P s z + w*(5/3)*K s z := by
  have f : ∑ i, flux s z w i=∑ i, (right s z w i-left s z w i) := by
    simp only [flux,Finset.sum_sub_distrib,Equiv.sum_comp s (left s z w)]
  rw [f]
  constructor
  · rw [← total]
    simp only [mass,(fun i => (improve s z w sg i).1),(fun i => (improve s z w sg i).2),
      P,dot,mul_assoc,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,lap_zero]
    ring
  · rw [← current]
    simp only [(fun i => (improve s z w sg i).1),(fun i => (improve s z w sg i).2),
      K,stress,mul_assoc,neg_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib,
      Finset.sum_neg_distrib,← Finset.mul_sum,lap_zero]
    ring

theorem speed (sg : w=1 ∨ w= -1) :
    |∑ i, flux s z w i| ≤ 3/5 * ∑ i, mass s z w i := by
  rw [(totals s z w sg).1,(totals s z w sg).2]
  have h : K s z ≤ 9/25 * E s z := by
    rw [stress_energy]
    linarith only [split_energy s z,grad_bound s z]
  have hk : 0 ≤ K s z := by rw [stress_energy]; exact energy_pos _
  have he : 0 ≤ E s z := energy_pos _
  have g := (gram s z).2
  rcases he.eq_or_lt with e|e
  · have p : P s z=0 := by rw [← e] at g; nlinarith
    have k : K s z=0 := by linarith
    rw [← e,p,k]; norm_num
  have a : 0 ≤ 9/25*E s z + 6/5*P s z + K s z := by
    apply nonneg_of_mul_nonneg_right _ e
    nlinarith only [g,sq_nonneg (3/5*E s z+P s z)]
  have b : 0 ≤ 9/25*E s z - 6/5*P s z + K s z := by
    apply nonneg_of_mul_nonneg_right _ e
    nlinarith only [g,sq_nonneg (3/5*E s z-P s z)]
  rcases sg with rfl|rfl <;> apply abs_le.mpr <;> constructor <;> linarith

theorem extremal (v : I → ℝ) (h : ∀ i, v (s (s i))= -v i) :
    let u : Wave I := (v,fun i => v i/2)
    (∀ i, mass s u (-1) i=0) ∧ (∑ i, mass s u 1 i)=2*E s u ∧
    (∑ i, flux s u 1 i)=3/5*(∑ i, mass s u 1 i) := by
  let u : Wave I := (v,fun i => v i/2)
  have p : P s u=3/5*E s u := sharp s v h
  have f (i : I) : mass s u (-1) i=0 := by
    have a : v (s i) = -v (s.symm i) := by simpa using h (s.symm i)
    simp only [mass,right,left,diff,avg,time,grad,u,a]
    ring
  have z := (totals s u (-1) (by simp)).1
  have e : ∑ i, flux s u (-1) i=0 := by
    have m := speed s u (-1) (by simp)
    rw [z,p] at m
    exact abs_nonpos_iff.mp (by linarith)
  rw [(totals s u (-1) (by simp)).2] at e
  refine ⟨f,?_,?_⟩
  · change (∑ i, mass s u 1 i)=2*E s u
    rw [(totals s u 1 (by simp)).1,p]; ring
  · change (∑ i, flux s u 1 i)=3/5*(∑ i, mass s u 1 i)
    rw [(totals s u 1 (by simp)).1,(totals s u 1 (by simp)).2]
    linarith

theorem merger {X Y : Type} (F : X → X) (Q : X → Y)
    (keep : ∀ x, Q (F x)=Q x) (x y : X) (m n : ℕ) (same : F^[m] x=F^[n] y) :
    Q x=Q y := by
  have k (a : X) (t : ℕ) : Q (F^[t] a)=Q a := by
    induction t with
    | zero => rfl
    | succ t ih => rw [Function.iterate_succ_apply',keep,ih]
  rw [← k x m,← k y n,same]

theorem resolved {X Y : Type} (π : X → Y) (q : X → ℝ) :
    (∀ x y, π x=π y → |q x-q y|=0) ↔ ∃ f : Y → ℝ, q=f ∘ π := by
  simp only [abs_eq_zero,sub_eq_zero]
  exact Function.factorsThrough_iff q

/-- Equality at either endpoint of the global speed interval forces
a period-four sign reversal, with the corresponding polarization. -/
theorem saturation (sg : w=1 ∨ w= -1) :
    E s z + w*(5/3)*P s z=0 ↔
    ∀ i, z.1 (s (s i))= -z.1 i ∧ z.2 (s (s i))= -z.2 i ∧
      (3+5*w)*z.1 i+4*z.2 i=0 := by
  rw [← (totals s z w sg).1]
  constructor
  · intro h i
    have n (j : I) : 0 ≤ mass s z w j :=
      add_nonneg (positive_rails s z w j).1 (positive_rails s z w j).2
    have m : mass s z w (s i) ≤ 0 :=
      (Finset.single_le_sum (f := mass s z w) (fun j _ => n j) (Finset.mem_univ (s i))).trans h.le
    unfold mass right left at m
    have a := sq_nonneg ((avg s z).1 (s i))
    have b := sq_nonneg ((avg s z).2 (s i))
    have c := sq_nonneg ((diff s z w).1 (s i))
    have d := sq_nonneg ((diff s z w).2 (s i))
    have x : (avg s z).1 (s i)=0 := by nlinarith only [a,b,c,d,m]
    have y : (avg s z).2 (s i)=0 := by nlinarith only [a,b,c,d,m]
    have r : (diff s z w).1 (s i)=0 := by nlinarith only [a,b,c,d,m]
    simp only [avg,diff,time,grad,Equiv.symm_apply_apply] at x y r
    rcases sg with rfl|rfl <;> refine ⟨?_,?_,?_⟩ <;> linarith only [x,y,r]
  · intro h
    apply Finset.sum_eq_zero
    intro i _
    obtain ⟨a,b,c⟩ := h (s.symm i)
    simp only [Equiv.apply_symm_apply] at a b
    simp only [mass,right,left,diff,avg,time,grad,a,b]
    have e : z.2 (s.symm i) = -(3+5*w)*z.1 (s.symm i)/4 := by linarith only [c]
    rw [e]
    rcases sg with rfl|rfl <;> ring

end Genesis.StreamLaws
