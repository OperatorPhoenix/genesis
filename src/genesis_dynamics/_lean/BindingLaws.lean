import Genesis.VirialLaws
import Genesis.StreamLaws

-- Released under MIT + No Capture License (MITNC-1.1) as described in the file LICENSE.

/-! Translation-invariant test for a proposed bound return.
The two currents are measured inputs. A free release is a separate
assumption with matched charges. -/
noncomputable section
namespace Genesis.BindingLaws

def drift (e p m b : ℝ) := e*b-p*m

theorem origin (e p m b d : ℝ) : drift e p (m+d*e) (b+d*p) = drift e p m b := by
  unfold drift; ring

theorem streams (a r l u v : ℝ) :
    drift (r+l) (a*(r-l)) (r*u+l*v) (a*(r*u-l*v))=2*a*r*l*(u-v) := by
  unfold drift; ring

def average (e p k : ℝ) (U L : ℕ → ℝ) (n : ℕ) :=
  (∑ i ∈ Finset.range n, (e*(L i-k)-p*(U i-p))) / n

structure Return (e p : ℝ) (M B U L : ℕ → ℝ) (n : ℕ) : Prop where
  energy : ∀ i < n, M (i+1)=M i+U i
  momentum : ∀ i < n, B (i+1)=B i+L i
  translated : ∃ d, M n=M 0+d*e ∧ B n=B 0+d*p

variable {e p : ℝ} {M B U L : ℕ → ℝ} {n : ℕ}

theorem telescope (m : ∀ i < n, M (i+1)=M i+U i) (b : ∀ i < n, B (i+1)=B i+L i)
    (e p : ℝ) : ∑ i ∈ Finset.range n, (e*L i-p*U i) =
      drift e p (M n) (B n) - drift e p (M 0) (B 0) := by
  rw [← Finset.sum_range_sub (fun i => drift e p (M i) (B i))]
  apply Finset.sum_congr rfl
  intro i h
  have t := Finset.mem_range.mp h
  rw [m i t,b i t]
  unfold drift; ring

theorem zero_sum (h : Return e p M B U L n) :
    ∑ i ∈ Finset.range n, (e*L i-p*U i)=0 := by
  obtain ⟨d,r,s⟩ := h.translated
  rw [telescope h.energy h.momentum,r,s,origin,sub_self]

theorem compensation (h : Return e p M B U L n) (hn : 0 < n) (k : ℝ) :
    average e p k U L n= -(e*k-p^2) := by
  have d (i : ℕ) : e*(L i-k)-p*(U i-p) = e*L i-p*U i-(e*k-p^2) := by ring
  unfold average
  simp_rw [d]
  rw [Finset.sum_sub_distrib,zero_sum h,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  field_simp
  ring

open Genesis.CarryLaws Genesis.CurrentLaws Genesis.VirialLaws
variable {ι : Type} [Fintype ι] (s : Equiv.Perm ι) (z : Wave ι)

theorem calibration (h : Return e p M B U L n) (hn : 0 < n)
    (he : e=E s z) (hp : p=P s z) (N : ℝ) (hnorm : N=energy z) :
    average e p (e-16/25*N) U L n = -(E s z*K s z-P s z^2) := by
  rw [compensation h hn,he,hp,hnorm,← integrated]
  ring

theorem release (h : Return e p M B U L n) (hn : 0 < n)
    (he : e=E s z) (hp : p=P s z) (N : ℝ) (hnorm : N=energy z)
    (i : ι) (alive : z.1 i≠0 ∨ z.2 i≠0) (vac : z.1 (s (s i))=0 ∧ z.2 (s (s i))=0) :
    average e p (e-16/25*N) U L n < 0 := by
  rw [calibration s z h hn he hp N hnorm]
  exact neg_neg_of_pos (strict s z i alive vac)

theorem prediction (h : Return e p M B U L n) (hn : 0 < n)
    (he : e=E s z) (hp : p=P s z) (N : ℝ) (hnorm : N=energy z)
    (f : ι → ℝ) (t : ℕ) (ch : ∀ i < t, Chart s ((walk s)^[i] z) f) :
    let v := (walk s)^[t] z
    E s v*M2 s v f-moment s v f^2 =
      E s z*M2 s z f-moment s z f^2 +
      2*t*(E s z*Genesis.VirialLaws.B s z f-P s z*moment s z f) -
      (t:ℝ)^2*average e p (e-16/25*N) U L n := by
  dsimp only
  rw [calibration s z h hn he hp N hnorm,variance s z f t ch]
  ring

end Genesis.BindingLaws
