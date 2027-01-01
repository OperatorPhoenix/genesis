import Genesis.CurrentLaws
import Genesis.ReferenceLaws

-- Released under MIT + No Capture License (MITNC-1.1) as described in the file LICENSE.

/-! Source blindness in a homogeneous normalized real walk. These
identities concern the reduced active regime. They do not construct
a stationary medium or assume a gravitational interpretation. -/
noncomputable section
namespace Genesis.SourceLaws
open Genesis.ReferenceLaws

abbrev State := ℤ → Pair
def rotate (a b : ℝ) (v : Pair) : Pair := (a*v.1-b*v.2,b*v.1+a*v.2)
def flip (a b : ℝ) (v : Pair) : Pair := (a*v.1+b*v.2,b*v.1-a*v.2)
def W (a b : ℝ) (z : State) (i : ℤ) := rotate a b ((z (i-1)).1,(z (i+1)).2)
def D (a : ℝ) (z : State) (i : ℤ) : Pair :=
  (a/2*((z (i+1)).1-(z (i-1)).1),a/2*((z (i+1)).2-(z (i-1)).2))
def T (a b : ℝ) (z : State) (i : ℤ) : Pair :=
  (-(D a z i).1-b*(z (i+1)).2,(D a z i).2+b*(z (i-1)).1)
def E (a b : ℝ) (z : State) (i : ℤ) := norm2 (T a b z i)
def P (a b : ℝ) (z : State) (i : ℤ) :=
  -((T a b z i).1*(D a z i).1 + (T a b z i).2*(D a z i).2)

def stripe (s : ℤ → ℝ) (v : Pair) : State := fun i => (s i*v.1,s i*v.2)
def pattern (s : ℤ → ℝ) := (∀ i, s i ^ 2 = 1) ∧ (∀ i, s (i+1) = -s (i-1))
def exampleSign (i : ℤ) : ℝ := if i%4 < 2 then 1 else -1

theorem available : pattern exampleSign := by
  constructor
  · intro i; unfold exampleSign; split <;> norm_num
  · intro i; unfold exampleSign; split_ifs <;> norm_num <;> omega

variable {a b : ℝ} {s : ℤ → ℝ}

theorem involution (h : a^2+b^2=1) (v : Pair) : flip a b (flip a b v) = v := by
  ext <;> simp only [flip] <;>
    nlinarith only [congrArg (fun q => q*v.1) h,congrArg (fun q => q*v.2) h]

theorem one (hs : pattern s) (v : Pair) :
    W a b (stripe s v) = stripe (fun i => s (i-1)) (flip a b v) := by
  ext i <;> simp only [W,rotate,stripe,flip,hs.2] <;> ring

theorem shifted (hs : pattern s) : pattern (fun i => s (i-1)) := by
  refine ⟨fun i => hs.1 _,fun i => ?_⟩
  simpa only [show ∀ i : ℤ, i+1-1 = i by intro; omega,
    show ∀ i : ℤ, i-1+1 = i by intro; omega] using hs.2 (i-1)

theorem two (h : a^2+b^2=1) (hs : pattern s) (v : Pair) :
    W a b (W a b (stripe s v)) = -stripe s v := by
  rw [one hs,one (shifted hs),involution h]
  ext i
  all_goals
    have e := hs.2 (i-1)
    rw [show i-1+1=i by omega] at e
    simp [stripe,show s (i-1-1) = -s i by linarith]

def momentum (a b : ℝ) (v : Pair) := a*(a*(v.1^2-v.2^2)+2*b*v.1*v.2)

theorem reading (h : a^2+b^2=1) (hs : pattern s) (v : Pair) (i : ℤ) :
    norm2 (stripe s v i) = norm2 v ∧
    T a b (stripe s v) i = W a b (stripe s v) i ∧
    E a b (stripe s v) i = norm2 v ∧ P a b (stripe s v) i = momentum a b v := by
  have e : T a b (stripe s v) i = W a b (stripe s v) i := by
    ext <;> simp only [W,rotate,T,D,stripe,hs.2] <;> ring
  refine ⟨by simp [norm2,stripe,mul_pow,hs.1],e,?_,?_⟩
  · rw [E,e,one hs]
    simp only [norm2,stripe,mul_pow,hs.1,one_mul,flip]
    nlinarith only [congrArg (fun q => q*(v.1^2+v.2^2)) h]
  · rw [P,e,one hs]
    simp only [D,stripe,hs.2,flip,momentum]
    linear_combination (a*(a*(v.1^2-v.2^2)+2*b*v.1*v.2)) * hs.1 (i-1)

theorem uniform (h : a^2+b^2=1) (v : Pair) (t : ℕ) (i : ℤ) :
    let z := (W a b)^[t] (fun _ => v)
    norm2 (z i) = norm2 v ∧ E a b z i = b^2 * norm2 v ∧ P a b z i = 0 := by
  induction t generalizing v with
  | zero => simp [E,P,T,D,norm2]; ring
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    have e : W a b (fun _ => v) = fun _ => rotate a b v := rfl
    have k : norm2 (rotate a b v) = norm2 v := by
      simp only [rotate,norm2]
      nlinarith only [congrArg (fun q => q*(v.1^2+v.2^2)) h]
    rw [e,← k]
    exact ih _


theorem stripe_history (h : a^2+b^2=1) (hs : pattern s) (v : Pair) (t : ℕ) (i : ℤ) :
    let z := (W a b)^[t] (stripe s v)
    norm2 (z i) = norm2 v ∧ E a b z i = norm2 v ∧ P a b z i = momentum a b v := by
  induction t generalizing v s with
  | zero =>
    obtain ⟨e,_,u,p⟩ := reading h hs v i
    exact ⟨e,u,p⟩
  | succ t ih =>
    have k : norm2 (flip a b v) = norm2 v := by
      simp only [flip,norm2]
      nlinarith only [congrArg (fun q => q*(v.1^2+v.2^2)) h]
    have f : momentum a b (flip a b v) = momentum a b v := by
      simp only [momentum,flip]
      linear_combination (a*(a*(v.1^2-v.2^2)+2*b*v.1*v.2)) * h
    rw [Function.iterate_succ_apply,one hs]
    simpa only [k,f] using ih (shifted hs) (flip a b v)

def plus (a b d : ℝ) : Pair := (d*(1+a),d*b)
def minus (a b d : ℝ) : Pair := (-d*b,d*(1+a))

theorem extremes (h : a^2+b^2=1) (d : ℝ) :
    norm2 (minus a b d) = norm2 (plus a b d) ∧
    momentum a b (plus a b d) = a * norm2 (plus a b d) ∧
    momentum a b (minus a b d) = -a * norm2 (plus a b d) := by
  simp only [minus,plus,norm2,momentum]
  refine ⟨by ring,?_,?_⟩
  · linear_combination (a*d^2*(1+a))*h
  · linear_combination -(a*d^2*(1+a))*h

/-- Arbitrary update, including a nonlinear medium with internal state.
The *only* dependence on the wave allowed here is via pointwise power. -/
theorem blind {M : Type} (update : M → (ℤ → ℝ) → M) (u v : ℕ → M)
    (same : u 0 = v 0) (w z : ℕ → State)
    (left : ∀ t, u (t+1) = update (u t) (fun j => norm2 (w t j)))
    (right : ∀ t, v (t+1) = update (v t) (fun j => norm2 (z t j)))
    (eq : ∀ t j, norm2 (w t j) = norm2 (z t j)) : u = v := by
  funext t
  induction t with
  | zero => exact same
  | succ t ih => rw [left,right,ih]; simp_rw [eq]

/-- Flux of signed momentum. -/
def stress (a b : ℝ) (z : State) (i : ℤ) :=
  -(T a b z i).1*(D a z i).1 + (T a b z i).2*(D a z i).2

def density (a b : ℝ) (z : State) (i : ℤ) :=
  (E a b z i + norm2 (D a z i) + b^2 * norm2 (z i))/2

theorem trace (h : a^2+b^2=1) (z : State) (i : ℤ) :
    density a b z i - stress a b z i =
    b^2*(norm2 (z i)+norm2 (W a b z i))/2 := by
  have e : norm2 (W a b z i) = (z (i-1)).1^2+(z (i+1)).2^2 := by
    simp only [norm2,W,rotate]
    nlinarith only [congrArg (fun q => q*((z (i-1)).1^2+(z (i+1)).2^2)) h]
  rw [e]
  simp only [density,E,stress,norm2,T]
  ring

end Genesis.SourceLaws

namespace Genesis.CurrentLaws
open Genesis.CarryLaws

variable {I : Type} (s : Equiv.Perm I) (z : Wave I)

def density (i : I) := z.1 i ^ 2 + z.2 i ^ 2
def stress (i : I) :=
  -(time s z).1 i * (grad s z).1 i + (time s z).2 i * (grad s z).2 i

theorem trace (i : I) : hx s z i + hy s z i - stress s z i =
    16/25*(density z i + density (walk s z) i)/2 := by
  simp only [hx,hy,stress,time,density,walk,transport,xout,yout]
  ring

variable [Fintype I]
def K := ∑ i, stress s z i

theorem integrated : E s z - K s z = 16/25 * energy z := by
  rw [← total,K,← Finset.sum_sub_distrib]
  simp_rw [trace]
  rw [← Finset.sum_div,← Finset.mul_sum,Finset.sum_add_distrib]
  change 16/25 * (energy z + energy (walk s z))/2 = _
  rw [walk,conserved]
  ring

theorem stress_energy : K s z = energy (grad s z) := by
  linarith only [split_energy s z, integrated s z]

theorem gram : E s z * K s z - P s z ^ 2 =
    energy (time s z) * energy (grad s z) - dot (time s z) (grad s z) ^ 2 ∧
    0 ≤ E s z * K s z - P s z ^ 2 := by
  rw [stress_energy,E,P,neg_sq]
  exact ⟨rfl,sub_nonneg.mpr (cauchy _ _)⟩

end Genesis.CurrentLaws
