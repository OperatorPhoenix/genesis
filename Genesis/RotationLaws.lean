import Genesis.Core.Substrate

-- Released under MIT + No Capture License (MITNC-1.1) as described in the file LICENSE.

/-! Reduced dynamics on a synchronized copy subspace. The 24-register
expansion is exact. The unsynchronized entry box is checked separately. -/
noncomputable section
namespace Genesis.RotationLaws
open Genesis.Core.Substrate
open Real Genesis.Core.Substrate

structure Rails where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

def τ : ℝ := 1/2^20
def x (u : Rails) := u.a - u.b
def y (u : Rails) := u.c - u.d
def p (u : Rails) := u.a + u.b
def q (u : Rails) := u.c + u.d

structure Valid (u : Rails) (r θ low frac : ℝ) : Prop where
  rad : low ≤ r
  a : frac*r ≤ u.a
  b : frac*r ≤ u.b
  c : frac*r ≤ u.c
  d : frac*r ≤ u.d
  first : p u ≤ 2*r
  second : q u ≤ 2*r
  re : x u = r*cos θ
  im : y u = r*sin θ

def A (u : Rails) (r θ : ℝ) := Valid u r θ (1/10) (1/10)
def B (u : Rails) (r θ : ℝ) := Valid u r θ (1/100) (1/5)

def D (u : Rails) := 16/11 + 5*(p u)^2 + 5*(q u)^2 + 4*p u*q u
def L (u : Rails) := 16/11 + 32*(p u+q u)
def amp (u : Rails) := 3*((x u)^2+(y u)^2)
def realPart (u : Rails) := 2*((x u)^2-(y u)^2)
def imagPart (u : Rails) := 4*x u*y u
def turn (u : Rails) : Rails :=
  ⟨shrinkTau τ ((amp u + realPart u)/D u),shrinkTau τ ((amp u - realPart u)/D u),
   shrinkTau τ ((amp u + imagPart u)/D u),shrinkTau τ ((amp u - imagPart u)/D u)⟩
def raise (u : Rails) : Rails :=
  ⟨shrinkTau τ (32*u.a/L u),shrinkTau τ (32*u.b/L u),
   shrinkTau τ (32*u.c/L u),shrinkTau τ (32*u.d/L u)⟩

variable {u : Rails} {r θ : ℝ}

theorem active {v : ℝ} (h : τ < v) : shrinkTau τ v = v - τ := if_pos h

theorem first_radius (h : A u r θ) :
    0 < D u ∧ 1985/100000 ≤ 4*r^2/D u := by
  have hr := h.rad
  have hp : 0 ≤ p u := by unfold p; linarith [h.a,h.b]
  have hq : 0 ≤ q u := by unfold q; linarith [h.c,h.d]
  have dp : 0 < D u := by unfold D; positivity
  refine ⟨dp,(le_div_iff₀ dp).mpr ?_⟩
  unfold D
  have s := mul_self_le_mul_self hp h.first
  have t := mul_self_le_mul_self hq h.second
  have w := mul_le_mul h.first h.second hq (hp.trans h.first)
  nlinarith [mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 1/10) hr]

theorem second_radius (h : B u r θ) :
    0 < L u ∧ 117/1000 ≤ 32*r/L u := by
  have hr := h.rad
  have hp : 0 ≤ p u := by unfold p; linarith [h.a,h.b]
  have hq : 0 ≤ q u := by unfold q; linarith [h.c,h.d]
  have dp : 0 < L u := by unfold L; positivity
  refine ⟨dp,(le_div_iff₀ dp).mpr ?_⟩
  unfold L
  linarith [h.first,h.second]

theorem square (h : A u r θ) : B (turn u) (4*r^2/D u) (2*θ) := by
  obtain ⟨dp,lo⟩ := first_radius h
  have e : (x u)^2+(y u)^2 = r^2 := by
    rw [h.re,h.im]
    nlinarith only [congrArg (fun z : ℝ => r^2*z) (cos_sq_add_sin_sq θ)]
  have safe (v : ℝ) (hv : r^2 ≤ v) :
      shrinkTau τ (v/D u) = v/D u - τ ∧ 1/5*(4*r^2/D u) ≤ v/D u - τ := by
    have z := div_le_div_of_nonneg_right hv dp.le
    rw [mul_div_assoc] at lo ⊢
    exact ⟨active (by unfold τ; linarith), by unfold τ; linarith⟩
  have a := safe (amp u + realPart u) (by unfold amp realPart; nlinarith [sq_nonneg (x u)])
  have b := safe (amp u - realPart u) (by unfold amp realPart; nlinarith [sq_nonneg (y u)])
  have c := safe (amp u + imagPart u) (by unfold amp imagPart; nlinarith [sq_nonneg (x u+y u)])
  have d := safe (amp u - imagPart u) (by unfold amp imagPart; nlinarith [sq_nonneg (x u-y u)])
  unfold B
  constructor
  · linarith
  · exact a.2.trans_eq a.1.symm
  · exact b.2.trans_eq b.1.symm
  · exact c.2.trans_eq c.1.symm
  · exact d.2.trans_eq d.1.symm
  · simp only [p,turn,a.1,b.1]
    simp only [amp,e]
    unfold τ
    rw [mul_div_assoc] at lo
    rw [mul_div_assoc 4]
    linarith only [lo,show (3*r^2+realPart u)/D u + (3*r^2-realPart u)/D u =
      6*(r^2/D u) by ring]
  · simp only [q,turn,c.1,d.1]
    simp only [amp,e]
    unfold τ
    rw [mul_div_assoc] at lo
    rw [mul_div_assoc 4]
    linarith only [lo,show (3*r^2+imagPart u)/D u + (3*r^2-imagPart u)/D u =
      6*(r^2/D u) by ring]
  · simp only [x,turn,a.1,b.1]
    unfold realPart
    rw [h.re,h.im,cos_two_mul']
    ring
  · simp only [y,turn,c.1,d.1]
    unfold imagPart
    rw [h.re,h.im,sin_two_mul]
    ring


theorem restore (h : B u r θ) : A (raise u) (32*r/L u) θ := by
  obtain ⟨dp,lo⟩ := second_radius h
  have safe (v : ℝ) (hv : 1/5*r ≤ v) :
      shrinkTau τ (32*v/L u) = 32*v/L u - τ ∧ 1/10*(32*r/L u) ≤ 32*v/L u - τ := by
    have bound : 1/5*(32*r/L u) ≤ 32*v/L u := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith) dp.le
    exact ⟨active (by unfold τ; linarith), by unfold τ; linarith⟩
  have a := safe _ h.a
  have b := safe _ h.b
  have c := safe _ h.c
  have d := safe _ h.d
  have cap (v w : ℝ) (e : v+w ≤ 2*r) :
      32*v/L u - τ + (32*w/L u - τ) ≤ 2*(32*r/L u) := by
    have hh : 32*v/L u + 32*w/L u ≤ 2*(32*r/L u) := by
      rw [← add_div,← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith) dp.le
    unfold τ
    linarith
  unfold A
  constructor
  · linarith
  · exact a.2.trans_eq a.1.symm
  · exact b.2.trans_eq b.1.symm
  · exact c.2.trans_eq c.1.symm
  · exact d.2.trans_eq d.1.symm
  · simp only [p,raise,a.1,b.1]
    exact cap _ _ h.first
  · simp only [q,raise,c.1,d.1]
    exact cap _ _ h.second
  · simp only [x,raise,a.1,b.1]
    have e := h.re
    unfold x at e
    rw [div_mul_eq_mul_div, mul_assoc,← e]
    ring
  · simp only [y,raise,c.1,d.1]
    have e := h.im
    unfold y at e
    rw [div_mul_eq_mul_div, mul_assoc,← e]
    ring

def tick (z : Rails × Rails) := (raise z.2,turn z.1)

/-- Two independent phases on the two interleaved stages. -/
theorem doubling (z : Rails × Rails) (s φ : ℝ) (a : A z.1 r θ) (b : B z.2 s φ)
    (n : ℕ) : ∃ R S, A ((tick^[2*n] z).1) R (2^n*θ) ∧
      B ((tick^[2*n] z).2) S (2^n*φ) := by
  induction n with
  | zero => exact ⟨r,s,by simpa,by simpa⟩
  | succ n ih =>
    obtain ⟨R,S,h,k⟩ := ih
    rw [Nat.mul_succ, Nat.add_comm, Function.iterate_add_apply,
      pow_succ',mul_assoc,mul_assoc 2]
    exact ⟨_,_,restore (square h),square (restore k)⟩

/-- Each of the four first-stage rails is stored twice, each
second-stage rail four times. The eight distinct rows are data of
the construction. -/
def slot : Fin 24 → Fin 8 :=
  ![0,0,1,1,2,2,3,3,4,4,4,4,5,5,5,5,6,6,6,6,7,7,7,7]

def rows : Fin 8 → List (OneLawTerm 24) :=
  ![[⟨.pos,8,[8]⟩,
    ⟨.pos,8,[9]⟩,
    ⟨.pos,8,[10]⟩,
    ⟨.pos,8,[11]⟩,
    ⟨.zero,8,[12]⟩,
    ⟨.zero,8,[13]⟩,
    ⟨.zero,8,[14]⟩,
    ⟨.zero,8,[15]⟩,
    ⟨.zero,8,[16]⟩,
    ⟨.zero,8,[17]⟩,
    ⟨.zero,8,[18]⟩,
    ⟨.zero,8,[19]⟩,
    ⟨.zero,8,[20]⟩,
    ⟨.zero,8,[21]⟩,
    ⟨.zero,8,[22]⟩,
    ⟨.zero,8,[23]⟩],
  [⟨.zero,8,[8]⟩,
    ⟨.zero,8,[9]⟩,
    ⟨.zero,8,[10]⟩,
    ⟨.zero,8,[11]⟩,
    ⟨.pos,8,[12]⟩,
    ⟨.pos,8,[13]⟩,
    ⟨.pos,8,[14]⟩,
    ⟨.pos,8,[15]⟩,
    ⟨.zero,8,[16]⟩,
    ⟨.zero,8,[17]⟩,
    ⟨.zero,8,[18]⟩,
    ⟨.zero,8,[19]⟩,
    ⟨.zero,8,[20]⟩,
    ⟨.zero,8,[21]⟩,
    ⟨.zero,8,[22]⟩,
    ⟨.zero,8,[23]⟩],
  [⟨.zero,8,[8]⟩,
    ⟨.zero,8,[9]⟩,
    ⟨.zero,8,[10]⟩,
    ⟨.zero,8,[11]⟩,
    ⟨.zero,8,[12]⟩,
    ⟨.zero,8,[13]⟩,
    ⟨.zero,8,[14]⟩,
    ⟨.zero,8,[15]⟩,
    ⟨.pos,8,[16]⟩,
    ⟨.pos,8,[17]⟩,
    ⟨.pos,8,[18]⟩,
    ⟨.pos,8,[19]⟩,
    ⟨.zero,8,[20]⟩,
    ⟨.zero,8,[21]⟩,
    ⟨.zero,8,[22]⟩,
    ⟨.zero,8,[23]⟩],
  [⟨.zero,8,[8]⟩,
    ⟨.zero,8,[9]⟩,
    ⟨.zero,8,[10]⟩,
    ⟨.zero,8,[11]⟩,
    ⟨.zero,8,[12]⟩,
    ⟨.zero,8,[13]⟩,
    ⟨.zero,8,[14]⟩,
    ⟨.zero,8,[15]⟩,
    ⟨.zero,8,[16]⟩,
    ⟨.zero,8,[17]⟩,
    ⟨.zero,8,[18]⟩,
    ⟨.zero,8,[19]⟩,
    ⟨.pos,8,[20]⟩,
    ⟨.pos,8,[21]⟩,
    ⟨.pos,8,[22]⟩,
    ⟨.pos,8,[23]⟩],
  [⟨.pos,1,[0,0]⟩,
    ⟨.pos,2,[0,1]⟩,
    ⟨.pos,2,[1,1]⟩,
    ⟨.neg,2,[0,2]⟩,
    ⟨.neg,4,[0,3]⟩,
    ⟨.neg,4,[1,2]⟩,
    ⟨.zero,4,[0,4]⟩,
    ⟨.zero,4,[0,6]⟩,
    ⟨.pos,1,[2,2]⟩,
    ⟨.pos,2,[2,3]⟩,
    ⟨.pos,2,[3,3]⟩,
    ⟨.zero,4,[2,4]⟩,
    ⟨.zero,4,[2,6]⟩,
    ⟨.pos,1,[4,4]⟩,
    ⟨.zero,2,[4,5]⟩,
    ⟨.zero,2,[5,5]⟩,
    ⟨.neg,2,[4,6]⟩,
    ⟨.zero,4,[4,7]⟩,
    ⟨.zero,4,[5,6]⟩,
    ⟨.pos,1,[6,6]⟩,
    ⟨.zero,2,[6,7]⟩,
    ⟨.zero,2,[7,7]⟩],
  [⟨.pos,1,[0,0]⟩,
    ⟨.zero,2,[0,1]⟩,
    ⟨.zero,2,[1,1]⟩,
    ⟨.neg,2,[0,2]⟩,
    ⟨.zero,4,[0,3]⟩,
    ⟨.zero,4,[1,2]⟩,
    ⟨.zero,4,[0,4]⟩,
    ⟨.zero,4,[0,6]⟩,
    ⟨.pos,1,[2,2]⟩,
    ⟨.zero,2,[2,3]⟩,
    ⟨.zero,2,[3,3]⟩,
    ⟨.zero,4,[2,4]⟩,
    ⟨.zero,4,[2,6]⟩,
    ⟨.pos,1,[4,4]⟩,
    ⟨.pos,2,[4,5]⟩,
    ⟨.pos,2,[5,5]⟩,
    ⟨.neg,2,[4,6]⟩,
    ⟨.neg,4,[4,7]⟩,
    ⟨.neg,4,[5,6]⟩,
    ⟨.pos,1,[6,6]⟩,
    ⟨.pos,2,[6,7]⟩,
    ⟨.pos,2,[7,7]⟩],
  [⟨.pos,1,[0,0]⟩,
    ⟨.pos,2,[0,1]⟩,
    ⟨.zero,2,[1,1]⟩,
    ⟨.neg,2,[0,2]⟩,
    ⟨.neg,4,[0,3]⟩,
    ⟨.zero,4,[1,2]⟩,
    ⟨.pos,4,[0,4]⟩,
    ⟨.neg,4,[0,6]⟩,
    ⟨.pos,1,[2,2]⟩,
    ⟨.pos,2,[2,3]⟩,
    ⟨.zero,2,[3,3]⟩,
    ⟨.neg,4,[2,4]⟩,
    ⟨.pos,4,[2,6]⟩,
    ⟨.pos,1,[4,4]⟩,
    ⟨.pos,2,[4,5]⟩,
    ⟨.zero,2,[5,5]⟩,
    ⟨.neg,2,[4,6]⟩,
    ⟨.neg,4,[4,7]⟩,
    ⟨.zero,4,[5,6]⟩,
    ⟨.pos,1,[6,6]⟩,
    ⟨.pos,2,[6,7]⟩,
    ⟨.zero,2,[7,7]⟩],
  [⟨.pos,1,[0,0]⟩,
    ⟨.pos,2,[0,1]⟩,
    ⟨.zero,2,[1,1]⟩,
    ⟨.neg,2,[0,2]⟩,
    ⟨.neg,4,[0,3]⟩,
    ⟨.zero,4,[1,2]⟩,
    ⟨.neg,4,[0,4]⟩,
    ⟨.pos,4,[0,6]⟩,
    ⟨.pos,1,[2,2]⟩,
    ⟨.pos,2,[2,3]⟩,
    ⟨.zero,2,[3,3]⟩,
    ⟨.pos,4,[2,4]⟩,
    ⟨.neg,4,[2,6]⟩,
    ⟨.pos,1,[4,4]⟩,
    ⟨.pos,2,[4,5]⟩,
    ⟨.zero,2,[5,5]⟩,
    ⟨.neg,2,[4,6]⟩,
    ⟨.neg,4,[4,7]⟩,
    ⟨.zero,4,[5,6]⟩,
    ⟨.pos,1,[6,6]⟩,
    ⟨.pos,2,[6,7]⟩,
    ⟨.zero,2,[7,7]⟩]]

def net : OneLawHypergraph 24 := ⟨fun i => rows (slot i)⟩
def raw := ol1Step (11/32) (1/2) τ net 0

def values (u v : Rails) : Fin 8 → ℝ :=
  ![u.a,u.b,u.c,u.d,v.a,v.b,v.c,v.d]
def expand (z : Rails × Rails) (i : Fin 24) := values z.1 z.2 (slot i)

def numer (u v : Rails) : Fin 8 → ℝ :=
  ![32*v.a,32*v.b,32*v.c,32*v.d,amp u + realPart u,amp u - realPart u,
    amp u + imagPart u,amp u - imagPart u]
def denom (u v : Rails) : Fin 8 → ℝ :=
  ![L v,L v,L v,L v,D u,D u,D u,D u]

def sums (u v : Rails) (j : Fin 8) : ℝ × ℝ :=
  (((rows j).map fun e => e.sign.toReal * (e.mult:ℝ) * e.evalProd (expand (u,v))).sum,
   16/11 + ((rows j).map fun e => (e.mult:ℝ) * |e.evalProd (expand (u,v))|).sum)

def positive (u : Rails) := 0 ≤ u.a ∧ 0 ≤ u.b ∧ 0 ≤ u.c ∧ 0 ≤ u.d

set_option maxHeartbeats 3000000 in
theorem reduction (u v : Rails) (hu : positive u) (hv : positive v) (j : Fin 8) :
    sums u v j = (numer u v j,denom u v j) := by
  obtain ⟨a,b,c,d⟩ := hu
  obtain ⟨e,f,g,h⟩ := hv
  fin_cases j <;>
    simp [sums,rows,OneLawTerm.evalProd,expand,slot,values,TermSign.toReal,numer,denom,
      D,L,p,q,amp,realPart,imagPart,x,y,abs_mul,abs_of_nonneg a,abs_of_nonneg b,
      abs_of_nonneg c,abs_of_nonneg d,abs_of_nonneg e,abs_of_nonneg f,
      abs_of_nonneg g,abs_of_nonneg h] <;> constructor <;> ring


set_option maxHeartbeats 2000000 in
theorem legal : ∀ j : Fin 8, (rows j).length ≤ 64 ∧
    ((rows j).map OneLawTerm.factors).Nodup ∧
    ∀ e ∈ rows j, 1 ≤ e.mult ∧ e.mult ≤ 8 ∧ 1 ≤ e.factors.length ∧ e.factors.length ≤ 3 := by
  decide

theorem simulation (u v : Rails) (hu : positive u) (hv : positive v) :
    raw (expand (u,v)) = expand (tick (u,v)) := by
  have formula (j : Fin 8) :
      shrinkTau τ (numer u v j / denom u v j) = values (raise v) (turn u) j := by
    fin_cases j <;> rfl
  funext i
  have h : (net.signedSum (expand (u,v)) i, 16/11 + net.denomSum (expand (u,v)) i) =
      (numer u v (slot i),denom u v (slot i)) := reduction u v hu hv _
  obtain ⟨a,b⟩ := Prod.mk.inj h
  unfold raw ol1Step ol1Target
  rw [Pi.zero_apply,abs_zero,zero_add,add_zero,a,
    show (1:ℝ)/2 + 11/32 * net.denomSum (expand (u,v)) i =
      11/32 * (16/11 + net.denomSum (expand (u,v)) i) by ring,b,
    mul_div_mul_left _ _ (by norm_num : (11:ℝ)/32 ≠ 0)]
  exact formula _

theorem native_orbit (u v : Rails) (s φ : ℝ) (a : A u r θ) (b : B v s φ)
    (n : ℕ) : raw^[n] (expand (u,v)) = expand (tick^[n] (u,v)) := by
  have step (i : ℕ) : ∃ R S α β,
      A (tick^[i] (u,v)).1 R α ∧ B (tick^[i] (u,v)).2 S β := by
    induction i with
    | zero => exact ⟨_,_,_,_,a,b⟩
    | succ i ih =>
      obtain ⟨_,_,_,_,h,k⟩ := ih
      rw [Function.iterate_succ_apply']
      exact ⟨_,_,_,_,restore k,square h⟩
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨_,_,_,_,h,k⟩ := step n
    rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply']
    apply simulation
    · unfold positive
      exact ⟨by linarith [h.a,h.rad],by linarith [h.b,h.rad],
        by linarith [h.c,h.rad],by linarith [h.d,h.rad]⟩
    · unfold positive
      exact ⟨by linarith [k.a,k.rad],by linarith [k.b,k.rad],
        by linarith [k.c,k.rad],by linarith [k.d,k.rad]⟩


def collect (f : Fin 8 → ℝ) : Rails × Rails :=
  (⟨f 0,f 1,f 2,f 3⟩,⟨f 4,f 5,f 6,f 7⟩)

/-- Even unsynchronized inputs collapse to copies after one update.
Validity of the resulting two rail tuples is a separate entry test. -/
theorem synchronize (z : Fin 24 → ℝ) : ∃ u, raw z = expand u := by
  let f := fun j : Fin 8 => ol1Step (11/32) (1/2) τ
    (⟨fun _ => rows j⟩ : OneLawHypergraph 24) 0 z 0
  have h : ∀ j, f j = values (collect f).1 (collect f).2 j := by
    intro j
    fin_cases j <;> rfl
  exact ⟨collect f,funext fun i => h (slot i)⟩

theorem inhabited :
    A ⟨1/4,1/20,3/20,3/20⟩ (1/5) 0 ∧
    B ⟨1/20,1/100,3/100,3/100⟩ (1/25) 0 := by
  constructor <;> constructor <;> norm_num [p,q,x,y]

end Genesis.RotationLaws
