import Genesis.CurrentLaws

-- Released under MIT + No Capture License (MITNC-1.1) as described in the file LICENSE.

/-! A local infinitesimal turn tests a quadratic charge. The hypotheses
are on incoming and outgoing signals. They do not assume differentiability
of a microscopic update at threshold. -/
noncomputable section
namespace Genesis.FlashLaws
open Filter Topology
variable {X : Type} [AddCommGroup X] [Module ℝ X]
variable (B : X →ₗ[ℝ] X →ₗ[ℝ] ℝ) (J : X →ₗ[ℝ] X)

theorem from_scattering (sym : ∀ x y, B x y = B y x)
    (z v : ℕ → X) (t : ℕ → ℝ) (x : X) (hn : ∀ n, t n ≠ 0)
    (keep : ∀ n, B (z n + t n • v n) (z n + t n • v n) = B (z n) (z n))
    (first : Tendsto (fun n => B (z n) (v n)) atTop (𝓝 (B x (J x))))
    (tail : Tendsto (fun n => t n * B (v n) (v n)) atTop (𝓝 0)) :
    B x (J x) = 0 := by
  have e (n : ℕ) : 2*B (z n) (v n)+ t n*B (v n) (v n) = 0 := by
    have k := keep n
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
      smul_eq_mul,sym (v n) (z n)] at k
    apply (mul_eq_zero.mp (show t n * (2*B (z n) (v n)+ t n*B (v n) (v n))=0
      by linarith only [k])).resolve_left (hn n)
  have l := (first.const_mul 2).add tail
  change Tendsto (fun n => 2*B (z n) (v n)+ t n*B (v n) (v n)) _ _ at l
  simp only [e] at l
  have q := tendsto_nhds_unique l tendsto_const_nhds
  linarith

theorem chords (x : X) (hx : B x (J x) = 0)
    (patch : ∀ y : X, ∃ t : ℝ, t ≠ 0 ∧ B (x+t • y) (J (x+t • y))=0 ∧
      B (x-t • y) (J (x-t • y))=0) (y : X) : B y (J y)=0 := by
  obtain ⟨t,n,p,m⟩ := patch y
  simp only [map_add,map_sub,map_smul,LinearMap.add_apply,LinearMap.sub_apply,
    LinearMap.smul_apply,smul_eq_mul] at p m
  exact (mul_eq_zero.mp (show t^2 * B y (J y)=0 by linarith only [p,m,hx])).resolve_left
    (pow_ne_zero _ n)

theorem open_patch [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul ℝ X]
    (x : X) (h : ∀ᶠ z in 𝓝 x, B z (J z)=0) : ∀ y, B y (J y)=0 := by
  apply chords B J x h.self_of_nhds
  intro y
  have p : Tendsto (fun t : ℝ => x+t • y) (𝓝[>] 0) (𝓝 x) := by
    simpa using (show Continuous (fun t : ℝ => x+t • y) by fun_prop).continuousWithinAt
      (x := 0) (s := Set.Ioi 0) |>.tendsto
  have m : Tendsto (fun t : ℝ => x-t • y) (𝓝[>] 0) (𝓝 x) := by
    simpa using (show Continuous (fun t : ℝ => x-t • y) by fun_prop).continuousWithinAt
      (x := 0) (s := Set.Ioi 0) |>.tendsto
  have pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,a,b⟩ := (pos.and
    ((p.eventually h).and (m.eventually h))).exists
  exact ⟨t,ne_of_gt ht,a,b⟩

theorem scalar (sym : ∀ x y, B x y = B y x) (turn : ∀ z, B z (J z)=0)
    (e f : X) (a : J e=f) (b : J f= -e) (r : X) (k : J r=0) :
    B e f=0 ∧ B e e=B f f ∧ B r e=0 ∧ B r f=0 ∧
    ∀ u v : ℝ, B (r+u • e+v • f) (r+u • e+v • f)=B r r + B e e*(u^2+v^2) := by
  have t := turn e
  rw [a] at t
  have l := turn (e+f)
  have p := turn (r+e)
  have q := turn (r+f)
  simp only [map_add,map_neg,a,b,k,zero_add,LinearMap.add_apply,sym f e,t] at l p q
  have g : B e e=B f f := by linarith
  have c : B r e=0 := by linarith
  have d : B r f=0 := by linarith
  refine ⟨t,g,c,d,?_⟩
  intro u v
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
    smul_eq_mul,sym e r,sym f r,sym f e,c,d,t,← g]
  ring

theorem rescale (x : X) (c : ℝ) (n : c ≠ 0)
    (h : B (c • x) (J (c • x))=0) : B x (J x)=0 := by
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul] at h
  exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left n)).resolve_left n

theorem both (L : X →ₗ[ℝ] X) (a b : X →ₗ[ℝ] X) (mass : X → ℝ) (c : ℝ)
    (keep : ∀ x, B (L x) (L x) = B x x)
    (split : ∀ x, B x x = c*mass (a x) + B (b x) (b x))
    (swap : ∀ x, b (L (b x)) = 0)
    (iso : ∀ x, mass (a (L (b x))) = mass (b x)) (x : X) :
    B x x = c*(mass (a x)+mass (b x)) := by
  have e := split (L (b x))
  rw [keep,swap,iso,map_zero,add_zero] at e
  rw [split x,e,mul_add]

def A (h : ℝ) := -9*h/(25*(1+h^2))
def D (h : ℝ) := 12*h*(2*h^2-3*h-2)/(25*(1+h^2)^2)
def C (h : ℝ) := 3*h*(3-8*h)/(25*(1+h^2))

theorem variation (a d c p q u v : ℝ) :
    HasDerivAt (fun t : ℝ => a*(p+t*u)*(q+t*v)) (a*q*u+a*p*v) 0 ∧
    HasDerivAt (fun t : ℝ => d*(p+t*u)^2+c*(p+t*u)*(q+t*v))
      ((2*d*p+c*q)*u+c*p*v) 0 := by
  have l := ((hasDerivAt_id' (0 : ℝ)).mul_const u).const_add p
  have r := ((hasDerivAt_id' (0 : ℝ)).mul_const v).const_add q
  constructor
  · convert! (l.const_mul a).mul r using 1
    ring
  · convert! ((l.pow 2).const_mul d).add ((l.const_mul c).mul r) using 1
    ring

theorem determinant (h p q : ℝ) (hp : p ≠ 0) (lo : 0 < h) (hi : h ≤ 1) :
    A h*q*(C h*p)-A h*p*(2*D h*p+C h*q) = -2*A h*D h*p^2 ∧
    -2*A h*D h*p^2 < 0 := by
  have a : A h < 0 := div_neg_of_neg_of_pos (by linarith) (by positivity)
  have d : D h < 0 := div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (by positivity) (by nlinarith)) (by positivity)
  exact ⟨by ring,mul_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (by linarith) d) (sq_pos_of_ne_zero hp)⟩

theorem rank_two (h p q : ℝ) (hp : p ≠ 0) (lo : 0 < h) (hi : h ≤ 1) (x y : ℝ) :
    ∃ u v : ℝ, A h*q*u+A h*p*v=x ∧ (2*D h*p+C h*q)*u+C h*p*v=y := by
  let t := A h*q*(C h*p)-A h*p*(2*D h*p+C h*q)
  obtain ⟨e,n⟩ := determinant h p q hp lo hi
  have nz : t ≠ 0 := ne_of_lt (e.trans_lt n)
  refine ⟨(x*(C h*p)-y*(A h*p))/t,(A h*q*y-(2*D h*p+C h*q)*x)/t,?_,?_⟩ <;>
    field_simp <;> unfold t <;> ring

theorem compensate (n e p : ℝ) :
    ∃ x y z : ℝ, x+y+z=n ∧ (82*x+82*y+73*z)/100=e ∧ (18*x-18*y+9*z)/100=p := by
  let z := (82*n-100*e)/9
  let t := (100*p-9*z)/18
  refine ⟨(n-z+t)/2,(n-z-t)/2,z,?_,?_,?_⟩ <;> unfold t z <;> ring

theorem threshold_patch [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul ℝ X]
    (x : X) (h : ∀ᶠ z in 𝓝 x, ∃ c : ℝ, c ≠ 0 ∧ B (c • z) (J (c • z))=0) :
    ∀ y, B y (J y)=0 := by
  apply open_patch B J x
  filter_upwards [h] with z hz
  obtain ⟨c,n,e⟩ := hz
  exact rescale B J z c n e

/-- A scalar differentiable intermediary would give a common row
factor in the response derivative and hence zero determinant. -/
theorem no_scalar (h p q : ℝ) (hp : p ≠ 0) (lo : 0 < h) (hi : h ≤ 1)
    (a b u v : ℝ) (i : A h*q = a*u) (j : A h*p = a*v)
    (k : 2*D h*p+C h*q=b*u) (l : C h*p=b*v) : False := by
  obtain ⟨e,n⟩ := determinant h p q hp lo hi
  rw [i,j,k,l] at e
  linarith only [e,n]

end Genesis.FlashLaws
