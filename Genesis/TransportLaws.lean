import Genesis.MovingSquareLaws

-- Released under MIT + No Capture License (MITNC-1.1) as described in the file LICENSE.

/-! GENESIS. Six scalar channels per site on a symmetric line. The two
hub vectors have identical output rows but independent input coordinates.
Each ordered interaction groups five pairs of cubic terms. Opposite signs
cancel in the signal only. No shift or phase selector occurs in evolve. -/
namespace Genesis.TransportLaws
open Genesis.SquareLaws
open Genesis.Core.Substrate
noncomputable section

def τ : ℝ := 1/2^20
def denom (x y b : ℝ) := 16/11 + b^2*(16*(x+y)+40*b)
def gain3 (x y b : ℝ) := b^2/denom x y b
def arm (x y b : ℝ) := gain3 x y b*(16*x-16*y+8*b)-τ
def hub (x y b : ℝ) := gain3 x y b*(40*b-16*(x+y))-τ
def ratio (x y b : ℝ) := (x-y)/(2*b-x-y)

theorem ratio_law {x y b : ℝ} (hx : 0<x) (hy : 0<y) (hb : 0<b)
    (hs : 2*b-x-y ≠ 0) :
    2*hub x y b-arm x y b-arm y x b ≠ 0 ∧
    ratio (arm x y b) (arm y x b) (hub x y b) = ratio x y b := by
  have g : gain3 y x b = gain3 x y b := by simp [gain3,denom,add_comm y x]
  have p : 32*gain3 x y b ≠ 0 := by unfold gain3 denom; positivity
  have e : 2*hub x y b-arm x y b-arm y x b = 32*gain3 x y b*(2*b-x-y) := by
    unfold arm hub; rw [g]; ring
  have f : arm x y b-arm y x b = 32*gain3 x y b*(x-y) := by unfold arm; rw [g]; ring
  unfold ratio
  rw [e,f,mul_div_mul_left _ _ p]
  exact ⟨mul_ne_zero p hs,rfl⟩

theorem center {x y b : ℝ} (hx : 0<x) :
    (y^2+2*b^2)/(x^2+y^2+4*b^2)-1/2 =
      -(x+y)*(x-y)/((x+y)^2+(x-y)^2+8*b^2) := by
  have h : 0 < (x+y)^2+(x-y)^2+8*b^2 := by nlinarith [sq_nonneg y,sq_nonneg b]
  rw [show (x+y)^2+(x-y)^2+8*b^2=2*(x^2+y^2+4*b^2) by ring]
  field_simp
  ring

def Root (b : ℝ) := b^2*(32-48*b+32*τ)=16/11
theorem root_exists : ∃ b ∈ Set.Icc (57/100 : ℝ) (58/100), Root b := by
  exact intermediate_value_Icc' (show (57:ℝ)/100 ≤ 58/100 by norm_num)
    (show ContinuousOn (fun b => b^2*(32-48*b+32*τ)) _ by fun_prop)
    (show (16:ℝ)/11 ∈ Set.Icc ((58/100)^2*(32-48*(58/100)+32*τ))
       ((57/100)^2*(32-48*(57/100)+32*τ)) by constructor <;> norm_num [τ])

abbrev Vec := ℝ × ℝ × ℝ
abbrev Field6 (L : Type) := L → Bool → Vec
def eta (k : Bool) : ℝ := if k then -1 else 1
def ray (p x b : ℝ) : Vec := (p*x,p*b,p*b)

/-- (arm signal, hub signal, common load). -/
def bond (outer k : Bool) (u v : Vec) : Vec :=
  let r := eta k
  let h := u.2.1+r*v.2.1
  let h' := u.2.2+r*v.2.2
  let f := if outer then -r else 1
  let s := if outer then (-1:ℝ) else 1
  let a := 8*u.1*v.2.1*h
  let b := 8*u.2.1*v.1*h
  let c := 8*u.2.1*v.2.1*h
  let d := 8*u.2.2*v.2.2*h'
  let e := 4*u.2.1*v.2.2*h
  let load := (8*|u.1| * |v.2.1| + 8*|u.2.1| * |v.1| + 8*|u.2.1| * |v.2.1| +
    4*|u.2.1| * |v.2.2|) * (|u.2.1|+|v.2.1|) +
    8*|u.2.2| * |v.2.2| * (|u.2.2|+|v.2.2|)
  (f*(s*(a-b)-c+d+e),f*(-a-b+c+d+e),load)

@[simp] lemma empty_left (o k : Bool) (v : Vec) : bond o k 0 v = 0 := by
  simp [bond,Prod.ext_iff]
@[simp] lemma empty_right (o k : Bool) (u : Vec) : bond o k u 0 = 0 := by
  simp [bond,Prod.ext_iff]

def read (z : Vec) : Vec :=
  let d := 16/11+z.2.2
  (clip (z.1/d),clip (z.2.1/d),clip (z.2.1/d))

@[simp] lemma empty_read : read 0 = 0 := by simp [read,Prod.ext_iff]

theorem reverse_dark (o k : Bool) (x y b p : ℝ) :
    read (bond o (!k) (ray (eta k*p) y b) (ray p x b)) = 0 := by
  have h : eta k*p*b+eta (!k)*(p*b) = 0 := by cases k <;> simp [eta]
  simp [bond,read,ray,h,Prod.ext_iff]

def oriented (o k : Bool) (p : ℝ) := if o then -p else eta k*p
def value (o : Bool) (x y : ℝ) := if o then y else x

theorem forward_bond (o k : Bool) {x y b p : ℝ} (hx : 0<x) (hy : 0<y) (hb : 0<b)
    (hp : p=1 ∨ p= -1) :
    bond o k (ray p x b) (ray (eta k*p) y b) =
      (oriented o k p*(b^2*(16*value o x y-16*value o y x+8*b)),
       oriented o k p*(b^2*(40*b-16*(x+y))),b^2*(16*(x+y)+40*b)) := by
  rcases hp with rfl|rfl <;> cases o <;> cases k <;>
    simp [bond,ray,oriented,value,eta,abs_of_pos hx,abs_of_pos hy,abs_of_pos hb] <;>
    repeat' first | apply And.intro | ring1

lemma decode {w d p : ℝ} (h : 0<w/d-τ) (hp : p=1 ∨ p= -1) :
    clip (p*w/d) = p*(w/d-τ) := by
  have a : clip (w/d) = w/d-τ := by
    unfold clip shrinkTau
    rw [if_pos (show 1/2^20<w/d from sub_pos.mp h)]
    rfl
  rcases hp with rfl|rfl <;> simp [neg_div,a]

theorem forward (o k : Bool) {x y b p : ℝ} (hx : 0<x) (hy : 0<y) (hb : 0<b)
    (hp : p=1 ∨ p= -1) (h : 0<arm x y b) (g : 0<arm y x b) (j : 0<hub x y b) :
    read (bond o k (ray p x b) (ray (eta k*p) y b)) =
      ray (oriented o k p) (value o (arm x y b) (arm y x b)) (hub x y b) := by
  rw [forward_bond o k hx hy hb hp]
  have s : oriented o k p = 1 ∨ oriented o k p = -1 := by
    cases o <;> cases k <;> rcases hp with rfl|rfl <;> norm_num [oriented,eta]
  have eq : value o (arm x y b) (arm y x b) =
      b^2*(16*value o x y-16*value o y x+8*b)/denom x y b-τ := by
    cases o <;> simp [value,arm,gain3,denom,add_comm y x] <;> ring
  have eq' : hub x y b = b^2*(40*b-16*(x+y))/denom x y b-τ := by
    unfold hub gain3; ring
  have a : 0 < value o (arm x y b) (arm y x b) := by cases o; exact h; exact g
  rw [eq] at a ⊢
  rw [eq'] at j ⊢
  unfold read ray
  exact Prod.ext (decode a s) (Prod.ext (decode j s) (decode j s))

def stencil (z : Field6 ℤ) (r : Bool) : Vec := read (
  (bond false (!r) (z (-1) (!r)) (z 0 r) + bond false (!r) (z 1 (!r)) (z 0 r)) +
  (bond true r (z (-2) r) (z (-1) (!r)) + bond true r (z 2 r) (z 1 (!r))))

def profile {L : Type} [Zero L] [One L] [DecidableEq L] (k : Bool) (p x y b : ℝ)
    (i : L) (r : Bool) : Vec :=
  if r = k then (if i = 0 then ray p x b else 0)
  else (if i = 1 then ray (eta k*p) y b else 0)

theorem aligned_dark (z : Field6 ℤ) (k : Bool) (h : ∀ i, z i (!k) = 0) (r : Bool) :
    stencil z r = 0 := by
  cases k <;> cases r <;> simp at h <;> simp [stencil,h]

set_option maxHeartbeats 1000000 in
lemma local_update (k : Bool) {x y b p : ℝ} (hx : 0<x) (hy : 0<y) (hb : 0<b)
    (hp : p=1 ∨ p= -1) (h : 0<arm x y b) (g : 0<arm y x b) (j : 0<hub x y b)
    (i : ℤ) (hi : -2 ≤ i) (hj : i ≤ 4) (r : Bool) :
    stencil (fun d => profile k p x y b (i+d)) r =
      profile (!k) (eta k*p) (arm x y b) (arm y x b) (hub x y b) (i-1) r := by
  have a := forward false k hx hy hb hp h g j
  have c := forward true k hx hy hb hp h g j
  have d := reverse_dark false k x y b p
  have e := reverse_dark true k x y b p
  cases k <;> simp [oriented,value,eta] at a c d e <;>
    cases r <;> interval_cases i <;>
    norm_num [stencil,profile,eta,a,c,d,e]

variable {n : ℕ}

def evolve (z : Field6 (ZMod n)) : Field6 (ZMod n) :=
  fun i => stencil (fun d => z (i+d))

def pair (o : ZMod n) (k : Bool) (p x y b : ℝ) : Field6 (ZMod n) :=
  fun i => profile k p x y b (i-o)

def reflect (z : Field6 (ZMod n)) : Field6 (ZMod n) := fun i => z (-i)

theorem reflection : Function.Commute (evolve (n:=n)) reflect := by
  intro z
  funext i r
  simp only [evolve,reflect,stencil,Int.cast_zero,Int.cast_one,Int.cast_neg,
    neg_add_rev,neg_neg,neg_zero]
  push_cast
  simp only [add_comm _ (-i)]
  congr 1
  exact congrArg₂ (· + ·) (add_comm _ _) (add_comm _ _)

open Genesis.MovingSquareLaws in
lemma profile_shadow {z : ZMod n} {i : ℤ} (s : Shadow z i) (k : Bool) (p x y b : ℝ)
    (d : ℤ) (l : -2 ≤ d) (u : d ≤ 2) :
    profile k p x y b (z+d) = profile k p x y b (i+d) := by
  have e := s d l u 0 le_rfl (by decide)
  have f := s d l u 1 (by decide) le_rfl
  simp only [Int.cast_zero,Int.cast_one] at e f
  funext r
  simp only [profile,e,f]

theorem pair_step (hn : 7 ≤ n) (o : ZMod n) (k : Bool) {x y b p : ℝ}
    (hx : 0<x) (hy : 0<y) (hb : 0<b)
    (hp : p=1 ∨ p= -1) (h : 0<arm x y b) (g : 0<arm y x b) (j : 0<hub x y b) :
    evolve (pair o k p x y b) =
      pair (o+1) (!k) (eta k*p) (arm x y b) (arm y x b) (hub x y b) := by
  funext z r
  obtain ⟨i,hi,s⟩ := Genesis.MovingSquareLaws.shadow_exists hn (z-o)
  have range : -2 ≤ i ∧ i ≤ 4 := by
    simp [Genesis.MovingSquareLaws.window] at hi
    omega
  have a (d : ℤ) (l : -2 ≤ d) (u : d ≤ 2) :
      pair o k p x y b (z+d) = profile k p x y b (i+d) := by
    unfold pair
    rw [show z+(d:ZMod n)-o=z-o+d by abel]
    exact profile_shadow s _ _ _ _ _ d l u
  have c := profile_shadow s (!k) (eta k*p) (arm x y b) (arm y x b) (hub x y b)
    (-1) (by decide) (by decide)
  simp only [Int.cast_neg,Int.cast_one,← sub_eq_add_neg] at c
  change stencil _ _ = profile _ _ _ _ _ (z-(o+1)) _
  rw [← sub_sub,c,← local_update k hx hy hb hp h g j i range.1 range.2 r]
  simp only [stencil,a (-2) (by decide) (by decide),a (-1) (by decide) (by decide),
    a 0 (by decide) (by decide),a 1 (by decide) (by decide),a 2 (by decide) (by decide)]

theorem equilibrium {x y b : ℝ} (hb : 0<b) (hr : Root b) (hs : x+y=b/2-2*τ) :
    arm x y b = x ∧ arm y x b = y ∧ hub x y b = b := by
  have d : denom x y b = 32*b^2 := by
    unfold denom
    rw [hs,← hr]; ring
  have g : gain3 x y b = 1/32 := by unfold gain3; rw [d]; field_simp
  have f : gain3 y x b = 1/32 := by rw [← g]; simp [gain3,denom,add_comm y x]
  unfold arm hub
  rw [f,g]
  exact ⟨by linarith,by linarith,by linarith⟩

def phase (k : Bool × ℝ) := (!k.1, eta k.1*k.2)
theorem four_phase (k : Bool) (p : ℝ) : phase^[4] (k,p) = (k,p) := by
  cases k <;> simp [Function.iterate_succ_apply,phase,eta]

theorem traveling (hn : 7 ≤ n) (o : ZMod n) (k : Bool) {x y b p : ℝ}
    (hx : 0<x) (hy : 0<y) (hb : 0<b) (hp : p=1 ∨ p= -1)
    (hr : Root b) (hs : x+y=b/2-2*τ) (t : ℕ) :
    evolve^[t] (pair o k p x y b) =
    pair (o+(t : ZMod n)) (phase^[t] (k,p)).1 (phase^[t] (k,p)).2 x y b := by
  have signs (j : ℕ) : (phase^[j] (k,p)).2=1 ∨ (phase^[j] (k,p)).2= -1 := by
    induction j with
    | zero => exact hp
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      simp only [phase,eta]
      split <;> rcases ih with e|e <;> norm_num [e]
  obtain ⟨a,c,d⟩ := equilibrium hb hr hs
  induction t with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply' phase,
      pair_step hn _ _ hx hy hb (signs i) (by rwa [a]) (by rwa [c]) (by rwa [d]),
      a,c,d,Nat.cast_succ,← add_assoc]
    rfl

theorem reflected_travel (hn : 7 ≤ n) (o : ZMod n) (k : Bool) {x y b p : ℝ}
    (hx : 0<x) (hy : 0<y) (hb : 0<b) (hp : p=1 ∨ p= -1)
    (hr : Root b) (hs : x+y=b/2-2*τ) (t : ℕ) :
    evolve^[t] (reflect (pair o k p x y b)) =
    reflect (pair (o+(t:ZMod n)) (phase^[t] (k,p)).1 (phase^[t] (k,p)).2 x y b) := by
  rw [reflection.iterate_left t _,traveling hn o k hx hy hb hp hr hs]

theorem two_site_release (hn : 7 ≤ n) (o : ZMod n) (k : Bool) {x y b p : ℝ}
    (hx : 0<x) (hy : 0<y) (hb : 0<b) (hp : p=1 ∨ p= -1)
    (hr : Root b) (hs : x+y=b/2-2*τ) :
    let z := pair o k p x y b
    z (o+2) = 0 ∧ evolve z (o+2) ≠ 0 ∧ evolve^[2] z o = 0 ∧ evolve^[2] z (o+1) = 0 := by
  have ne (u v : ℤ) (a : -2 ≤ u) (b' : u ≤ 2) (c : 0 ≤ v) (d : v ≤ 1)
      (e : u ≠ v) : (u : ZMod n) ≠ v := by
    intro h
    have q : ((u-v : ℤ) : ZMod n) = 0 := by rw [Int.cast_sub,h,sub_self]
    have dv := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp q
    exact e (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs dv (by omega)))
  have a2 : (2:ZMod n) ≠ 0 := by simpa using ne 2 0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have b2 : (2:ZMod n) ≠ 1 := by simpa using ne 2 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  have c2 : (-2:ZMod n) ≠ 1 := by simpa using ne (-2) 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  have d2 : (-1:ZMod n) ≠ 1 := by simpa using ne (-1) 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  haveI : Fact (1 < n) := ⟨by omega⟩
  dsimp only
  have t := traveling hn o k hx hy hb hp hr hs 1
  rw [Function.iterate_one] at t
  rw [t,traveling hn o k hx hy hb hp hr hs 2]
  refine ⟨?_,?_,?_,?_⟩
  · funext r; simp [pair,profile,a2,b2]
  · intro e
    have ev := congrFun e k
    have off : o+2-(o+1)=1 := by ring
    cases k <;> rcases hp with rfl|rfl <;>
      simp [pair,profile,phase,eta,off,ray,Prod.ext_iff,hb.ne'] at ev
  · funext r
    simp [pair,profile,show o-(o+2) = -2 by abel,a2,c2]
  · funext r
    simp [pair,profile,show o+1-(o+2) = -1 by ring,d2]

/-! ## A one-time perturbation on the infinite line, phase zero -/
def step (z : Field6 ℤ) : Field6 ℤ := fun i => stencil (fun d => z (i+d))

def tri (u v w : Vec) : Field6 ℤ := fun i k =>
  if k then (if i=1 then v else 0) else if i=0 then u else if i=2 then w else 0

/-- All nonzero source pairs and all possible destination sites of the
three-site preparation. Four checks impose silence on reverse emissions. -/
lemma tri_step (u v w a b : Vec)
    (l : read (bond true true v u) = 0)
    (r : read (bond true true v w) = 0)
    (s : read (bond false true v u + bond true false w v) = 0)
    (t : read (bond false false u v + bond false false w v) = a)
    (z : read (bond false true v w + bond true false u v) = b) :
    step (tri u v w) = tri 0 a b := by
  funext i k
  by_cases h : -2 ≤ i ∧ i ≤ 4
  · obtain ⟨_,_⟩ := h
    cases k <;> interval_cases i <;> norm_num [step,stencil,tri,l,r,s,t,z]
  have e (d : ℤ) (hd : -2 ≤ d ∧ d ≤ 2) (m : Bool) : tri u v w (i+d) m = 0 := by
    simp [tri,show i+d ≠ 1 by omega,show i+d ≠ 0 by omega,show i+d ≠ 2 by omega]
  unfold step stencil
  simp only [e (-1) (by decide),e (-2) (by decide),e 1 (by decide),e 2 (by decide),e 0 (by decide)]
  simp [tri,show i ≠ 1 by omega,show i ≠ 2 by omega]

def adjusted (x e : ℝ) := (4*(x+τ)+e)/(4+|e|)-τ

lemma read_signed {z : Vec} {v b p : ℝ} (hp : p=1 ∨ p= -1)
    (hv : 0<v) (hb : 0<b)
    (u : z.1/(16/11+z.2.2) = p*(v+τ)) (w : z.2.1/(16/11+z.2.2) = p*(b+τ)) :
    read z = ray p v b := by
  unfold read ray
  dsimp only
  rw [u,w]
  have j (x : ℝ) (h : 0 < x) : clip (x+τ) = x := by
    unfold clip shrinkTau
    change (if τ < x+τ then _ else _) = _
    rw [if_pos (by linarith)]
    unfold τ
    ring
  rcases hp with rfl|rfl <;> simp only [one_mul,neg_one_mul,clip_neg,j v hv,j b hb]

theorem pulse_first {a b e : ℝ} (hb : 0<b) (ha : 0<a) (hr : Root b)
    (hs : a=b/4-τ) (hv : 0<adjusted a e)
    (hl : 0<adjusted b (-e)) (hu : 0<adjusted b e)
    (dark0 : read (bond false true (ray 1 a b) (ray 1 a b) +
      bond true false (ray 1 e 0) (ray 1 a b)) = 0)
    (dark3 : read (bond true true (ray 1 a b) (ray 1 e 0)) = 0) :
    step (tri (ray 1 a b) (ray 1 a b) (ray 1 e 0)) =
      tri 0 (ray 1 (adjusted a e) (adjusted b (-e))) (ray (-1) (adjusted a e) (adjusted b e)) := by
  refine tri_step _ _ _ _ _ (by simpa [eta] using reverse_dark true false a a b 1)
    dark3 dark0 ?_ ?_
  all_goals
    first | apply read_signed (Or.inl rfl) hv hl | apply read_signed (Or.inr rfl) hv hu
  all_goals
    simp [bond,ray,eta,abs_of_pos hb,abs_of_pos ha,adjusted]
    apply (div_eq_iff (by positivity)).mpr
    unfold Root at hr
    rw [← hr,hs]
    field_simp
    ring

def D2 (v l r : ℝ) := 16/11+(l+r)*(8*v*(r+l)+20*l*r)
def X2 (v l r : ℝ) := ((4*l*r+8*v*(r-l))*(l+r))/D2 v l r-τ
def B2 (v l r : ℝ) := (20*l*r*(l+r)-8*v*(l+r)^2)/D2 v l r-τ

lemma dswap (v l r : ℝ) : D2 v r l = D2 v l r := by unfold D2; ring

theorem split_signals (v l r : ℝ) :
    X2 v l r + X2 v r l = 8*l*r*(l+r)/D2 v l r-2*τ ∧
    X2 v l r - X2 v r l = 16*v*(r-l)*(l+r)/D2 v l r := by
  unfold X2
  rw [dswap v l r]
  constructor <;> ring

theorem pulse_second {v l r : ℝ} (hv : 0<v) (hl : 0<l) (hr : 0<r)
    (hx : 0<X2 v l r) (hy : 0<X2 v r l) (hz : 0<B2 v l r)
    (dark0 : read (bond true false (ray (-1) v r) (ray 1 v l)) = 0)
    (dark1 : read (bond false false (ray (-1) v r) (ray 1 v l)) = 0) :
    step (tri 0 (ray 1 v l) (ray (-1) v r)) =
      fun i => profile false (-1) (X2 v l r) (X2 v r l) (B2 v l r) (i-2) := by
  have L : read (bond false true (ray 1 v l) (ray (-1) v r)) =
      ray (-1) (X2 v l r) (B2 v l r) := by
    apply read_signed (Or.inr rfl) hx hz <;>
      simp [bond,ray,eta,abs_of_pos hv,abs_of_pos hl,abs_of_pos hr,X2,B2,D2] <;> ring
  have R : read (bond true true (ray 1 v l) (ray (-1) v r)) =
      ray (-1) (X2 v r l) (B2 v l r) := by
    apply read_signed (Or.inr rfl) hy hz <;>
      simp [bond,ray,eta,abs_of_pos hv,abs_of_pos hl,abs_of_pos hr,X2,B2,D2] <;> ring
  funext i k
  by_cases h : -2 ≤ i ∧ i ≤ 4
  · obtain ⟨_,_⟩ := h
    cases k <;> interval_cases i <;> norm_num [step,stencil,tri,profile,L,R,dark0,dark1,eta]
  have e (d : ℤ) (hd : -2 ≤ d ∧ d ≤ 2) (m : Bool) :
      tri 0 (ray 1 v l) (ray (-1) v r) (i+d) m = 0 := by
    simp [tri,show i+d ≠ 1 by omega,show i+d ≠ 0 by omega,show i+d ≠ 2 by omega]
  unfold step stencil
  simp only [e (-1) (by decide),e (-2) (by decide),e 1 (by decide),e 2 (by decide),e 0 (by decide)]
  simp [profile,show i-2 ≠ 0 by omega,show i-2 ≠ 1 by omega]

theorem write_polarity {v b e : ℝ} (hv : 0<v)
    (hl : 0<adjusted b (-e)) (hr : 0<adjusted b e) :
    let l := adjusted b (-e)
    let r := adjusted b e
    (X2 v l r > X2 v r l ↔ 0<e) ∧ (X2 v l r < X2 v r l ↔ e<0) := by
  have a : adjusted b e - adjusted b (-e) = 2*e/(4+|e|) := by
    unfold adjusted
    rw [abs_neg]
    ring
  dsimp only
  have h (l r : ℝ) (lo : 0<l) (ro : 0<r) :
      X2 v l r > X2 v r l ↔ 0<r-l := by
    change X2 v r l < X2 v l r ↔ _
    rw [← sub_pos, (split_signals v l r).2,div_pos_iff_of_pos_right
      (by unfold D2; positivity),mul_pos_iff_of_pos_right (by positivity),
      mul_pos_iff_of_pos_left (by positivity)]
  constructor
  · rw [h _ _ hl hr,a,div_pos_iff_of_pos_right (by positivity),
      mul_pos_iff_of_pos_left (by norm_num)]
  · change X2 v (adjusted b e) (adjusted b (-e)) > X2 v (adjusted b (-e)) (adjusted b e) ↔ _
    rw [h _ _ hr hl,← neg_sub (adjusted b e),a,neg_pos,div_lt_iff₀ (by positivity),zero_mul]
    constructor <;> intro <;> linarith

open Filter Topology

lemma quiet_near {f : ℝ → Vec} (c : ContinuousAt f 0)
    (z : (f 0).1 = 0) (w : (f 0).2.1 = 0) (d : 0 < 16/11+(f 0).2.2) :
    ∀ᶠ e in 𝓝 0, read (f e) = 0 := by
  have silent (g : ℝ → ℝ) (a : ContinuousAt g 0) (h : g 0 = 0) :
      ∀ᶠ e in 𝓝 0, clip (g e) = 0 := by
    have range : Set.Ioo (-τ) τ ∈ 𝓝 (g 0) := by rw [h]; apply Ioo_mem_nhds <;> norm_num [τ]
    filter_upwards [a.preimage_mem_nhds range] with e he
    change -τ < g e ∧ g e < τ at he
    unfold clip shrinkTau
    unfold τ at he
    rw [if_neg (not_lt.mpr he.2.le),if_neg (not_lt.mpr he.1.le)]
  have cd : ContinuousAt (fun t => 16/11+(f t).2.2) 0 := continuousAt_const.add c.snd.snd
  have i := silent _ (c.fst.div cd d.ne') (by simp [z])
  have j := silent _ (c.snd.fst.div cd d.ne') (by simp [w])
  filter_upwards [i,j] with e a b
  exact Prod.ext a (Prod.ext b b)

lemma positive_near {f : ℝ → ℝ} (c : ContinuousAt f 0) (z : 0 < f 0) :
    ∀ᶠ e in 𝓝 0, 0 < f e := c.preimage_mem_nhds (Ioi_mem_nhds z)

@[fun_prop] lemma adjusted_cont (x : ℝ) : Continuous (adjusted x) := by
  unfold adjusted
  apply Continuous.sub _ continuous_const
  exact Continuous.div (by fun_prop) (by fun_prop) (fun _ => by positivity)

@[simp] lemma adjusted_zero (x : ℝ) : adjusted x 0 = x := by
  unfold adjusted
  rw [abs_zero]; ring

@[fun_prop] lemma bond_cont (o k : Bool) {f g : ℝ → Vec}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun t => bond o k (f t) (g t)) := by
  unfold bond
  fun_prop

def aa (a b e : ℝ) := X2 (adjusted a e) (adjusted b (-e)) (adjusted b e)
def bb (a b e : ℝ) := B2 (adjusted a e) (adjusted b (-e)) (adjusted b e)
def cc (a b e : ℝ) := X2 (adjusted a e) (adjusted b e) (adjusted b (-e))

set_option maxHeartbeats 2000000 in
theorem writing_near {a b : ℝ} (hb : 0<b) (ha : 0<a) (hr : Root b) (hs : a=b/4-τ) :
    ∀ᶠ e in 𝓝 (0:ℝ),
      step^[2] (tri (ray 1 a b) (ray 1 a b) (ray 1 e 0)) =
        (fun i => profile false (-1) (aa a b e) (cc a b e) (bb a b e) (i-2)) ∧
      0 < aa a b e ∧ 0 < cc a b e ∧ 0 < bb a b e ∧
      (aa a b e > cc a b e ↔ 0 < e) ∧ (aa a b e < cc a b e ↔ e < 0) := by
  have q0 := quiet_near (f:=fun e => bond false true (ray 1 a b) (ray 1 a b) +
      bond true false (ray 1 e 0) (ray 1 a b))
      (by apply Continuous.continuousAt; unfold ray; fun_prop)
      (by simp [bond,ray,eta]) (by simp [bond,ray,eta])
      (by simp [bond,ray,eta,abs_of_pos ha,abs_of_pos hb]; positivity)
  have q3 := quiet_near (f:=fun e => bond true true (ray 1 a b) (ray 1 e 0))
      (by apply Continuous.continuousAt; unfold ray; fun_prop)
      (by simp [bond,ray,eta]) (by simp [bond,ray,eta])
      (by simp [bond,ray,eta])
  have q (o : Bool) := quiet_near (f:=fun e =>
      bond o false (ray (-1) (adjusted a e) (adjusted b e)) (ray 1 (adjusted a e) (adjusted b (-e))))
      (by apply Continuous.continuousAt; unfold ray; fun_prop)
      (by simp [bond,ray,eta]) (by simp [bond,ray,eta])
      (by simp [bond,ray,eta,abs_of_pos ha,abs_of_pos hb]; positivity)
  have d : D2 a b b = 32*b^2 := by
    unfold D2; unfold Root at hr
    rw [← hr,hs]; ring
  have h : X2 a b b = a := by
    unfold X2
    rw [d,hs]
    field_simp
    ring
  have j : B2 a b b = b := by
    unfold B2
    rw [d,hs]
    field_simp
    ring
  have z : D2 a b b ≠ 0 := by rw [d]; positivity
  have u : ContinuousAt (aa a b) 0 := by
    unfold aa X2
    apply ContinuousAt.sub _ continuousAt_const
    exact ContinuousAt.div (by fun_prop) (by unfold D2; fun_prop) (by simpa)
  have v : ContinuousAt (cc a b) 0 := by
    unfold cc X2
    apply ContinuousAt.sub _ continuousAt_const
    exact ContinuousAt.div (by fun_prop) (by unfold D2; fun_prop) (by simpa)
  have r : ContinuousAt (bb a b) 0 := by
    unfold bb B2
    apply ContinuousAt.sub _ continuousAt_const
    exact ContinuousAt.div (by fun_prop) (by unfold D2; fun_prop) (by simpa)
  filter_upwards [q0,q3,q true,q false,positive_near u (by simpa [aa,h]),
    positive_near v (by simpa [cc,h]),positive_near r (by simpa [bb,j]),
    positive_near (adjusted_cont a).continuousAt (by simpa),
    positive_near (adjusted_cont b).continuousAt (by simpa),
    positive_near (f:=fun e => adjusted b (-e)) (by fun_prop) (by simpa)]
    with e l0 l3 k m x y g t i n
  refine ⟨?_,x,y,g,write_polarity t n i⟩
  rw [Function.iterate_succ_apply,Function.iterate_one,pulse_first hb ha hr hs t n i l0 l3]
  exact pulse_second t n i x y g k m

end
end Genesis.TransportLaws
