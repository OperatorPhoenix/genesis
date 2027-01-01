import Genesis.Core.Substrate

-- Released under MIT + No Capture License (MITNC-1.1) as described in the file LICENSE.

/-!
# GENESIS • the stationary square

The real-valued, undriven baseline uses two registers per site. Its primary row
has four negative cubic terms of weight 4 and six positive cubic terms of
weight 8. Its memory row copies the local primary with weight 8. The canonical
gain is divided out, leaving leak 16/11. No claim about machine rounding,
ignition, or unrestricted phase perturbations is needed.
-/
namespace Genesis.SquareLaws
open Genesis.Core.Substrate
noncomputable section

/-- Any collection of coordinates gating all its own transmitting terms
remains dark under autonomous OL1. Shunts need no gating hypothesis. -/
theorem gated_silence_forever {N : ℕ} (G : OneLawHypergraph N)
    (g l τ : ℝ) (hτ : 0 ≤ τ) (S : Set (Fin N))
    (gate : ∀ i ∈ S, ∀ e ∈ G.incoming i, e.sign ≠ .zero → ∃ j ∈ e.factors, j ∈ S)
    (z : Fin N → ℝ) (hz : ∀ i ∈ S, z i = 0) (n : ℕ) :
    ∀ i ∈ S, ol1Iter g l τ G (fun _ _ => 0) z n i = 0 := by
  induction n with
  | zero => exact hz
  | succ n ih =>
    intro i hi
    refine ol1Step_exactDarkRest_of_gatedTerms g l τ hτ G _ _ i rfl ?_
    intro e he hs
    obtain ⟨j, hj, h⟩ := gate i hi e he hs
    exact ⟨j, hj, ih j h⟩

/-- Generic symmetry obstruction, independent of support locking. -/
theorem signed_symmetry_iterate {X : Type*} [Neg X] (F R : X → X)
    (odd : ∀ z, F (-z) = -F z) (equiv : ∀ z, R (F z) = F (R z))
    (z : X) (hz : R z = -z) (t : ℕ) :
    R (F^[t] z) = -(F^[t] z) := by
  induction t with
  | zero => exact hz
  | succ t ih => rw [Function.iterate_succ_apply', equiv, ih, odd]

/-- A nonempty finite support in an integer plane cannot contain a nontrivial
translate of itself. On a torus, wraparound must be checked separately. -/
theorem finite_shift_pinned (S : Set (ℤ × ℤ)) (hf : S.Finite) (hn : S.Nonempty)
    (d : ℤ × ℤ) (h : ∀ i ∈ S, i + d ∈ S) : d = 0 := by
  obtain ⟨i,hi⟩ := hn
  have all (n : ℕ) : i + n • d ∈ S := by
    induction n with
    | zero => simpa using hi
    | succ n ih => simpa only [succ_nsmul, add_assoc] using h _ ih
  by_contra hd
  let f : ℕ → S := fun n => ⟨i + n • d, all n⟩
  have inj : Function.Injective f := by
    intro m n eq
    have e : m • d = n • d := add_left_cancel (congrArg Subtype.val eq : i + m • d = i + n • d)
    have dx : d.1 ≠ 0 ∨ d.2 ≠ 0 := by
      by_contra! h0
      exact hd (Prod.ext h0.1 h0.2)
    rcases dx with x|y
    · have e1 := congrArg Prod.fst e
      change m • d.1 = n • d.1 at e1
      simp only [nsmul_eq_mul] at e1
      exact_mod_cast mul_right_cancel₀ x e1
    · have e2 := congrArg Prod.snd e
      change m • d.2 = n • d.2 at e2
      simp only [nsmul_eq_mul] at e2
      exact_mod_cast mul_right_cancel₀ y e2
  letI := hf.fintype
  letI : Finite ℕ := Finite.of_injective f inj
  exact not_finite ℕ

abbrev Cell := ℝ × ℝ
abbrev Site := Fin 12 × Fin 12
abbrev Field := Site → Cell

def clip (x : ℝ) := shrinkTau (1/2^20) x
def gain (u : ℝ) := clip (u / (16/11 + u))
def advance (a b : ℝ) := gain (16*a^2*b)
def remember (a : ℝ) := gain (8*a)
def Safe (a b : ℝ) := a ∈ Set.Icc (3/4 : ℝ) 1 ∧ b ∈ Set.Icc (4/5 : ℝ) 1

@[simp] lemma clip_zero : clip 0 = 0 := shrinkTau_zero (by norm_num)

@[simp] lemma clip_neg (x : ℝ) : clip (-x) = -clip x := by
  unfold clip shrinkTau
  split_ifs <;> linarith

private lemma gain_bounds (u : ℝ) (hu : 6 ≤ u) :
    gain u ∈ Set.Icc (4/5 : ℝ) 1 := by
  have hd : 0 < 16/11 + u := by linarith
  have low : 4/5 + 1/2^20 < u/(16/11 + u) :=
    (lt_div_iff₀ hd).mpr (by linarith)
  have high : u/(16/11 + u) < 1 := (div_lt_iff₀ hd).mpr (by linarith)
  unfold gain clip shrinkTau
  rw [if_pos (show 1/2^20 < u/(16/11+u) by linarith)]
  exact ⟨by linarith, by linarith⟩

theorem rectangle {a b : ℝ} (h : Safe a b) : Safe (advance a b) (remember a) := by
  obtain ⟨⟨ha,_⟩,hb,_⟩ := h
  have hsq : 9/16 ≤ a^2 := by nlinarith
  have hl : 6 ≤ 16*a^2*b := by nlinarith [mul_nonneg (sub_nonneg.mpr hsq) (sub_nonneg.mpr hb)]
  obtain ⟨l,u⟩ := gain_bounds _ hl
  exact ⟨⟨by unfold advance; linarith,u⟩,gain_bounds _ (by linarith)⟩

def pairs (a b c d : ℝ) := a*b + a*c + a*d + b*c + b*d + c*d

/-- Full four-neighbor law. Multiplicities on the six pairs enter the load
before signed cancellation. -/
def localStep (z : Cell) (a b c d : ℝ) : Cell :=
  let sq := a^2 + b^2 + c^2 + d^2
  (clip ((z.2 * (-4*sq + 8*pairs a b c d)) /
    (16/11 + |z.2| * (4*sq + 8*pairs |a| |b| |c| |d|))),
   clip (8*z.1 / (16/11 + 8*|z.1|)))

def step {I : Type*} (N E S W : I → I) (z : I → Cell) (i : I) : Cell :=
  localStep (z i) (z (N i)).1 (z (E i)).1 (z (S i)).1 (z (W i)).1

theorem silence {I : Type*} (N E S W : I → I) (z : I → Cell)
    (i : I) (h : z i = 0) (t : ℕ) : (step N E S W)^[t] z i = 0 := by
  induction t with
  | zero => exact h
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    rw [step, ih]
    change localStep (0,0) _ _ _ _ = (0,0)
    simp [localStep]

theorem no_recruitment {I : Type*} (N E S W : I → I) (z : I → Cell)
    (t : ℕ) (v : I → Cell) (i : I) (h : z i = 0) (hv : v i ≠ 0) :
    (step N E S W)^[t] z ≠ v :=
  fun e => hv (e ▸ silence N E S W z i h t)

/-- Reflection about a fixed center eliminates rigid drift even for an update
which can recruit previously empty sites. The nonempty finite support is in
the unwrapped plane. The final field may differ internally. -/
theorem no_drift_of_symmetry (F : (ℤ × ℤ → Cell) → (ℤ × ℤ → Cell))
    (c : ℤ × ℤ) (odd : ∀ z, F (-z) = -F z)
    (eqv : ∀ z, (fun i => F z (c-i)) = F (fun i => z (c-i)))
    (z : ℤ × ℤ → Cell) (hz : ∀ i, z (c-i) = -z i)
    (hf : {i | z i ≠ 0}.Finite) (hn : ∃ i, z i ≠ 0)
    (t : ℕ) (d : ℤ × ℤ) (moves : ∀ i, F^[t] z (i+d) ≠ 0 ↔ z i ≠ 0) : d = 0 := by
  have hR := signed_symmetry_iterate F (fun u i => u (c-i)) odd eqv z (funext hz) t
  have twice : -d + -d = 0 := by
    apply finite_shift_pinned _ hf hn
    intro i hi
    change z i ≠ 0 at hi
    have ha : z (c-i) ≠ 0 := by rw [hz]; exact neg_ne_zero.mpr hi
    have hb := (moves _).mpr ha
    have hc : F^[t] z (c-(c-i+d)) ≠ 0 := by
      rw [show F^[t] z (c-(c-i+d)) = - F^[t] z (c-i+d) from congrFun hR _]
      exact neg_ne_zero.mpr hb
    rw [show c-(c-i+d) = i-d-d+d by abel] at hc
    have hd := (moves _).mp hc
    change z (i+(-d + -d)) ≠ 0
    rwa [show i+(-d + -d) = i-d-d by abel]
  have h1 := congrArg Prod.fst twice
  have h2 := congrArg Prod.snd twice
  change -d.1 + -d.1 = 0 at h1
  change -d.2 + -d.2 = 0 at h2
  exact Prod.ext (show d.1 = 0 by omega) (show d.2 = 0 by omega)

theorem local_odd (p : Cell) (a b c d : ℝ) :
    localStep (-p) (-a) (-b) (-c) (-d) = -localStep p a b c d := by
  simp [localStep, pairs, neg_div]

theorem local_turn (p : Cell) (a b c d : ℝ) :
    localStep p c d a b = localStep p a b c d := by
  have turn (x y z w : ℝ) : pairs z w x y = pairs x y z w := by unfold pairs; ring
  unfold localStep
  rw [turn a b c d, turn |a| |b| |c| |d|, show c^2+d^2+a^2+b^2 = a^2+b^2+c^2+d^2 by ring]

def N (i : Site) : Site := (i.1-1,i.2)
def E (i : Site) : Site := (i.1,i.2+1)
def S (i : Site) : Site := (i.1+1,i.2)
def W (i : Site) : Site := (i.1,i.2-1)
def tick : Field → Field := step N E S W
def turn (z : Field) : Field := fun i => z ((11,11) - i)

theorem tick_odd (z : Field) : tick (-z) = -tick z := by
  funext i
  exact local_odd _ _ _ _ _

theorem tick_turn (z : Field) : turn (tick z) = tick (turn z) := by
  funext i
  let f : Site → Site := fun j => (11,11)-j
  have n : N (f i) = f (S i) := by ext <;> simp [N,f,S]; abel_nf
  have e : E (f i) = f (W i) := by ext <;> simp [E,f,W]; abel_nf
  have s : S (f i) = f (N i) := by ext <;> simp [S,f,N]; abel_nf
  have w : W (f i) = f (E i) := by ext <;> simp [W,f,E]; abel_nf
  change localStep _ (z (N (f i))).1 (z (E (f i))).1 (z (S (f i))).1 (z (W (f i))).1 = _
  rw [n,e,s,w]
  exact local_turn _ _ _ _ _

theorem tick_half_turn (z : Field) (h : turn z = -z) (t : ℕ) :
    turn (tick^[t] z) = -(tick^[t] z) :=
  signed_symmetry_iterate tick turn tick_odd tick_turn z h t

def patch (a b c d : Cell) (i : Site) : Cell :=
  if i = (5,5) then a else if i = (5,6) then b else
  if i = (6,6) then c else if i = (6,5) then d else 0

def pairStep (p : Cell) (a b : ℝ) : Cell := localStep p a b 0 0

theorem tick_patch (a b c d : Cell) :
    tick (patch a b c d) = patch (pairStep a b.1 d.1) (pairStep b a.1 c.1)
      (pairStep c b.1 d.1) (pairStep d a.1 c.1) := by
  funext i
  by_cases h1 : i = (5,5)
  · subst i
    simp (config := {decide := true}) [tick, step, patch, pairStep,localStep,pairs]
  by_cases h2 : i = (5,6)
  · subst i
    simp (config := {decide := true}) [tick, step, patch, pairStep,localStep,pairs,
      add_comm, mul_comm]
  by_cases h3 : i = (6,6)
  · subst i
    simp (config := {decide := true}) [tick, step, patch, pairStep,localStep,pairs]
  by_cases h4 : i = (6,5)
  · subst i
    simp (config := {decide := true}) [tick, step, patch, pairStep,localStep,pairs]
  have hp : patch a b c d i = 0 := by simp [patch,h1,h2,h3,h4]
  have hz := silence N E S W _ i hp 1
  rw [show tick (patch a b c d) i = 0 from hz]
  simp [patch,h1,h2,h3,h4]

def orient (s : Bool) (x : ℝ) := if s then x else -x
def ax (s : Bool) (x : ℝ) : Cell := (orient s x,0)
def ay (s : Bool) (x : ℝ) : Cell := (0,orient s x)

lemma copy_axis {a : ℝ} (ha : 0 ≤ a) (s : Bool) (p q : ℝ) :
    pairStep (ax s a) p q = ay s (remember a) := by
  cases s <;> simp [pairStep, localStep, ax, ay, orient, remember, gain, abs_of_nonneg ha, neg_div]

lemma flip_axis {a b : ℝ} (hb : 0 ≤ b) (s r : Bool) :
    pairStep (ay s b) (ax r a).1 (ax (!r) a).1 = ax (!s) (advance a b) := by
  have hab : |a| * |a| = a^2 := by rw [← sq, sq_abs]
  have hn : -(4*(a^2+a^2)) + -(8*(a*a)) = -(16*a^2) := by ring
  have hp : 4*(a^2+a^2)+8*a^2 = 16*a^2 := by ring
  cases s <;> cases r <;>
    simp [pairStep,localStep,ax,ay,orient,advance,gain,pairs,abs_of_nonneg hb,
      hab,hn,hp, mul_comm b,neg_div]

/-- Two free sign choices encode phase and handedness. -/
def horizontal (s r : Bool) (a b : ℝ) :=
  patch (ax s a) (ay r b) (ax (!s) a) (ay (!r) b)
def vertical (s r : Bool) (a b : ℝ) :=
  patch (ay s b) (ax (!r) a) (ay (!s) b) (ax r a)

theorem horizontal_tick {a b : ℝ} (h : Safe a b) (s r : Bool) :
    tick (horizontal s r a b) = vertical s r (advance a b) (remember a) := by
  have ha : 0 ≤ a := le_trans (by norm_num) h.1.1
  have hb : 0 ≤ b := le_trans (by norm_num) h.2.1
  unfold horizontal vertical
  rw [tick_patch,copy_axis ha,flip_axis hb,copy_axis ha,flip_axis hb,Bool.not_not]

theorem vertical_tick {a b : ℝ} (h : Safe a b) (s r : Bool) :
    tick (vertical s r a b) = horizontal (!s) (!r) (advance a b) (remember a) := by
  have ha : 0 ≤ a := le_trans (by norm_num) h.1.1
  have hb : 0 ≤ b := le_trans (by norm_num) h.2.1
  unfold vertical horizontal
  rw [tick_patch]
  have aux (t : Bool) :
      pairStep (ay t b) (ax (!r) a).1 (ax r a).1 = ax (!t) (advance a b) := by
    simpa only [Bool.not_not] using flip_axis (a:=a) hb t (!r)
  rw [aux,copy_axis ha,aux,copy_axis ha,Bool.not_not,Bool.not_not]

/-- At every fourth tick the same sign pattern returns. The two amplitudes
are allowed to change. Equal and opposite initial sign bits realize the two
cyclic orders of compass directions. -/
theorem four_step_sign_cycle {a b : ℝ} (h : Safe a b) (s r : Bool) (k : ℕ) :
    ∃ u v, Safe u v ∧ tick^[4*k] (horizontal s r a b) = horizontal s r u v := by
  induction k with
  | zero => exact ⟨a,b,h,by simp⟩
  | succ k ih =>
    obtain ⟨u,v,hu,he⟩ := ih
    have h1 := rectangle hu
    have h2 := rectangle h1
    have h3 := rectangle h2
    refine ⟨_,_,rectangle h3,?_⟩
    rw [Nat.mul_succ,add_comm,Function.iterate_add_apply,he]
    change tick (tick (tick (tick _))) = _
    rw [horizontal_tick hu,vertical_tick h1,horizontal_tick h2,vertical_tick h3,
      Bool.not_not,Bool.not_not]

end
end Genesis.SquareLaws
