import Genesis.Core.Substrate

-- Released under MIT + No Capture License (MITNC-1.1) as described in the file LICENSE.

/-! Bell budgets for bounded signed transcripts. All four counterfactual worlds
use one latent coordinate. Densities allow distinct setting-conditioned samples.
Distances below bound actual one-tick dependencies, with no interpretation as
distances inferred by internal observers. -/
noncomputable section
namespace Genesis.BellLaws
open MeasureTheory

-- Local scalar step adapted from GeodesicRelationalQuantumLaws,
-- geodesic_bell_local_chsh_bound on emergent_matter_arche_geodesic.
theorem local_bound
    (a0 a1 b0 b1 : ℝ) (ha0 : |a0| ≤ 1) (ha1 : |a1| ≤ 1) (hb0 : |b0| ≤ 1) (hb1 : |b1| ≤ 1) :
    |a0 * b0 + a0 * b1 + a1 * b0 - a1 * b1| ≤ 2 := by
  have hrew : a0 * b0 + a0 * b1 + a1 * b0 - a1 * b1 = a0 * (b0 + b1) + a1 * (b0 - b1) := by ring
  rw [hrew]
  have h1 : |a0 * (b0 + b1)| ≤ |b0 + b1| := by
    rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) ha0
  have h2 : |a1 * (b0 - b1)| ≤ |b0 - b1| := by
    rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) ha1
  have hsum : |b0 + b1| + |b0 - b1| ≤ 2 := by
    have hb0' := abs_le.1 hb0
    have hb1' := abs_le.1 hb1
    rcases le_total 0 (b0 + b1) with hpos1 | hneg1 <;>
      rcases le_total 0 (b0 - b1) with hpos2 | hneg2
    · rw [abs_of_nonneg hpos1, abs_of_nonneg hpos2]; linarith
    · rw [abs_of_nonneg hpos1, abs_of_nonpos hneg2]; linarith
    · rw [abs_of_nonpos hneg1, abs_of_nonneg hpos2]; linarith
    · rw [abs_of_nonpos hneg1, abs_of_nonpos hneg2]; linarith
  exact le_trans (abs_add_le _ _) (le_trans (add_le_add h1 h2) hsum)

abbrev Table := Bool → Bool → ℝ
def unitBox (a : Table) := ∀ x y, |a x y| ≤ 1
def remote (a b : Table) :=
  |a false true - a false false| + |a true true - a true false| +
  |b true false - b false false| + |b true true - b false true|

def score (w a b : Table) :=
  w false false * (a false false * b false false) +
  w false true * (a false true * b false true) +
  w true false * (a true false * b true false) -
  w true true * (a true true * b true true)

def total (w : Table) := w false false + w false true + w true false + w true true

theorem response (a b : Table) (ha : unitBox a) (hb : unitBox b) :
    |score (fun _ _ => 1) a b| ≤ 2 + remote a b := by
  have h := local_bound _ _ _ _ (ha false false) (ha true false)
    (hb false false) (hb false true)
  have err (x y : ℝ) (hy : |y| ≤ 1) : -|x| ≤ x*y ∧ x*y ≤ |x| :=
    abs_le.mp (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hy)
  have e := err (a false true - a false false) _ (hb false true)
  have f := err (b true false - b false false) _ (ha true false)
  have g := err (a true true - a true false) _ (hb true true)
  have i := err (b true true - b false true) _ (ha true false)
  unfold score remote
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp h,e,f,g,i]

theorem budget (w a b : Table) (ha : unitBox a) (hb : unitBox b)
    (m d : ℝ) (hm : 0 ≤ m) (hw : ∀ x y, m ≤ w x y)
    (hd : min 2 (remote a b) ≤ d) :
    |score w a b| ≤ total w - 2*m + m*d := by
  have rem (x y : Bool) : -(w x y - m) ≤ (w x y - m)*(a x y*b x y) ∧
      (w x y - m)*(a x y*b x y) ≤ w x y - m := by
    apply abs_le.mp
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr (hw x y)),abs_mul]
    exact mul_le_of_le_one_right (sub_nonneg.mpr (hw x y))
      ((mul_le_of_le_one_right (abs_nonneg _) (hb x y)).trans (ha x y))
  have alg : |score (fun _ _ => 1) a b| ≤ 4 := by
    have prod (x y : Bool) : -1 ≤ a x y*b x y ∧ a x y*b x y ≤ 1 :=
      abs_le.mp (by rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (hb x y)).trans (ha x y))
    unfold score
    apply abs_le.mpr
    constructor <;> linarith only [prod false false,prod false true,prod true false,prod true true]
  have h : |score (fun _ _ => 1) a b| ≤ 2+d := by
    rcases min_le_iff.mp hd with l|l
    · linarith only [alg,l]
    · linarith only [response a b ha hb,l]
  have q := abs_le.mp (show |m*score (fun _ _ => 1) a b| ≤ m*(2+d) by
    rw [abs_mul,abs_of_nonneg hm]; exact mul_le_mul_of_nonneg_left h hm)
  unfold score at q ⊢
  unfold total
  apply abs_le.mpr
  constructor <;> linarith only [q,rem false false,rem false true,rem true false,rem true true]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Each setting may use its own normalized density. m is any common
subdensity, optimally the pointwise minimum. d may charge two on the
union of remote differences and zero elsewhere, or use the smaller
clipped variation. -/
theorem robust (w a b : Ω → Table) (m d : Ω → ℝ)
    (ha : ∀ i, unitBox (a i)) (hb : ∀ i, unitBox (b i))
    (hw : ∀ x y, Integrable (fun i => w i x y) μ)
    (hn : ∀ x y, (∫ i, w i x y ∂μ) = 1)
    (hm : ∀ i, 0 ≤ m i) (hle : ∀ i x y, m i ≤ w i x y)
    (hd : ∀ i, min 2 (remote (a i) (b i)) ≤ d i)
    (mi : Integrable m μ) (di : Integrable (fun i => m i * d i) μ)
    (si : Integrable (fun i => score (w i) (a i) (b i)) μ) :
    |∫ i, score (w i) (a i) (b i) ∂μ| ≤
      2 + 2*(1 - ∫ i, m i ∂μ) + ∫ i, m i * d i ∂μ := by
  have ti : Integrable (fun i => total (w i)) μ :=
    (((hw false false).add (hw false true)).add (hw true false)).add (hw true true)
  have ht : (∫ i, total (w i) ∂μ) = 4 := by
    unfold total
    erw [integral_add (((hw false false).add (hw false true)).add (hw true false)) (hw true true),
      integral_add ((hw false false).add (hw false true)) (hw true false),
      integral_add (hw false false) (hw false true),hn,hn,hn,hn]
    norm_num
  have h := integral_mono si.abs ((ti.sub (mi.const_mul 2)).add di)
    (fun i => budget _ _ _ (ha i) (hb i) _ _ (hm i) (hle i) (hd i))
  simp only [Pi.add_apply,Pi.sub_apply] at h
  erw [integral_add (ti.sub (mi.const_mul 2)) di,integral_sub ti (mi.const_mul 2),
    integral_const_mul,ht] at h
  refine (abs_integral_le_integral_abs).trans (h.trans ?_)
  exact le_of_eq (by ring)

/-- A readout can use many sites and observation times, for instance an
entire local transcript including an internal clock and a stopping flag. -/
structure Lab (V S : Type*) where
  site : Bool → ℕ → V → Prop
  read : Bool → (ℕ → V → S) → ℝ
  bounded : ∀ x f, |read x f| ≤ 1
  supported : ∀ x f g, (∀ t v, site x t v → f t v = g t v) → read x f = read x g

variable {V S : Type*}

structure Micro (V S : Type*) where
  dist : V → V → ℕ
  self : ∀ v, dist v v = 0
  tri : ∀ u v w, dist u w ≤ dist u v + dist v w
  radius : ℕ
  tick : (V → S) → V → S
  locality : ∀ u u' v, (∀ w, dist v w ≤ radius → u w = u' w) → tick u v = tick u' v

def outcome (M : Micro V S) (L : Lab V S) (x : Bool) (u : V → S) :=
  L.read x (fun t => M.tick^[t] u)

def shield (M : Micro V S) (L : Lab V S) (x : Bool) (u v : V → S) :=
  ∀ t r, L.site x t r → ∀ w, M.dist r w ≤ M.radius * t → u w = v w

theorem screened (M : Micro V S) (L : Lab V S) (x : Bool) (u v : V → S)
    (h : shield M L x u v) : outcome M L x u = outcome M L x v :=
  L.supported x _ _ fun t r hr =>
    Genesis.Core.Substrate.localLaw_lightCone M.dist M.self M.tri M.radius M.tick M.locality t u v r (h t r hr)

def alice (M : Micro V S) (L : Lab V S) (u : Bool → Bool → V → S) : Table :=
  fun x y => outcome M L x (u x y)

def bob (M : Micro V S) (L : Lab V S) (u : Bool → Bool → V → S) : Table :=
  fun x y => outcome M L y (u x y)

def isolated (M : Micro V S) (A B : Lab V S) (u : Bool → Bool → V → S) :=
  (∀ x, shield M A x (u x true) (u x false)) ∧
  (∀ y, shield M B y (u true y) (u false y))

theorem no_remote (M : Micro V S) (A B : Lab V S) (u : Bool → Bool → V → S)
    (h : isolated M A B u) : remote (alice M A u) (bob M B u) = 0 := by
  unfold remote alice bob
  simp only [screened M A _ _ _ (h.1 false),screened M A _ _ _ (h.1 true),
    screened M B _ _ _ (h.2 false),screened M B _ _ _ (h.2 true),sub_self,abs_zero,add_zero]


open Genesis.Core.Substrate

/-- Factor-based certificate, including zero-sign shunts. The geometry is
merely an upper bound on directed dependencies. Zero autonomous drive. -/
def arche {N : ℕ} (G : OneLawHypergraph N) (g leak τ : ℝ)
    (dist : Fin N → Fin N → ℕ) (self : ∀ v, dist v v = 0)
    (tri : ∀ u v w, dist u w ≤ dist u v + dist v w)
    (ρ : ℕ) (edge : ∀ v, ∀ e ∈ G.incoming v, ∀ j ∈ e.factors, dist v j ≤ ρ) :
    Micro (Fin N) ℝ where
  dist := dist
  self := self
  tri := tri
  radius := ρ
  tick := ol1Step g leak τ G 0
  locality := by
    intro u v i h
    have p : ∀ e ∈ G.incoming i, e.evalProd u = e.evalProd v :=
      fun e he => e.evalProd_congr (fun j hj => h j (edge i e he j hj))
    have s : G.signedSum u i = G.signedSum v i := by
      unfold OneLawHypergraph.signedSum
      congr 1
      exact List.map_congr_left fun e he => by rw [p e he]
    have d : G.denomSum u i = G.denomSum v i := by
      unfold OneLawHypergraph.denomSum
      congr 1
      exact List.map_congr_left fun e he => by rw [p e he]
    unfold ol1Step ol1Target
    rw [s,d]

def trial (M : Micro V S) (A B : Lab V S) (u : Bool → Bool → V → S) :=
  score (fun _ _ => 1) (alice M A u) (bob M B u)

/-- One common ensemble. An arbitrary measurable cover of all remote
differences suffices. The two wings may have a common past. -/
theorem exceptions [IsProbabilityMeasure μ] (M : Micro V S) (A B : Lab V S)
    (u : Ω → Bool → Bool → V → S) (bad : Set Ω) (meas : MeasurableSet bad)
    (good : ∀ i ∉ bad, remote (alice M A (u i)) (bob M B (u i)) = 0)
    (si : Integrable (fun i => trial M A B (u i)) μ) :
    |∫ i, trial M A B (u i) ∂μ| ≤ 2 + 2 * μ.real bad := by
  let d := bad.indicator (fun _ => (2 : ℝ))
  have di : Integrable d μ := (integrable_const (2:ℝ)).indicator meas
  have hd (i : Ω) : min 2 (remote (alice M A (u i)) (bob M B (u i))) ≤ d i := by
    by_cases h : i ∈ bad
    · simp [d,h]
    · simp [d,h,good i h]
  have h := robust (μ := μ) (fun _ _ _ => 1) (fun i => alice M A (u i))
    (fun i => bob M B (u i)) (fun _ => 1) d (fun _ x _ => A.bounded x _)
    (fun _ _ y => B.bounded y _) (fun _ _ => integrable_const _)
    (fun _ _ => by simp) (fun _ => zero_le_one) (fun _ _ _ => le_rfl)
    hd (integrable_const _) (by simpa using di) si
  have eq : (∫ i, d i ∂μ) = 2 * μ.real bad := by
    unfold d
    rw [integral_indicator meas,setIntegral_const,smul_eq_mul,mul_comm]
  simp only [one_mul,eq] at h
  simpa [trial] using h

theorem finite_cone [IsProbabilityMeasure μ] (M : Micro V S) (A B : Lab V S)
    (u : Ω → Bool → Bool → V → S) (h : ∀ i, isolated M A B (u i))
    (si : Integrable (fun i => trial M A B (u i)) μ) :
    |∫ i, trial M A B (u i) ∂μ| ≤ 2 := by
  simpa using exceptions M A B u ∅ MeasurableSet.empty
    (fun i _ => no_remote M A B _ (h i)) si

/-- Joint budget for the lost overlap and the part of the overlap
on which the microscopic cone check is inconclusive. -/
theorem weighted_cone (M : Micro V S) (A B : Lab V S)
    (u : Ω → Bool → Bool → V → S) (w : Ω → Table) (m : Ω → ℝ)
    (hw : ∀ x y, Integrable (fun i => w i x y) μ)
    (hn : ∀ x y, (∫ i, w i x y ∂μ) = 1)
    (hm : ∀ i, 0 ≤ m i) (hle : ∀ i x y, m i ≤ w i x y)
    (mi : Integrable m μ) (bad : Set Ω) (meas : MeasurableSet bad)
    (good : ∀ i ∉ bad, isolated M A B (u i))
    (si : Integrable (fun i => score (w i) (alice M A (u i)) (bob M B (u i))) μ) :
    |∫ i, score (w i) (alice M A (u i)) (bob M B (u i)) ∂μ| ≤
      2 + 2*(1 - ∫ i, m i ∂μ) + 2 * ∫ i in bad, m i ∂μ := by
  let d := bad.indicator (fun _ => (2 : ℝ))
  have eq : (fun i => m i * d i) = fun i => 2 * bad.indicator m i := by
    funext i
    by_cases h : i ∈ bad <;> simp [d,h,mul_comm]
  have hd (i : Ω) : min 2 (remote (alice M A (u i)) (bob M B (u i))) ≤ d i := by
    by_cases h : i ∈ bad
    · simp [d,h]
    · simp [d,h,no_remote M A B _ (good i h)]
  have h := robust (μ := μ) w (fun i => alice M A (u i)) (fun i => bob M B (u i))
    m d (fun _ x _ => A.bounded x _) (fun _ _ y => B.bounded y _) hw hn hm hle hd mi
    (by rw [eq]; exact (mi.indicator meas).const_mul _) si
  rw [eq,integral_const_mul,integral_indicator meas] at h
  exact h


/-- The local builders may depend on shared preparation data. Each writes
only its own region, and neither reads the other setting. -/
def prepare (left right : Set V) [DecidablePred (· ∈ left)] [DecidablePred (· ∈ right)]
    (base : V → S) (a b : Bool → V → S) (x y : Bool) (i : V) :=
  if i ∈ left then a x i else if i ∈ right then b y i else base i

def avoids (M : Micro V S) (L : Lab V S) (region : Set V) :=
  ∀ x t r, L.site x t r → ∀ i ∈ region, M.radius * t < M.dist r i

theorem independent_writes (M : Micro V S) (A B : Lab V S)
    (left right : Set V) [DecidablePred (· ∈ left)] [DecidablePred (· ∈ right)]
    (base : V → S) (a b : Bool → V → S)
    (hA : avoids M A right) (hB : avoids M B left) :
    isolated M A B (prepare left right base a b) := by
  constructor
  · intro x t r hr i hi
    have out : i ∉ right := fun h => (hA x t r hr i h).not_ge hi
    simp [prepare,out]
  · intro y t r hr i hi
    have out : i ∉ left := fun h => (hB y t r hr i h).not_ge hi
    simp [prepare,out]

/-- Required fraction at the target 2√2. Does not assert achievability. -/
theorem target {s loss affected : ℝ}
    (h : |s| ≤ 2 + 2*loss + 2*affected) (goal : 2*Real.sqrt 2 ≤ |s|) :
    Real.sqrt 2 - 1 ≤ loss + affected := by linarith

/-- A hidden remote flip can leave the entire one-shot marginal law
unchanged under a fair shared sign. Abstract tables, no wiring claim. -/
def parity (r : ℝ) : Table := fun x y => if x && y then -r else r

theorem hidden_flip (x y : Bool) :
    ({parity 1 x y, parity (-1) x y} : Multiset ℝ) = {1,-1} ∧
    score (fun _ _ => 1) (fun _ _ => 1) (parity 1) = 4 ∧
    score (fun _ _ => 1) (fun _ _ => -1) (parity (-1)) = 4 ∧
    remote (fun _ _ => 1) (parity 1) = 2 := by
  cases x <;> cases y <;> norm_num [score,parity,remote]
  exact Multiset.cons_swap _ _ _

end Genesis.BellLaws
