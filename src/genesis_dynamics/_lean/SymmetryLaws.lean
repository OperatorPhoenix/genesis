import Genesis.Core.Substrate

-- Released under MIT + No Capture License (MITNC-1.1) as described in the file LICENSE.

/-! Branching versus symmetry. No compatible choice of lifts of site
permutations is required. A path runs backwards from receiver to factor. -/
namespace Genesis.SymmetryLaws
open scoped Pointwise
open MulAction

variable {G H X V : Type} [Group G] [Group H] [Fintype H] [IsSimpleGroup H]

/-- A simple quotient larger than a permutation representation survives
restriction to its kernel. The section used for counting is only a function. -/
theorem kernel_surjects (π : G →* H) (onto : Function.Surjective π)
    {P : Type} [Group P] [Fintype P] (r : G →* P)
    (small : Fintype.card P < Fintype.card H) :
    ∀ h, ∃ g, π g = h ∧ r g = 1 := by
  have n : (r.ker.map π).Normal := (MonoidHom.normal_ker r).map π onto
  rcases n.eq_bot_or_eq_top with trivial | full
  · obtain ⟨s,hs⟩ := onto.hasRightInverse
    have inj : Function.Injective (fun h => r (s h)) := by
      intro a b e
      change r (s a) = r (s b) at e
      have he : (s a)⁻¹ * s b ∈ r.ker := by
        rw [MonoidHom.mem_ker,map_mul,map_inv,e,inv_mul_cancel]
      have u : π ((s a)⁻¹ * s b) ∈ r.ker.map π := ⟨_,he,rfl⟩
      rw [trivial,Subgroup.mem_bot,map_mul,map_inv,hs a,hs b] at u
      exact inv_mul_eq_one.mp u
    exact False.elim (small.not_ge (Fintype.card_le_of_injective _ inj))
  · intro h
    have mem : h ∈ r.ker.map π := by rw [full]; trivial
    obtain ⟨g,hg,e⟩ := mem
    exact ⟨g,e,hg⟩

theorem pin [MulAction G X] (π : G →* H) (onto : Function.Surjective π)
    (s : Finset X) (closed : ∀ g : G, ∀ x ∈ s, g • x ∈ s)
    (small : s.card.factorial < Fintype.card H) (x : X) (hx : x ∈ s) :
    ∀ h, ∃ g, π g = h ∧ g • x = x := by
  classical
  letI : MulAction G ↥s := {
    smul := fun g x => ⟨g • x.val, closed g x.val x.property⟩
    one_smul := fun x => Subtype.ext (one_smul G x.val)
    mul_smul := fun g k x => Subtype.ext (mul_smul g k x.val) }
  intro h
  obtain ⟨g,e,t⟩ := kernel_surjects π onto (MulAction.toPermHom G ↥s)
    (by simpa only [Fintype.card_perm,Fintype.card_coe] using small) h
  exact ⟨g,e,congrArg Subtype.val (Equiv.congr_fun t (⟨x,hx⟩ : ↥s))⟩

variable [MulAction G V] [DecidableEq V]

def rich (π : G →* H) (v : V) : Prop := ∀ h, ∃ g, π g = h ∧ g • v = v

def parent (row : V → Finset (Finset V)) (v w : V) :=
  ∃ e ∈ row v, w ∈ e

theorem climb (π : G →* H) (row : V → Finset (Finset V))
    (symm : ∀ (g : G) v, ∀ e ∈ row v, g • e ∈ row (g • v))
    (terms : ∀ v, (row v).card.factorial < Fintype.card H)
    (arity : ∀ v, ∀ e ∈ row v, e.card.factorial < Fintype.card H)
    {v w : V} (hv : rich π v) (edge : parent row v w) : rich π w := by
  obtain ⟨e,he,hw⟩ := edge
  let K := stabilizer G v
  let p := π.comp K.subtype
  have hp : Function.Surjective p := by
    intro h
    obtain ⟨g,u,t⟩ := hv h
    exact ⟨⟨g,t⟩,u⟩
  have closed : ∀ g : K, ∀ f ∈ row v, g • f ∈ row v := by
    intro g f hf
    have eq : g.val • v = v := g.property
    exact eq ▸ symm g.val v f hf
  let L := stabilizer K e
  have hl : Function.Surjective (p.comp L.subtype) := by
    intro h
    obtain ⟨g,u,t⟩ := pin p hp _ closed (terms v) e he h
    exact ⟨⟨g,t⟩,u⟩
  have factors : ∀ g : L, ∀ j ∈ e, g • j ∈ e := by
    intro g j hj
    have eq : g.val.val • e = e := g.property
    have a := (Finset.smul_mem_smul_finset_iff g.val.val).mpr hj
    rw [eq] at a
    exact a
  intro h
  obtain ⟨g,u,t⟩ := pin _ hl _ factors (arity v e he) w hw h
  exact ⟨g.val.val,u,t⟩


theorem all_depths (π : G →* H) (row : V → Finset (Finset V))
    (symm : ∀ (g : G) v, ∀ e ∈ row v, g • e ∈ row (g • v))
    (terms : ∀ v, (row v).card.factorial < Fintype.card H)
    (arity : ∀ v, ∀ e ∈ row v, e.card.factorial < Fintype.card H)
    {v w : V} (hv : rich π v) (path : Relation.ReflTransGen (parent row) v w) :
    rich π w := by
  induction path with
  | refl => exact hv
  | tail _ e ih => exact climb π row symm terms arity ih e

variable {m : ℕ}

theorem large (hm : 65 ≤ m) :
    Nat.factorial 64 < Fintype.card (alternatingGroup (Fin m)) := by
  letI : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr (by omega)
  rw [card_alternatingGroup,Fintype.card_fin]
  have q := Nat.factorial_le hm
  rw [show 65 = Nat.succ 64 from rfl, Nat.factorial_succ] at q
  have := Nat.factorial_pos 64
  omega

/-- All compatible pairs, without a splitting of the restriction map. -/
def lifts (G : Type) [Group G] [MulAction G V] (v : V) (site : Fin m → V) :
    Subgroup (G × alternatingGroup (Fin m)) where
  carrier := {p | p.1 • v = v ∧ ∀ i, p.1 • site i = site (p.2 • i)}
  one_mem' := by simp
  mul_mem' := by
    rintro a b ⟨av,asite⟩ ⟨bv,bsite⟩
    exact ⟨by simp [mul_smul,bv,av],fun i => by simp [mul_smul,bsite,asite]⟩
  inv_mem' := by
    rintro a ⟨h,hs⟩
    exact ⟨inv_smul_eq_iff.mpr h.symm,fun i => inv_smul_eq_iff.mpr (by simp [hs])⟩

/-- Every even permutation of the other sites has some lift fixing the
receiver. Auxiliary coordinates have no stipulated action beyond symmetry
of the supports of each incoming monomial. -/
theorem no_path (G : Type) [Group G] [MulAction G V] (hm : 65 ≤ m)
    (row : V → Finset (Finset V)) (root : V) (site : Fin m → V)
    (inj : Function.Injective site)
    (liftable : ∀ a : alternatingGroup (Fin m), ∃ g : G,
      g • root = root ∧ ∀ i, g • site i = site (a • i))
    (symm : ∀ (g : G) v, ∀ e ∈ row v, g • e ∈ row (g • v))
    (terms : ∀ v, (row v).card ≤ 64)
    (arity : ∀ v, ∀ e ∈ row v, e.card ≤ 64) (i : Fin m) :
    ¬ Relation.ReflTransGen (parent row) root (site i) := by
  intro path
  letI : IsSimpleGroup (alternatingGroup (Fin m)) :=
    alternatingGroup.isSimpleGroup (by simp; omega)
  let K := lifts G root site
  let π := (MonoidHom.snd G (alternatingGroup (Fin m))).comp K.subtype
  letI : MulAction K V := MulAction.compHom V ((MonoidHom.fst G _).comp K.subtype)
  have start : rich π root := by
    intro a
    obtain ⟨g,h⟩ := liftable a
    exact ⟨⟨(g,a),h⟩,rfl,h.1⟩
  have eqv : ∀ (k : K) v, ∀ e ∈ row v, k • e ∈ row (k • v) :=
    fun k v e he => symm k.val.1 v e he
  have last := all_depths π row eqv
    (fun v => (Nat.factorial_le (terms v)).trans_lt (large hm))
    (fun v e he => (Nat.factorial_le (arity v e he)).trans_lt (large hm)) start path
  letI : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr (by omega)
  letI : IsPretransitive (alternatingGroup (Fin m)) (Fin m) :=
    alternatingGroup.isPretransitive_of_three_le_card _ (by simp; omega)
  obtain ⟨j,ne⟩ := exists_ne i
  obtain ⟨a,ha⟩ := exists_smul_eq (alternatingGroup (Fin m)) i j
  obtain ⟨k,hk,fix⟩ := last a
  have r : k • site i = site (π k • i) := k.property.2 i
  rw [fix,hk,ha] at r
  exact ne (inj r.symm)


open Genesis.Core.Substrate

variable {n : ℕ}

/-- Repetition, ordering, signs and multiplicities can only shrink the
automorphism group relative to this support test. -/
def supports (W : OneLawHypergraph n) (v : Fin n) :=
  ((W.incoming v).map (fun e => e.factors.toFinset)).toFinset

theorem support_path (W : OneLawHypergraph n) (v : Fin n)
    (e : OneLawTerm n) (he : e ∈ W.incoming v) (i : Fin n) (hi : i ∈ e.factors) :
    parent (supports W) v i :=
  ⟨e.factors.toFinset,List.mem_toFinset.mpr (List.mem_map.mpr ⟨e,he,rfl⟩),
    List.mem_toFinset.mpr hi⟩

theorem ancestral (W : OneLawHypergraph n) (g leak τ : ℝ)
    (drive : ℕ → Fin n → ℝ) (u v : Fin n → ℝ) (t : ℕ) (r : Fin n)
    (h : ∀ j, Relation.ReflTransGen (parent (supports W)) r j → u j = v j) :
    ol1Iter g leak τ W drive u t r = ol1Iter g leak τ W drive v t r := by
  induction t generalizing r with
  | zero => exact h r .refl
  | succ t ih =>
    let a := ol1Iter g leak τ W drive u t
    let b := ol1Iter g leak τ W drive v t
    have p : ∀ e ∈ W.incoming r, e.evalProd a = e.evalProd b := by
      intro e he
      apply OneLawTerm.evalProd_congr
      intro j hj
      exact ih j (fun k path => h k (.head (support_path W r e he j hj) path))
    have s : W.signedSum a r = W.signedSum b r := by
      unfold OneLawHypergraph.signedSum
      congr 1
      exact List.map_congr_left fun e he => by rw [p e he]
    have d : W.denomSum a r = W.denomSum b r := by
      unfold OneLawHypergraph.denomSum
      congr 1
      exact List.map_congr_left fun e he => by rw [p e he]
    change ol1Step g leak τ W (drive t) a r = ol1Step g leak τ W (drive t) b r
    unfold ol1Step ol1Target
    rw [s,d]

/-- Changing any or all of the other distinguished sites leaves the
root unchanged forever. Auxiliary initial values and drive are held
fixed across the intervention. -/
theorem no_effect (G : Type) [Group G] [MulAction G (Fin n)] (hm : 65 ≤ m)
    (W : OneLawHypergraph n) (root : Fin n) (site : Fin m → Fin n)
    (inj : Function.Injective site)
    (liftable : ∀ a : alternatingGroup (Fin m), ∃ g : G,
      g • root = root ∧ ∀ i, g • site i = site (a • i))
    (symm : ∀ (g : G) v, ∀ e ∈ supports W v, g • e ∈ supports W (g • v))
    (terms : ∀ v, (W.incoming v).length ≤ 64)
    (arity : ∀ v, ∀ e ∈ W.incoming v, e.factors.length ≤ 3)
    (g leak τ : ℝ) (drive : ℕ → Fin n → ℝ) (u v : Fin n → ℝ)
    (same : ∀ j, j ∉ Set.range site → u j = v j) (t : ℕ) :
    ol1Iter g leak τ W drive u t root = ol1Iter g leak τ W drive v t root := by
  have size (x : Fin n) : (supports W x).card ≤ 64 := by
    unfold supports
    exact (List.toFinset_card_le _).trans (by rw [List.length_map]; exact terms x)
  have count (x : Fin n) (e : Finset (Fin n)) (h : e ∈ supports W x) : e.card ≤ 64 := by
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
    exact (List.toFinset_card_le _).trans ((arity x f hf).trans (by decide))
  apply ancestral
  intro j hj
  apply same
  rintro ⟨i,rfl⟩
  exact no_path G hm _ _ _ inj liftable symm size count i hj

/-- At 65 sites the incoming family of all other unary factors is
permutation equivariant, fits 64 slots, and reaches every peer. -/
def boundary (v : Fin 65) : Finset (Finset (Fin 65)) :=
  (Finset.univ.erase v).image fun i => {i}

theorem sharp (v : Fin 65) :
    (boundary v).card = 64 ∧
    (∀ e ∈ boundary v, e.card = 1) ∧
    (∀ j, j ≠ v → parent boundary v j) ∧
    (∀ (g : Equiv.Perm (Fin 65)), ∀ e ∈ boundary v, g • e ∈ boundary (g • v)) := by
  refine ⟨?_,?_,?_,?_⟩
  · unfold boundary
    rw [Finset.card_image_of_injective _ (by intro x y h; simpa using h)]
    simp
  · intro e he
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp he
    simp
  · intro j hj
    exact ⟨{j},Finset.mem_image.mpr ⟨j,by simp [hj],rfl⟩,by simp⟩
  · intro g e he
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp he
    exact Finset.mem_image.mpr ⟨g j,by simpa using hj,by simp⟩

end Genesis.SymmetryLaws
