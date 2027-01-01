import Genesis.CurrentLaws

-- Released under MIT + No Capture License (MITNC-1.1) as described in the file LICENSE.

/-! Passive scattering tests. The spectator hypothesis is on a family of
preparations with the very same local response. -/
noncomputable section
namespace Genesis.PassiveLaws
open Genesis.CarryLaws Genesis.CurrentLaws

theorem free {ι : Type} [Fintype ι] (s : Equiv.Perm ι) (z : Wave ι) :
    E s z = 41/50 * energy z - 9/50 * ∑ i,
      (z.1 i*z.1 (s (s i)) + z.2 i*z.2 (s (s i))) := by
  let f := fun i => z.1 i^2+z.2 i^2
  let g := fun i => z.1 i*z.1 (s (s i)) + z.2 i*z.2 (s (s i))
  have e (i : ι) : (grad s z).1 i^2+(grad s z).2 i^2 =
      9/100 * f (s i) + 9/100 * f (s.symm i) - 9/50 * g (s.symm i) := by
    simp [grad,f,g]; ring
  rw [split_energy]
  unfold energy
  simp only [e,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum]
  rw [Equiv.sum_comp s f,Equiv.sum_comp s.symm f,Equiv.sum_comp s.symm g]
  simp only [f,g,Finset.sum_add_distrib]
  ring

theorem point (x y u v r : ℝ) (small : x^2+y^2 < (9*r/82)^2)
    (test : ∀ a b : ℝ, a^2+b^2 < r^2 →
      41/50*(u^2+v^2-(x^2+y^2))-9/50*((u-x)*a+(v-y)*b) ≤ 0) :
    u=x ∧ v=y := by
  have h := test (82/9*x) (82/9*y) (by linarith only [small])
  constructor <;> nlinarith [sq_nonneg (u-x),sq_nonneg (v-y)]

variable {X : Type} [AddCommGroup X] [Module ℝ X]
abbrev Form (X : Type) [AddCommGroup X] [Module ℝ X] := X →ₗ[ℝ] X →ₗ[ℝ] ℝ

theorem block {W : Type} (B : Form X) (sym : ∀ x y, B x y = B y x)
    (pos : ∀ x, x ≠ 0 → 0 < B x x) (cross : W → X → ℝ)
    (allowed : Set W) (R : Set X) (x d : X) (hd : d ∈ R)
    (hit : ∃ w ∈ allowed, ∀ z ∈ R, cross w z = 2 * B x z)
    (test : ∀ w ∈ allowed, B (x+d) (x+d)-B x x-cross w d ≤ 0) : d=0 := by
  obtain ⟨w,a,h⟩ := hit
  have e := test w a
  simp only [map_add,LinearMap.add_apply,sym d x,h d hd] at e
  by_contra n
  linarith [pos d n]

theorem invariant_range (H K : X →ₗ[ℝ] X) (R : Submodule ℝ X) [FiniteDimensional ℝ R]
    (i : Function.Injective H) (c : ∀ x, K (H x)=H (K x))
    (s : ∀ x, K (K x)=H (H x - (16/25 : ℝ) • x))
    (e : ∀ x ∈ R, ∃ y ∈ R, K x=H y) : R.map H = R := by
  apply Eq.symm
  apply Submodule.eq_of_le_of_finrank_le _ (Submodule.finrank_map_le H R)
  intro x hx
  obtain ⟨y,hy,a⟩ := e x hx
  obtain ⟨z,hz,b⟩ := e y hy
  have eq := s x
  rw [a,c,b] at eq
  have l := i eq
  refine ⟨(25/16 : ℝ) • (x-z),R.smul_mem _ (R.sub_mem hx hz),?_⟩
  rw [map_smul,map_sub,l]
  module

theorem annihilate (B : Form X) (sym : ∀ x y, B x y=B y x) (D : X →ₗ[ℝ] X)
    (passive : ∀ z, B (z+D z) (z+D z) ≤ B z z)
    (x y : X) (k : D x=0) : B (D y) x=0 := by
  let t := 1 + |B (D y) (D y) + 2*B (D y) y|
  by_contra hn
  have e := passive (y+(t/(2*B (D y) x)) • x)
  rw [map_add D,map_smul D,k,smul_zero,add_zero] at e
  have w := div_mul_cancel₀ t (mul_ne_zero (by norm_num) hn : 2*B (D y) x ≠ 0)
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
    smul_eq_mul,sym y (D y),sym x (D y)] at e
  have f : -(B (D y) (D y)+2*B (D y) y)<t := by
    unfold t
    linarith [neg_le_abs (B (D y) (D y)+2*B (D y) y)]
  linarith only [e,w,f]

theorem compare (B : Form X) (H K D : X →ₗ[ℝ] X)
    [FiniteDimensional ℝ (LinearMap.range D)]
    (nondeg : Function.Injective B)
    (pos : ∀ x, x ≠ 0 → 0 < B (H x) x)
    (a : ∀ v ∈ LinearMap.range D, ∀ x, D x=0 → B (H v) x=0)
    (b : ∀ v ∈ LinearMap.range D, ∀ x, D x=0 → B (K v) x=0)
    (u : X) (hu : u ∈ LinearMap.range D) : ∃ y ∈ LinearMap.range D, K u=H y := by
  let R := LinearMap.range D
  let L : R →ₗ[ℝ] R := D.rangeRestrict.comp R.subtype
  have il : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    intro x h
    have e : D x=0 := congrArg Subtype.val h
    apply Subtype.ext
    change (x : X)=0
    by_contra n
    exact (pos _ n).ne' (a x x.property x e)
  let G : R →ₗ[ℝ] R →ₗ[ℝ] ℝ :=
    { toFun := fun v => (B (H v)).comp R.subtype
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }
  have ig : Function.Injective G := by
    apply (injective_iff_map_eq_zero G).mpr
    intro x h
    apply Subtype.ext
    change (x : X)=0
    by_contra n
    exact (pos _ n).ne' (DFunLike.congr_fun h x)
  have sg : Function.Surjective G :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq (K := ℝ) (V := R)).symm).mp ig
  obtain ⟨v,hv⟩ := sg ((B (K u)).comp R.subtype)
  refine ⟨v,v.property,nondeg ?_⟩
  ext x
  obtain ⟨w,hw⟩ := LinearMap.injective_iff_surjective.mp il (D.rangeRestrict x)
  have dx : D (x-w)=0 := by rw [map_sub]; exact sub_eq_zero.mpr (congrArg Subtype.val hw.symm)
  have p := a v v.property _ dx
  have q := b u hu _ dx
  rw [map_sub] at p q
  have t : B (H v) w=B (K u) w := DFunLike.congr_fun hv w
  linarith

def channel (B : Form X) (H K : X →ₗ[ℝ] X) (c s : ℝ) : Form X :=
  c • (B.comp H) + s • (B.comp K)

theorem finite_rank (B : Form X) (H K D : X →ₗ[ℝ] X) (c : ℝ) (hc : 0 < c)
    [FiniteDimensional ℝ (LinearMap.range D)]
    (nondeg : Function.Injective B)
    (pos : ∀ x, x ≠ 0 → 0 < B (H x) x)
    (comm : ∀ x, K (H x)=H (K x))
    (sq : ∀ x, K (K x)=H (H x - (16/25 : ℝ) • x))
    (sym : ∀ s ∈ ({-1,1} : Set ℝ), ∀ x y, channel B H K c s x y = channel B H K c s y x)
    (passive : ∀ s ∈ ({-1,1} : Set ℝ), ∀ z,
      channel B H K c s (z+D z) (z+D z) ≤ channel B H K c s z z) :
    (LinearMap.range D).map H = LinearMap.range D := by
  have h (v : X) (hv : v ∈ LinearMap.range D) (x : X) (hx : D x=0) :
      B (H v) x=0 ∧ B (K v) x=0 := by
    obtain ⟨y,rfl⟩ := hv
    have p := annihilate _ (sym 1 (by simp)) D (passive 1 (by simp)) x y hx
    have q := annihilate _ (sym (-1) (by simp)) D (passive (-1) (by simp)) x y hx
    simp [channel] at p q
    exact ⟨(mul_eq_zero.mp (show c * B (H (D y)) x=0 by linarith)).resolve_left hc.ne',
      by linarith⟩
  have i : Function.Injective H := by
    apply (injective_iff_map_eq_zero H).mpr
    intro x hx
    by_contra n
    have p := pos x n
    simp [hx] at p
  exact invariant_range H K _ i comm sq
    (compare B H K D nondeg pos (fun v hv x hx => (h v hv x hx).1)
      (fun v hv x hx => (h v hv x hx).2))

/-- Compact signals can have an arbitrary number of components.
Only a finite-dimensional invariant subspace would need a uniform cutoff. -/
theorem compact (H D : X →ₗ[ℝ] X) [FiniteDimensional ℝ (LinearMap.range D)]
    (inv : (LinearMap.range D).map H = LinearMap.range D)
    {ι : Type} (read : ℤ → ι → X →ₗ[ℝ] ℝ)
    (separate : ∀ x, (∀ j i, read j i x=0) → x=0)
    (bounded : ∀ x, ∃ n : ℕ, ∀ j : ℤ, (n : ℤ) < j → ∀ i, read j i x=0)
    (row : ∀ x j i, read (j+2) i (H x) =
      41/50*read (j+2) i x - 9/100*(read j i x+read (j+4) i x)) : D=0 := by
  let R := LinearMap.range D
  let b := Module.finBasis ℝ R
  choose n hn using fun k => bounded (b k)
  let N := ∑ k, n k
  have tail (x : R) (j : ℤ) (hj : (N : ℤ) < j) (i : ι) : read j i x = 0 := by
    have s := congrArg (fun u : R => read j i u) (b.sum_repr x)
    change (read j i).comp R.subtype (∑ k, b.repr x k • b k) = read j i x at s
    rw [← s,map_sum]
    apply Finset.sum_eq_zero
    intro k hk
    have le : n k ≤ N := Finset.single_le_sum (f := n) (fun _ _ => Nat.zero_le _) hk
    rw [map_smul,LinearMap.comp_apply]
    change _ • read j i (b k)=0
    rw [hn k j (by omega) i,smul_zero]
  let support : Set ℤ := {j | ∃ (x : R) (i : ι), read j i x ≠ 0}
  have bound : BddAbove support := by
    refine ⟨N,?_⟩
    rintro j ⟨x,i,h⟩
    exact le_of_not_gt fun m => h (tail x j m i)
  have none (j : ℤ) (hj : sSup support < j) (x : R) (i : ι) : read j i x=0 := by
    by_contra h
    exact hj.not_ge (le_csSup bound (show j ∈ support from ⟨x,i,h⟩))
  ext1 z
  apply separate (D z)
  intro j i
  by_contra h
  have a : support.Nonempty := ⟨j,D.rangeRestrict z,i,h⟩
  obtain ⟨x,k,p⟩ := Int.csSup_mem a bound
  have hx : H x ∈ R := by
    change H x ∈ LinearMap.range D
    rw [← inv]
    exact ⟨x,x.property,rfl⟩
  let y : R := ⟨H x,hx⟩
  have q := row x (sSup support) k
  have u : read (sSup support+2) k (H x)=0 := none _ (by omega) y k
  rw [u,none (sSup support+2) (by omega) x k,none (sSup support+4) (by omega) x k] at q
  exact p (by linarith)

end Genesis.PassiveLaws
