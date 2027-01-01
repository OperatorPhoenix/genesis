import Genesis.CurrentLaws

-- Released under MIT + No Capture License (MITNC-1.1) as described in the file LICENSE.

/-! Differentiated conservation in a neighborhood of a fixed state.
Use actual successive Fréchet derivatives. A comparison only on the
encoded wave surface does not imply the neighborhood identity. -/
noncomputable section
namespace Genesis.ReciprocalLaws
open Filter Topology

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

omit [NormedSpace ℝ X] in
theorem basin (F : X → X) (I : X → ℝ) (x : X)
    (h : ContinuousAt I 0) (ht : Tendsto (fun n : ℕ => F^[n] x) atTop (𝓝 0))
    (keep : ∀ n : ℕ, I (F (F^[n] x)) = I (F^[n] x)) : I x = I 0 := by
  have a (n : ℕ) : I (F^[n] x) = I x := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',keep,ih]
  have e := h.tendsto.comp ht
  simp only [Function.comp_def,a] at e
  exact tendsto_nhds_unique tendsto_const_nhds e

structure Jet (X Y : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] where
  f : X → Y
  d : X → X →L[ℝ] Y
  h : X → X →L[ℝ] X →L[ℝ] Y
  t : X →L[ℝ] X →L[ℝ] X →L[ℝ] Y
  first : ∀ᶠ x in 𝓝 0, HasFDerivAt f (d x) x
  second : ∀ᶠ x in 𝓝 0, HasFDerivAt d (h x) x
  third : HasFDerivAt h t 0

variable (F : Jet X X) (I : Jet X ℝ)
    (fixed : F.f 0 = 0) (law : I.f =ᶠ[𝓝 0] I.f ∘ F.f)

include fixed law

theorem first (w : X) :
    ∀ᶠ x in 𝓝 0, I.d x w = I.d (F.f x) (F.d x w) := by
  have t := F.first.self_of_nhds.continuousAt.tendsto
  rw [fixed] at t
  filter_upwards [I.first,F.first,t.eventually I.first,eventually_eventually_nhds.mpr law]
    with x i f k eq
  have same := i.unique (((k.comp x f).congr_of_eventuallyEq eq))
  exact DFunLike.congr_fun same w

theorem second (w v : X) :
    ∀ᶠ x in 𝓝 0, I.h x v w = I.h (F.f x) (F.d x v) (F.d x w) +
      I.d (F.f x) (F.h x v w) := by
  have t := F.first.self_of_nhds.continuousAt.tendsto
  rw [fixed] at t
  filter_upwards [I.second,F.first,F.second,t.eventually I.second,
    eventually_eventually_nhds.mpr (first F I fixed law w)] with x i f g k eq
  have c := hasFDerivAt_const (𝕜 := ℝ) w x
  have lhs := i.clm_apply c
  have rhs := (k.comp x f).clm_apply (g.clm_apply c)
  have u := lhs.unique (rhs.congr_of_eventuallyEq eq)
  simpa [Function.comp_def,add_comm] using DFunLike.congr_fun u v

theorem third (w v b : X) :
    I.t b v w = I.t (F.d 0 b) (F.d 0 v) (F.d 0 w) +
      I.h 0 (F.h 0 b v) (F.d 0 w) + I.h 0 (F.d 0 v) (F.h 0 b w) +
      I.h 0 (F.d 0 b) (F.h 0 v w) + I.d 0 (F.t b v w) := by
  have f := F.first.self_of_nhds
  have g := F.second.self_of_nhds
  have it : HasFDerivAt I.h I.t (F.f 0) := by rw [fixed]; exact I.third
  have ih := I.second.self_of_nhds
  have ih' : HasFDerivAt I.d (I.h 0) (F.f 0) := by rw [fixed]; exact ih
  have c := hasFDerivAt_const (𝕜 := ℝ) w (0:X)
  have a := hasFDerivAt_const (𝕜 := ℝ) v (0:X)
  have lhs := (I.third.clm_apply a).clm_apply c
  have rhs := (((it.comp 0 f).clm_apply (g.clm_apply a)).clm_apply (g.clm_apply c)).add
    ((ih'.comp 0 f).clm_apply ((F.third.clm_apply a).clm_apply c))
  have u := lhs.unique (rhs.congr_of_eventuallyEq (second F I fixed law w v))
  have e := DFunLike.congr_fun u b
  simp [fixed] at e
  linarith only [e]


theorem gradient (onto : ∀ y, ∃ x, F.d 0 x - x = y) : I.d 0 = 0 := by
  ext y
  obtain ⟨x,rfl⟩ := onto y
  have e := (first F I fixed law x).self_of_nhds
  rw [fixed] at e
  rw [map_sub,← e,sub_self]
  rfl

theorem decaying_hessian (hz : I.d 0 = 0) (x y : X)
    (hx : Tendsto (fun n : ℕ => (F.d 0)^[n] x) atTop (𝓝 0))
    (hy : Tendsto (fun n : ℕ => (F.d 0)^[n] y) atTop (𝓝 0)) :
    I.h 0 x y = 0 := by
  have t := ((show Continuous (fun p : X × X => I.h 0 p.1 p.2) by fun_prop).tendsto (0,0)).comp (hx.prodMk_nhds hy)
  have e (n : ℕ) : I.h 0 ((F.d 0)^[n] x) ((F.d 0)^[n] y) = I.h 0 x y := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have q := (second F I fixed law ((F.d 0)^[n] y) ((F.d 0)^[n] x)).self_of_nhds
      rw [fixed,hz,zero_apply,add_zero] at q
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',← q,ih]
  simp only [Function.comp_def,e,map_zero] at t
  exact tendsto_nhds_unique tendsto_const_nhds t

/-- The two potentially confounding terms vanish separately. The pure
wave Hessian of the update may be any vector in the stable subspace.
There is no bound or zero assumption on the cubic feedback. -/
theorem mixed (onto : ∀ y, ∃ x, F.d 0 x - x = y)
    (w b : X)
    (hb : Tendsto (fun n : ℕ => (F.d 0)^[n] (F.d 0 b)) atTop (𝓝 0))
    (hk : Tendsto (fun n : ℕ => (F.d 0)^[n] (F.h 0 w w)) atTop (𝓝 0)) :
    I.t b w w = I.t (F.d 0 b) (F.d 0 w) (F.d 0 w) +
      I.h 0 (F.h 0 b w) (F.d 0 w) + I.h 0 (F.d 0 w) (F.h 0 b w) := by
  have z := gradient F I fixed law onto
  rw [third F I fixed law w w b,decaying_hessian F I fixed law z _ _ hb hk,
    z,zero_apply,add_zero,add_zero]

omit fixed law
open Genesis.CarryLaws Genesis.CurrentLaws

theorem onto_of_fixed [FiniteDimensional ℝ X] (J : X →ₗ[ℝ] X)
    (h : ∀ x, J x = x → x = 0) : ∀ y, ∃ x, J x - x = y := by
  change Function.Surjective (⇑(J - (LinearMap.id : X →ₗ[ℝ] X)))
  apply LinearMap.injective_iff_surjective.mp
  exact (injective_iff_map_eq_zero _).mpr fun x hx => h x (sub_eq_zero.mp hx)

theorem walk_onto {ι : Type} [Fintype ι] (s : Equiv.Perm ι) :
    ∀ y, ∃ x, walk s x - x = y := by
  let J : Wave ι →ₗ[ℝ] Wave ι :=
    { toFun := walk s
      map_add' := by intros; ext i <;> simp [walk,transport,xout,yout] <;> ring
      map_smul' := by intros; ext i <;> simp [walk,transport,xout,yout] <;> ring }
  apply onto_of_fixed J
  intro z hz
  change walk s z = z at hz
  have f (i) := congrFun (congrArg Prod.fst hz) i
  have g (i) := congrFun (congrArg Prod.snd hz) i
  have ht : time s z = 0 := by
    ext i <;> have a := f (s i) <;> have b := g (s i) <;>
      have c := f (s.symm i) <;> have d := g (s.symm i) <;>
      have e := f i <;> have m := g i <;>
      simp [time,grad,walk,transport,xout,yout] at a b c d e m ⊢ <;>
      linarith only [a,b,c,d,e,m]
  have h := split_energy s z
  have hn : 0 ≤ energy (grad s z) := by unfold energy; positivity
  have he : E s z = 0 := by simp [E,ht,energy]
  have hi (i : ι) : z.1 i ^ 2 + z.2 i ^ 2 ≤ energy z :=
    Finset.single_le_sum (f := fun j => z.1 j ^ 2 + z.2 j ^ 2)
      (fun j _ => by positivity) (Finset.mem_univ i)
  ext i <;> simp <;> nlinarith [hi i,sq_nonneg (z.1 i),sq_nonneg (z.2 i)]

end Genesis.ReciprocalLaws
