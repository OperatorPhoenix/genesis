import Mathlib

-- Released under MIT + No Capture License (MITNC-1.1) as described in the file LICENSE.

/-! Finite observations of one wing of an orthogonal evolution.
The hypotheses separate eventual escape from persistence beyond a cut.
The locality calculation only uses the indicated admissible samples. -/
noncomputable section
namespace Genesis.WingLaws

theorem detect {E F : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [AddCommGroup F] [Module ℝ F] (A : ℕ → E →ₗ[ℝ] F)
    (persists : ∀ x n m, n ≤ m → A n x ≠ 0 → A m x ≠ 0)
    (escapes : ∀ x, x ≠ 0 → ∃ n, A n x ≠ 0) :
    ∃ n, ∀ m ≥ n, Function.Injective (A m) := by
  let f : ℕ →o (Submodule ℝ E)ᵒᵈ :=
    ⟨fun n => OrderDual.toDual (LinearMap.ker (A n)), by
      intro n m h x hx
      exact LinearMap.mem_ker.mpr (by
        by_contra a
        exact persists x n m h a (LinearMap.mem_ker.mp hx))⟩
  obtain ⟨n,hn⟩ := IsArtinian.monotone_stabilizes f
  refine ⟨n, fun m hm => LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr ?_)⟩
  intro x hx
  change x = 0
  by_contra h
  obtain ⟨t,ht⟩ := escapes x h
  have e : LinearMap.ker (A m) = LinearMap.ker (A (max t m)) :=
    congrArg OrderDual.ofDual ((hn m hm).symm.trans (hn _ (hm.trans (le_max_right t m))))
  rw [e] at hx
  exact persists x t _ (le_max_left t m) ht (LinearMap.mem_ker.mp hx)

open Matrix in
theorem reverse {m n : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (h : Function.Injective A.mulVec) : Function.Surjective A.transpose.mulVec := by
  have i : Function.Injective (Aᵀ * A).mulVecLin := by
    rw [← LinearMap.ker_eq_bot, ker_mulVecLin_transpose_mul_self, LinearMap.ker_eq_bot]
    exact h
  intro x
  obtain ⟨z,hz⟩ := (LinearMap.injective_iff_surjective.mp i) x
  refine ⟨A.mulVec z, ?_⟩
  rw [Matrix.mulVec_mulVec]
  exact hz

variable {E W : Type} [AddCommGroup E] [AddCommGroup W]

def mixed (f : E → ℝ) (x u v : E) := f (x+u+v)-f (x+u)-f (x+v)+f x

theorem transfer (f g : E → ℝ) (P : E →+ W) (x u v l r : E)
    (hl : P l = P u) (hr : P r = P v)
    (locality : ∀ a ∈ ({x,x+u,x+v,x+u+v} : Set E),
      ∀ b ∈ ({x,x+l,x+r,x+l+r} : Set E), P a=P b → f a=f b)
    (law : ∀ b ∈ ({x,x+l,x+r,x+l+r} : Set E), f b=g b)
    (disjoint : mixed g x l r=0) :
    mixed f x u v=0 := by
  have a : f (x+u)=g (x+l) := (locality _ (by simp) _ (by simp) (by simp [hl])).trans (law _ (by simp))
  have b : f (x+v)=g (x+r) := (locality _ (by simp) _ (by simp) (by simp [hr])).trans (law _ (by simp))
  have d : f (x+u+v)=g (x+l+r) :=
    (locality _ (by simp) _ (by simp) (by simp [hl,hr])).trans (law _ (by simp))
  unfold mixed
  rw [a,b,d,law x (by simp)]
  exact disjoint

theorem separate {ι : Type} [Fintype ι] (f : ι → E → ℝ) (x l r : E)
    (h : ∀ i, (f i (x+l+r)=f i (x+l) ∧ f i (x+r)=f i x) ∨
      (f i (x+l+r)=f i (x+r) ∧ f i (x+l)=f i x)) :
    mixed (fun y => ∑ i, f i y) x l r=0 := by
  unfold mixed
  rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro i _
  rcases h i with h|h <;> linarith [h.1,h.2]

theorem third (f : E → ℝ) (x u v e : E)
    (h : mixed (fun a => f (a+e)-f a) x u v=0) :
    mixed f (x+e) u v=mixed f x u v := by
  unfold mixed at *
  simp only [add_left_comm,add_comm] at *
  linarith

theorem radial (f : ℝ → ℝ) (p : ∀ x, 0 ≤ x → 0 ≤ f x)
    (a : ∀ x y, 0 ≤ x → 0 ≤ y → f (x+y)=f x+f y)
    (x : ℝ) (hx : 0 ≤ x) : f x=x*f 1 := by
  have m (u v : ℝ) (hu : 0 ≤ u) (h : u ≤ v) : f u ≤ f v := by
    have k := a u (v-u) hu (sub_nonneg.mpr h)
    rw [add_sub_cancel] at k
    linarith [p _ (sub_nonneg.mpr h)]
  have mul (n : ℕ) (y : ℝ) (hy : 0 ≤ y) : f (n*y)=n*f y := by
    induction n with
    | zero => simp; linarith [show f 0=f 0+f 0 by simpa using a 0 0 le_rfl le_rfl]
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul,a _ _ (by positivity) hy,ih,add_mul,one_mul]
  have h₁ := p 1 (by norm_num)
  by_contra ne
  have pos := abs_pos.mpr (sub_ne_zero.mpr ne)
  obtain ⟨n,hn⟩ := exists_nat_gt (f 1 / |f x-x*f 1|)
  rw [div_lt_iff₀ pos] at hn
  let k := ⌊(n:ℝ)*x⌋₊
  have lo : (k:ℝ) ≤ n*x := Nat.floor_le (by positivity)
  have hi : (n:ℝ)*x < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have l := m (k*1) (n*x) (by positivity) (by simpa using lo)
  have r := m (n*x) (((k+1:ℕ):ℝ)*1) (by positivity) (by simpa using hi.le)
  rw [mul _ _ zero_le_one,mul _ _ hx] at l
  rw [mul _ _ hx,mul _ _ zero_le_one,Nat.cast_succ] at r
  rcases le_total 0 (f x-x*f 1) with b|b
  · rw [abs_of_nonneg b] at hn
    nlinarith [mul_le_mul_of_nonneg_right lo h₁]
  · rw [abs_of_nonpos b] at hn
    nlinarith [mul_le_mul_of_nonneg_right hi.le h₁]

theorem additive (f : E → ℝ) (u v w : E)
    (h : mixed f u v w=mixed f 0 v w) :
    mixed f 0 (u+v) w=mixed f 0 u w+mixed f 0 v w := by
  simp only [mixed,zero_add] at *
  linarith

theorem even_part (q : ℝ) (l : ℝ)
    (p : ∀ n : ℕ, 0 ≤ q + n*l ∧ 0 ≤ q - n*l) : l=0 := by
  by_contra h
  obtain ⟨n,hn⟩ := exists_nat_gt (q / |l|)
  rw [div_lt_iff₀ (abs_pos.mpr h)] at hn
  rcases le_total 0 l with b|b
  · rw [abs_of_nonneg b] at hn
    linarith [(p n).2]
  · rw [abs_of_nonpos b] at hn
    linarith [(p n).1]

omit [AddCommGroup E] in
theorem turn (Q : E → ℝ) (x y : E) (c l : ℝ)
    (plus : Q x=Q y+c+l) (minus : Q x=Q y+c-l)
    (zero_probe : ∃ z, Q z=Q z+c) : Q x=Q y := by
  obtain ⟨z,h⟩ := zero_probe
  linarith

theorem circular (Q : ℝ × ℝ → ℝ) (f : ℝ → ℝ)
    (form : ∀ x y : ℝ, Q (x,y)=f (x^2+y^2))
    (pos : ∀ z, 0 ≤ Q z)
    (para : ∀ x y : ℝ, Q (x,y)+Q (x,-y)=2*Q (x,0)+2*Q (0,y))
    (x y : ℝ) : Q (x,y)=(x^2+y^2)*Q (1,0) := by
  simp [form] at para ⊢
  refine radial f ?_ ?_ _ (by positivity)
  · intro u hu
    simpa [form,Real.sq_sqrt hu] using pos (Real.sqrt u,0)
  · intro u v hu hv
    have k := para (Real.sqrt u) (Real.sqrt v)
    rw [Real.sq_sqrt hu,Real.sq_sqrt hv] at k
    linarith

end Genesis.WingLaws
