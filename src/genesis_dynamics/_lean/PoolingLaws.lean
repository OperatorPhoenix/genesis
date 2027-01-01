import Genesis.InteractionLaws
import Genesis.Core.Substrate

-- Released under MIT + No Capture License (MITNC-1.1) as described in the file LICENSE.

/-! GENESIS. Separating the change at a shared divisive receiver from the
additional effect of evaluating monomials on the sum of two input states. -/
namespace Genesis.PoolingLaws
open Genesis.InteractionLaws
open Genesis.Core.Substrate
open Genesis.Core.Substrate
noncomputable section

private lemma theia_abs_shrinkTau_eq (tau y : ℝ) (htau : 0 ≤ tau) :
    |shrinkTau tau y| = shrinkTau tau |y| := by
  by_cases h1 : tau < y
  · have hy0 : 0 ≤ y := by linarith
    rw [abs_of_nonneg hy0]
    unfold shrinkTau
    rw [if_pos h1]
    exact abs_of_pos (by linarith)
  · by_cases h2 : y < -tau
    · have hyneg : y < 0 := by linarith
      have habs_gt : tau < -y := by linarith
      rw [abs_of_neg hyneg]
      unfold shrinkTau
      rw [if_neg h1, if_pos h2, if_pos habs_gt, abs_of_neg (by linarith)]
      ring
    · have habs_le : ¬ tau < |y| := by
        rcases le_or_gt 0 y with hy0 | hyneg
        · rw [abs_of_nonneg hy0]; exact h1
        · rw [abs_of_neg hyneg]; linarith
      have habs_nneg : ¬ |y| < -tau := by linarith [abs_nonneg y]
      unfold shrinkTau
      rw [if_neg h1, if_neg h2, if_neg habs_le, if_neg habs_nneg, abs_zero]

theorem pool_split (τ c s d t b u v : ℝ) :
    read τ c (s+t+u) (d+b+v) - read τ c s d - read τ c t b =
      (read τ c (s+t+u) (d+b+v) - read τ c (s+t) (d+b)) +
      (read τ c (s+t) (d+b) - read τ c s d - read τ c t b) := by ring

lemma same {x y τ : ℝ} (h : 0 ≤ τ) :
    shrinkTau τ x = shrinkTau τ y ↔ x=y ∨ (|x| ≤ τ ∧ |y| ≤ τ) := by
  have := h
  rw [abs_le,abs_le]
  unfold shrinkTau
  split_ifs <;> grind

/-- The signal and load increments can have either sign if the originals
overlap. Positivity is required only for the two complete denominators. -/
theorem hidden_iff {τ c s d u v : ℝ} (h : 0 ≤ τ) (p : 0 < c+d) (q : 0 < c+(d+v)) :
    read τ c (s+u) (d+v) = read τ c s d ↔
    u*(c+d) = s*v ∨ (|raw c (s+u) (d+v)| ≤ τ ∧ |raw c s d| ≤ τ) := by
  unfold Genesis.InteractionLaws.read raw
  rw [same h,div_eq_div_iff q.ne' p.ne']
  exact or_congr (by constructor <;> intro <;> linarith) Iff.rfl

/-- Two disjoint inputs contribute a unary 2/11 each. Two additional
mixed products of value one with weights +3 and -2 change S by 1 and D
by 5. Equality holds in the active branch at canonical constants. -/
theorem active_hidden :
    let f := read (1/2^20) (16/11)
    f (4/11+1) (4/11+5) = f (4/11) (4/11) ∧
    0 < f (4/11) (4/11) ∧ f (4/11) (4/11) < 2*f (2/11) (2/11) := by
  norm_num [Genesis.InteractionLaws.read,raw,shrinkTau]

theorem shunt_strict {x d b τ : ℝ} (h : 0 ≤ τ) (hd : 0 < d) (hb : 0 < b) :
    |shrinkTau τ (x/(d+b))| < |shrinkTau τ (x/d)| ↔ τ < |x/d| := by
  rw [theia_abs_shrinkTau_eq _ _ h, theia_abs_shrinkTau_eq _ _ h,shrink_strict h]
  have h0 := abs_nonneg (x/(d+b))
  constructor
  · intro k; rcases k.2 with l|l <;> linarith
  intro a
  refine ⟨?_,Or.inr a⟩
  rw [abs_div,abs_of_pos (by positivity : 0 < d+b),abs_div,abs_of_pos hd]
  exact div_lt_div_of_pos_left (abs_pos.mpr (by intro e; simp [e] at a; linarith))
    hd (by linarith)

theorem exterior_return {x w : ℝ} (hw : 0 < w) :
    |read (1/2^20) (16/11) (8*x^3) (8*|x|^3 + w^3)| <
      |read (1/2^20) (16/11) (8*x^3) (8*|x|^3)| ↔
      1/2^20 < |raw (16/11) (8*x^3) (8*|x|^3)| := by
  unfold Genesis.InteractionLaws.read raw
  rw [← add_assoc]
  exact shunt_strict (by norm_num) (by positivity) (by positivity)


variable {N : ℕ}

lemma pure {x y : Genesis.InteractionLaws.State N} (h : ∀ i, x i = 0 ∨ y i = 0) (e : OneLawTerm N)
    (ne : ∃ i, i ∈ e.factors) (u : e.evalProd x ≠ 0) :
    e.evalProd y = 0 ∧ e.evalProd (x+y) = e.evalProd x := by
  have v (i) (hi : i ∈ e.factors) : y i = 0 :=
    (h i).resolve_left (fun a => u (e.evalProd_eq_zero_of_mem x hi a))
  obtain ⟨i,hi⟩ := ne
  refine ⟨e.evalProd_eq_zero_of_mem y hi (v i hi),?_⟩
  unfold OneLawTerm.evalProd
  exact congrArg List.prod (List.map_congr_left (fun j hj => by simp [v j hj]))

theorem term_balance {x y : Genesis.InteractionLaws.State N} (h : ∀ i, x i = 0 ∨ y i = 0) (e : OneLawTerm N)
    (ne : ∃ i, i ∈ e.factors) :
    |e.evalProd (x+y)-e.evalProd x-e.evalProd y| =
    |e.evalProd (x+y)| - |e.evalProd x| - |e.evalProd y| := by
  by_cases a : e.evalProd x = 0
  · by_cases b : e.evalProd y = 0
    · simp [a,b]
    · obtain ⟨_,z⟩ := pure (x:=y) (y:=x) (fun i => (h i).symm) e ne b
      rw [add_comm] at z
      simp [z,a]
  · obtain ⟨b,z⟩ := pure h e ne a
    simp [z,b]

theorem disjoint_cone (G : OneLawHypergraph N) (x y : Genesis.InteractionLaws.State N)
    (h : ∀ i, x i = 0 ∨ y i = 0) (i : Fin N)
    (nonempty : ∀ e ∈ G.incoming i, ∃ j, j ∈ e.factors) :
    |G.signedSum (x+y) i - G.signedSum x i - G.signedSum y i| ≤
      G.denomSum (x+y) i - G.denomSum x i - G.denomSum y i := by
  unfold OneLawHypergraph.signedSum OneLawHypergraph.denomSum
  generalize G.incoming i = es at nonempty ⊢
  induction es with
  | nil => simp
  | cons e es ih =>
    have ih' := ih (fun q hq => nonempty q (List.mem_cons_of_mem _ hq))
    have p := term_balance h e (nonempty e (by simp))
    have bound : |e.sign.toReal * (e.mult:ℝ) * e.evalProd (x+y) -
          e.sign.toReal * e.mult * e.evalProd x - e.sign.toReal * e.mult * e.evalProd y| ≤
        e.mult * |e.evalProd (x+y)| - e.mult * |e.evalProd x| - e.mult * |e.evalProd y| := by
      rw [← mul_sub,← mul_sub,abs_mul,abs_mul,p,← mul_sub,← mul_sub,mul_assoc]
      have z := (abs_nonneg _).trans_eq p
      rw [abs_of_nonneg (by positivity : 0 ≤ (e.mult:ℝ))]
      exact mul_le_of_le_one_left (mul_nonneg (by positivity) z) e.sign.abs_toReal_le_one
    simp only [List.map_cons,List.sum_cons]
    rw [add_sub_add_comm,add_sub_add_comm,add_sub_add_comm,add_sub_add_comm]
    exact (abs_add_le _ _).trans (add_le_add bound ih')

end
end Genesis.PoolingLaws
