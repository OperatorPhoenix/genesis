import Genesis.SquareLaws

-- Released under MIT + No Capture License (MITNC-1.1) as described in the file LICENSE.

/-! GENESIS. Receiver separation, finite load response and one-step polarization.
All claims are about deterministic readout. No mechanics of force is assumed. -/
namespace Genesis.InteractionLaws
open Genesis.Core.Substrate
noncomputable section
variable {N : ℕ}

abbrev State (N : ℕ) := Fin N → ℝ

/-- No newly completed product. Under disjoint support this excludes exactly
the nonzero products drawing factors from both states. -/
def NoMix (G : OneLawHypergraph N) (x y : State N) :=
  ∀ i, ∀ e ∈ G.incoming i, e.evalProd (x+y) = e.evalProd x + e.evalProd y

def Dark (G : OneLawHypergraph N) (x : State N) (i : Fin N) :=
  ∀ e ∈ G.incoming i, e.evalProd x = 0

def Separate (G : OneLawHypergraph N) (x y : State N) :=
  NoMix G x y ∧ ∀ i, Dark G x i ∨ Dark G y i

/-- A check on occupied factors alone. A nonempty term can touch only
one source, or it must be blocked by a silent factor on both sides. -/
theorem noMix_of_factors (G : OneLawHypergraph N) (x y : State N)
    (h : ∀ i, ∀ e ∈ G.incoming i,
      (∃ j ∈ e.factors, x j = 0 ∧ y j = 0) ∨
      ((∃ j, j ∈ e.factors) ∧ ((∀ j ∈ e.factors, x j = 0) ∨
                                 (∀ j ∈ e.factors, y j = 0)))) : NoMix G x y := by
  intro i e he
  rcases h i e he with ⟨j,hj,hx,hy⟩ | ⟨⟨j,hj⟩,hx|hy⟩
  · rw [e.evalProd_eq_zero_of_mem (z:=x) hj hx,e.evalProd_eq_zero_of_mem (z:=y) hj hy,
      e.evalProd_eq_zero_of_mem (z:=x+y) hj (by simp [hx,hy]), zero_add]
  · rw [e.evalProd_eq_zero_of_mem (z:=x) hj (hx j hj),zero_add]
    unfold OneLawTerm.evalProd
    exact congrArg List.prod (List.map_congr_left (fun j h => by simp [hx j h]))
  · rw [e.evalProd_eq_zero_of_mem (z:=y) hj (hy j hj),add_zero]
    unfold OneLawTerm.evalProd
    exact congrArg List.prod (List.map_congr_left (fun j h => by simp [hy j h]))

theorem owner_step (G : OneLawHypergraph N) (g l τ : ℝ) (hτ : 0 ≤ τ)
    (x y : State N) (mix : NoMix G x y) (i : Fin N) (d : Dark G y i) :
    ol1Step g l τ G 0 (x+y) i = ol1Step g l τ G 0 x i + ol1Step g l τ G 0 y i := by
  have h : ∀ e ∈ G.incoming i, e.evalProd (x+y) = e.evalProd x := by
    intro e he
    rw [mix i e he,d e he,add_zero]
  have hs : G.signedSum (x+y) i = G.signedSum x i := by
    unfold OneLawHypergraph.signedSum
    congr 1
    apply List.map_congr_left
    intro e he
    rw [h e he]
  have hd : G.denomSum (x+y) i = G.denomSum x i := by
    unfold OneLawHypergraph.denomSum
    congr 1
    apply List.map_congr_left
    intro e he
    rw [h e he]
  have hz : G.signedSum y i = 0 := by
    unfold OneLawHypergraph.signedSum
    apply List.sum_eq_zero
    intro v hv
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hv
    simp [d e he]
  simp [ol1Step,ol1Target,hs,hd,hz,shrinkTau_zero hτ]

theorem separated_histories (G : OneLawHypergraph N) (g l τ : ℝ) (hτ : 0 ≤ τ)
    (x y : State N) (T : ℕ)
    (h : ∀ t < T, Separate G (ol1Iter g l τ G 0 x t) (ol1Iter g l τ G 0 y t)) :
    ol1Iter g l τ G 0 (x+y) T = ol1Iter g l τ G 0 x T + ol1Iter g l τ G 0 y T := by
  induction T with
  | zero => rfl
  | succ T ih =>
    obtain ⟨mix,own⟩ := h T (by omega)
    simp only [ol1Iter,ih (fun t ht => h t (by omega)),Pi.zero_apply]
    funext i
    rw [Pi.add_apply]
    rcases own i with d|d
    · rw [add_comm, add_comm (ol1Step _ _ _ _ _ _ i)]
      apply owner_step _ _ _ _ hτ _ _ _ i d
      intro j e he
      rw [add_comm, mix j e he,add_comm]
    · exact owner_step _ _ _ _ hτ _ _ mix i d

/-- Different occupied sites can still feed a mixed quadratic. -/
theorem disjoint_mixed :
    (∀ i : Fin 2, (![1,0] : State 2) i = 0 ∨ (![0,1] : State 2) i = 0) ∧
    ∃ f : State 2 → ℝ, f ![1,0] = 0 ∧ f ![0,1] = 0 ∧
      f ((![1,0] : State 2) + ![0,1]) = 1 := by
  constructor
  · intro i
    fin_cases i <;> simp
  · exact ⟨fun z => z 0 * z 1,by norm_num⟩

def raw (c s d : ℝ) := s/(c+d)
def read (τ c s d : ℝ) := shrinkTau τ (raw c s d)

theorem positive_residual {a b c : ℝ} (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    raw c (a+b) (a+b)-raw c a a-raw c b b =
      -a*b*(2*c+a+b)/((c+(a+b))*(c+a)*(c+b)) ∧
    raw c (a+b) (a+b) < raw c a a + raw c b b := by
  have e : raw c (a+b) (a+b)-raw c a a-raw c b b =
      -a*b*(2*c+a+b)/((c+(a+b))*(c+a)*(c+b)) := by
    unfold raw
    field_simp
    ring
  refine ⟨e,?_⟩
  have neg : -a*b*(2*c+a+b)/((c+(a+b))*(c+a)*(c+b)) < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (by linarith) hb) (by positivity)) (by positivity)
  linarith

theorem signed_residual {s t d b c : ℝ} (hd : 0≤d) (hb : 0≤b) (hc : 0<c) :
    raw c (s+t) (d+b)-raw c s d-raw c t b =
      -(b*s/(c+d)+d*t/(c+b))/(c+(d+b)) := by
  unfold raw
  field_simp
  ring

theorem increment {s t d b c : ℝ} (hd : 0≤d) (hb : 0≤b) (hc : 0<c) :
    raw c (s+t) (d+b)-raw c s d = (t*(c+d)-b*s)/((c+(d+b))*(c+d)) := by
  unfold raw
  field_simp
  ring

theorem shrink_strict {x y τ : ℝ} (hτ : 0 ≤ τ) :
    shrinkTau τ x < shrinkTau τ y ↔ x < y ∧ (x < -τ ∨ τ < y) := by
  unfold shrinkTau
  have := hτ
  split_ifs <;> grind

theorem increasing {s t d b c τ : ℝ} (hd : 0≤d) (hb : 0≤b) (hc : 0<c) (hτ : 0≤τ) :
    read τ c s d < read τ c (s+t) (d+b) ↔
    b*s < t*(c+d) ∧ (raw c s d < -τ ∨ τ < raw c (s+t) (d+b)) := by
  unfold read
  rw [shrink_strict hτ, ← sub_pos, increment hd hb hc,
    div_pos_iff_of_pos_right (by positivity),sub_pos]

def loss (τ x : ℝ) := max (-τ) (min τ x)
theorem soft_split {τ : ℝ} (hτ : 0≤τ) (x : ℝ) :
    shrinkTau τ x = x - loss τ x := by
  unfold shrinkTau loss
  simp only [max_def,min_def]
  split_ifs <;> linarith

theorem soft_residual {s t d b c τ : ℝ} (hd : 0≤d) (hb : 0≤b) (hc : 0<c) (hτ : 0≤τ) :
    read τ c (s+t) (d+b)-read τ c s d-read τ c t b =
      -(b*s/(c+d)+d*t/(c+b))/(c+(d+b)) +
      loss τ (raw c s d) + loss τ (raw c t b) - loss τ (raw c (s+t) (d+b)) := by
  unfold read
  rw [← signed_residual hd hb hc]
  simp only [soft_split hτ]
  ring

theorem threshold_reversal :
    read (1/2) 3 2 2 = 0 ∧ read (1/2) 3 (2+2) (2+2) = 1/14 := by
  norm_num [read,raw,shrinkTau]

/-! ## Symmetric two-channel dimer stencil -/
abbrev Cell := ℝ × ℝ
def port (x : ℝ) (p q : Cell) : ℝ :=
  read (1/2^20) (16/11)
    (8*x + x^2*(3*p.1+p.2+3*q.1+q.2))
    (8*|x| + x^2*(3*|p.1|+|p.2|+3*|q.1|+|q.2|))

def localContact (p z q : Cell) : Cell :=
  (port z.1 p q, port z.2 p.swap q.swap)

def line (z : ℤ → Cell) (i : ℤ) := localContact (z (i-1)) (z i) (z (i+1))

theorem pinned (z : ℤ → Cell) (i : ℤ) (h : z i = 0) (t : ℕ) :
    line^[t] z i = 0 := by
  induction t with
  | zero => exact h
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    norm_num [line,ih,localContact,port,read,raw,shrinkTau]

def input (a σ k : ℝ) := (8*a+k*(3+σ)*a^3)/(16/11+8*a+4*k*a^3)
def H (a σ k : ℝ) := shrinkTau (1/2^20) (input a σ k)
def spin (σ a : ℝ) : Cell := (a,σ*a)

theorem dimer_rows {a σ : ℝ} (ha : 0 < a) (hs : σ = 1 ∨ σ = -1) :
    localContact 0 (spin σ a) (spin σ a) = spin σ (H a σ 1) ∧
    localContact (spin σ a) (spin σ a) 0 = spin σ (H a σ 1) ∧
    localContact (spin σ a) (spin σ a) (spin σ a) = spin σ (H a σ 2) := by
  have neg (x : ℝ) : shrinkTau (2^20)⁻¹ (-x) = -shrinkTau (2^20)⁻¹ x := by
    simpa [Genesis.SquareLaws.clip] using Genesis.SquareLaws.clip_neg x
  rcases hs with rfl | rfl <;>
    simp [localContact,port,spin,read,raw,abs_of_pos ha,H,input,← neg] <;>
    repeat' first | apply And.intro | apply Prod.ext | apply congrArg (shrinkTau (2^20)⁻¹) | ring1

def four (a σ : ℝ) (i : ℤ) : Cell := if 4 ≤ i ∧ i ≤ 7 then spin σ a else 0

theorem contact_profile {a σ : ℝ} (ha : 0 < a) (hs : σ = 1 ∨ σ = -1) :
    line (four a σ) = fun i =>
      if i = 5 ∨ i = 6 then spin σ (H a σ 2)
      else if i = 4 ∨ i = 7 then spin σ (H a σ 1) else 0 := by
  obtain ⟨l,r,m⟩ := dimer_rows ha hs
  funext i
  by_cases h : 4 ≤ i ∧ i ≤ 7
  · obtain rfl | rfl | rfl | rfl : i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    all_goals norm_num [line,four,l,r,m]
  · have z := pinned (four a σ) i (by simp [four,h]) 1
    simpa [show i ≠ 4 by omega,show i ≠ 5 by omega,show i ≠ 6 by omega,show i ≠ 7 by omega] using z

theorem crossover {a : ℝ} (ha : 0 < a) (h1 : 1/2^20 < input a (-1) 1)
    (h2 : 1/2^20 < input a (-1) 2) :
    (H a (-1) 1 < H a (-1) 2 ↔ a < 2/11) ∧
    (H a (-1) 1 = H a (-1) 2 ↔ a = 2/11) ∧
    (H a (-1) 2 < H a (-1) 1 ↔ 2/11 < a) := by
  let p := 16*a^3/((16/11+8*a+4*2*a^3)*(16/11+8*a+4*1*a^3))
  have hp : 0 < p := by unfold p; positivity
  have diff : H a (-1) 2 - H a (-1) 1 = p * (2/11-a) := by
    unfold H shrinkTau
    rw [if_pos h2,if_pos h1]
    unfold input p
    field_simp
    ring
  constructor
  · rw [← sub_pos,diff,mul_pos_iff_of_pos_left hp,sub_pos]
  constructor
  · rw [eq_comm,← sub_eq_zero,diff,mul_eq_zero,or_iff_right hp.ne',sub_eq_zero,eq_comm]
  · rw [← sub_neg,diff,show ∀ u : ℝ, p*u < 0 ↔ u < 0 from fun u => by simpa using (show p*u < p*0 ↔ u < 0 from mul_lt_mul_iff_right₀ hp),sub_neg]

theorem aligned {a : ℝ} (ha : 0 < a) (h2 : 1/2^20 < input a 1 2) :
    H a 1 1 < H a 1 2 := by
  unfold H
  rw [shrink_strict (by norm_num)]
  refine ⟨?_,Or.inr h2⟩
  unfold input
  field_simp
  linarith [show 0 < a^2 by positivity]

theorem separation_change {u v : ℝ} (hu : 0<u) (hv : 0<v) :
    (6*v+7*u)/(u+v) - (4*u+5*v)/(u+v) - 2 = (u-v)/(u+v) := by
  field_simp
  ring

end
end Genesis.InteractionLaws
