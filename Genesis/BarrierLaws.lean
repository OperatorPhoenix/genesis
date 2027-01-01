import Genesis.WedgeLaws

-- Released under MIT + No Capture License (MITNC-1.1) as described in the file LICENSE.

/-! Separation on one parity of a line with varying coins.
Uniform bounds suffice, without a compact-support assumption. -/
noncomputable section
namespace Genesis.BarrierLaws
open Genesis.ReferenceLaws Genesis.SourceLaws Genesis.GrainLaws Genesis.WedgeLaws
abbrev Movie := ℕ → State

structure Walk (z : Movie) (M : ℝ) : Prop where
  bound : ∀ n j, |(z n j).2| ≤ M ∧ |(z n j).1| ≤ M
  rows : ∀ n j,
    let x := (z n (j-1)).1
    let y := (z n (j+1)).2
    let w := z (n+1) j
    Test x y w ∧ Test y x (w.2,w.1) ∧ (w=0 ↔ x=0 ∧ y=0)

variable {z : Movie} {M : ℝ}

theorem empty (w : Walk z M) (t : ℕ) (r : ℤ)
    (h : Wall z t r ∨ ∀ n, t ≤ n → ∀ i, i < r → z n i=0) : z t=0 := by
  refine no_strip z (fun n j => (w.rows n j).1) ?_ M w.bound t r h
  intro n j
  simpa only [reflected,show -(j-1)= -j+1 by omega,show -(j+1)= -j-1 by omega]
    using (w.rows n (-j)).2.1

theorem path (w : Walk z M) (j : ℤ) (nz : z 0 j ≠ 0) :
    ∃ f : ℕ → ℤ, f 0=j ∧ ∀ n, z n (f n) ≠ 0 ∧ |f (n+1)-f n|=1 := by
  classical
  let f : ℕ → ℤ := Nat.rec j (fun n i => if (z n i).1=0 then i-1 else i+1)
  have a (n : ℕ) : f (n+1)=if (z n (f n)).1=0 then f n-1 else f n+1 := rfl
  refine ⟨f,rfl,fun n => ⟨?_,?_⟩⟩
  · induction n with
    | zero => exact nz
    | succ n ih =>
      intro e
      rw [a] at e
      split at e
      next h =>
        have p := ((w.rows n _).2.2.mp e).2
        rw [sub_add_cancel] at p
        exact ih (Prod.ext h p)
      next h =>
        have p := ((w.rows n _).2.2.mp e).1
        rw [add_sub_cancel_right] at p
        exact h p
  · rw [a]; split <;> simp [sub_eq_add_neg,add_assoc,add_comm]

def restrictSide (z : Movie) (f : ℕ → ℤ) (left : Bool) : Movie :=
  fun n j => if (if left then j < f n else f n < j) then z n j else 0

theorem side (w : Walk z M) (f : ℕ → ℤ) (left : Bool)
    (step : ∀ n, |f (n+1)-f n|=1) (vac : ∀ n, z n (f n)=0)
    (par : ∀ n j, z n j≠0 → j%2=f n%2) : Walk (restrictSide z f left) M := by
  constructor
  · intro n j
    unfold restrictSide
    have h : 0 ≤ M := (abs_nonneg _).trans (w.bound n j).1
    split_ifs <;> first | exact w.bound n j | simp [h]
  intro n j
  let P := fun (m : ℕ) (i : ℤ) => if left then i < f m else f m < i
  have keep (i : ℤ) (h : |i-j|=1) (a : z n i ≠ 0) (b : z (n+1) j ≠ 0) :
      P n i ↔ P (n+1) j := by
    have k : i ≠ f n := fun e => a (e.symm ▸ vac n)
    have l : j ≠ f (n+1) := fun e => b (e.symm ▸ vac _)
    have t := par n i a
    have m := abs_le.mp (step n).le
    have r := abs_le.mp h.le
    unfold P
    split <;> omega
  have e := w.rows n j
  have x : (restrictSide z f left n (j-1)).1 =
      if P (n+1) j then (z n (j-1)).1 else 0 := by
    by_cases h : (z n (j-1)).1=0
    · simp [restrictSide,apply_ite Prod.fst,h]
    have a := keep (j-1) (by simp [sub_eq_add_neg,add_comm,add_left_comm]) (fun v => h (by rw [v];rfl)) (fun v => h (e.2.2.mp v).1)
    change (if P n (j-1) then z n (j-1) else (0 : Pair)).1 = _
    rw [if_congr a rfl rfl]
    split <;> rfl
  have y : (restrictSide z f left n (j+1)).2 =
      if P (n+1) j then (z n (j+1)).2 else 0 := by
    by_cases h : (z n (j+1)).2=0
    · simp [restrictSide,apply_ite Prod.snd,h]
    have a := keep (j+1) (by simp [sub_eq_add_neg,add_comm,add_left_comm]) (fun v => h (by rw [v];rfl)) (fun v => h (e.2.2.mp v).2)
    change (if P n (j+1) then z n (j+1) else (0 : Pair)).2 = _
    rw [if_congr a rfl rfl]
    split <;> rfl
  dsimp only
  rw [x,y,show restrictSide z f left (n+1) j=if P (n+1) j then z (n+1) j else 0 from rfl]
  split
  · exact e
  · simp [Test]

theorem ray (w : Walk z M) (b j : ℤ) (a : z 0 j≠0) (f : ∀ i, b < i → z 0 i=0) :
    ∃ t, ∀ n : ℕ, z (t+n) (b+1+n)≠0 := by
  classical
  have ex : ∃ n, ∃ i, b < i ∧ z n i≠0 := by
    by_contra! h
    exact a (by rw [empty w 0 b (.inl (fun n _ i hi => h n i hi))];rfl)
  obtain ⟨i,g,l⟩ := Nat.find_spec ex
  have nz : Nat.find ex≠0 := by
    intro q
    rw [q] at l
    exact l (f _ g)
  obtain ⟨t,p⟩ := Nat.exists_eq_succ_of_ne_zero nz
  have past (k : ℤ) (q : b < k) : z t k=0 := by
    by_contra m
    have r := Nat.find_min' ex (show ∃ u, b < u ∧ z t u≠0 from ⟨k,q,m⟩)
    omega
  have push (n : ℕ) (r : ℤ) (u : ∀ k, r < k → z n k=0)
      (k : ℤ) (v : r+1 < k) : z (n+1) k=0 := by
    apply (w.rows n k).2.2.mpr
    rw [u (k-1) (by omega),u (k+1) (by omega)]
    exact ⟨rfl,rfl⟩
  rw [p] at l
  have ii : i=b+1 := by
    have q := le_of_not_gt fun m => l (push t b past i m)
    omega
  subst i
  have m (n : ℕ) : (z (t+1+n) (b+1+n)).1≠0 ∧
      ∀ i, b+1+(n:ℤ) < i → z (t+1+n) i=0 := by
    induction n with
    | zero =>
      simp only [Nat.cast_zero,add_zero]
      exact ⟨fun v => l (((w.rows t (b+1)).1.1 (by rw [past (b+1+1) (by omega)];rfl) v).2),
        push t b past⟩
    | succ n ih =>
      rw [Nat.cast_succ,← add_assoc (b+1),← Nat.add_assoc]
      refine ⟨?_,push _ _ ih.2⟩
      intro d
      have k := ((w.rows (t+1+n) (b+1+n+1)).1.1
        (by rw [ih.2 (b+1+n+1+1) (by omega)];rfl) d).1
      rw [add_sub_cancel_right] at k
      exact ih.1 k
  exact ⟨t+1,fun n e => (m n).1 (by rw [e];rfl)⟩

theorem ordered {v : Movie} (r : Walk z M) (b : Walk v M)
    (sep : ∀ n i, z n i≠0 → v n i=0)
    (par : ∀ n i j, z n i≠0 → v n j≠0 → i%2=j%2)
    (i j : ℤ) (red : z 0 i≠0) (blue : v 0 j≠0) (lt : i < j) : False := by
  obtain ⟨f,start,a⟩ := path b j blue
  have w := side r f true (fun n => (a n).2)
    (fun n => by by_contra h; exact (a n).1 (sep n _ h))
    (fun n k h => par n _ _ h (a n).1)
  obtain ⟨t,h⟩ := ray w j i (by simpa [restrictSide,start,lt] using red)
    (fun k g => by simp [restrictSide,start,not_lt.mpr g.le])
  let g := fun n : ℕ => j+1+(n:ℤ)
  have live (n : ℕ) : g n < f (t+n) ∧ z (t+n) (g n)≠0 := by
    have m := h n
    simpa [restrictSide,g] using m
  have tail : Walk (fun n => v (t+n)) M :=
    ⟨fun n => b.bound _, fun n j => by simpa [← Nat.add_assoc] using b.rows (t+n) j⟩
  have q := side tail g false (fun n => by
    simp only [g,Nat.cast_succ]; rw [show j+1+((n:ℤ)+1)-(j+1+n)=1 by ring,abs_one])
    (fun n => sep _ _ (live n).2) (fun n k p => (par _ _ _ (live n).2 p).symm)
  have e := empty q 0 (j+1) (.inr (by
    intro n _ k hk
    have m : ¬ g n < k := by unfold g; omega
    simp [restrictSide,m]))
  have y := congrFun e (f (t+0))
  have d := (live 0).1
  exact (a (t+0)).1 (by simpa only [restrictSide,Bool.false_eq_true,if_false,if_pos d,
    Pi.zero_apply] using y)

theorem exclusive {v : Movie} (r : Walk z M) (b : Walk v M)
    (sep : ∀ n i, z n i≠0 → v n i=0)
    (par : ∀ n i j, z n i≠0 → v n j≠0 → i%2=j%2) : z 0=0 ∨ v 0=0 := by
  by_cases h : ∀ i, z 0 i=0
  · exact Or.inl (funext h)
  push Not at h
  obtain ⟨i,hi⟩ := h
  right
  ext1 j
  by_contra p
  rcases lt_trichotomy i j with k|rfl|k
  · exact ordered r b sep par _ _ hi p k
  · exact p (sep 0 i hi)
  · exact ordered b r (fun n x u => by by_contra q; exact u (sep n x q))
      (fun n x y u m => (par n y x m u).symm) _ _ p hi k

open Filter Topology

/-- z and v typically are the sum and difference of two movies on
one moving parity. Current orthogonality is equality of original powers.
A pure incoming rail in a mixing row lights the first output channel. -/
theorem identify {v : Movie} (r : Walk z M) (b : Walk v M)
    (par : ∀ n i j, z n i≠0 → v n j≠0 → i%2=j%2)
    (orth : ∀ n i, (z n i).1*(v n i).1+(z n i).2*(v n i).2=0)
    (inc : ∀ n i, (z n (i-1)).1*(v n (i-1)).1+(z n (i+1)).2*(v n (i+1)).2=0)
    (tail : ∀ n, Tendsto (fun j => (z n j).1*(v n j).1) atTop (𝓝 0))
    (mix : ∀ w : Movie, w=z ∨ w=v → ∀ n i, (w (n+1) i).1=0 →
        ((w n (i-1)).1=0 ∨ (w n (i+1)).2=0) → w (n+1) i=0) :
    z 0=0 ∨ v 0=0 := by
  have rail (n : ℕ) (i : ℤ) : (z n i).1*(v n i).1=0 ∧ (z n i).2*(v n i).2=0 := by
    have e (j : ℕ) : (z n (i+2*j)).1*(v n (i+2*j)).1=(z n i).1*(v n i).1 := by
      induction j with
      | zero => simp
      | succ j ih =>
        have t := inc n (i+2*j+1)
        rw [add_sub_cancel_right,ih] at t
        rw [show i+2*((j+1:ℕ):ℤ)=i+2*j+1+1 by omega]
        linarith only [t,orth n (i+2*j+1+1)]
    have lim : Tendsto (fun j : ℕ => i+2*(j:ℤ)) atTop atTop := by
      refine tendsto_atTop.2 (fun a => eventually_atTop.2 ⟨(a-i).toNat,fun j h => ?_⟩)
      omega
    have t := (tail n).comp lim
    simp only [Function.comp_def,e] at t
    have k := tendsto_nhds_unique t tendsto_const_nhds
    exact ⟨k.symm,by linarith only [k,orth n i]⟩
  have sep (n : ℕ) (i : ℤ) (a : z (n+1) i≠0) : v (n+1) i=0 := by
    by_contra d
    have m := mul_eq_zero.mp (rail n (i-1)).1
    have k := mul_eq_zero.mp (rail n (i+1)).2
    have x := mul_eq_zero.mp (rail (n+1) i).1
    rcases m with u|u <;> rcases k with w|w
    · exact a ((r.rows n i).2.2.mpr ⟨u,w⟩)
    · rcases x with t|t
      · exact a (mix z (.inl rfl) n i t (.inl u))
      · exact d (mix v (.inr rfl) n i t (.inr w))
    · rcases x with t|t
      · exact a (mix z (.inl rfl) n i t (.inr w))
      · exact d (mix v (.inr rfl) n i t (.inl u))
    · exact d ((b.rows n i).2.2.mpr ⟨u,w⟩)
  have shift {w : Movie} (l : Walk w M) : Walk (fun n => w (n+1)) M :=
    ⟨fun n => l.bound _,fun n => l.rows _⟩
  have back {w : Movie} (l : Walk w M) (a : w 1=0) : w 0=0 := by
    ext1 i
    have p := ((l.rows 0 (i+1)).2.2.mp (by rw [a];rfl)).1
    have q := ((l.rows 0 (i-1)).2.2.mp (by rw [a];rfl)).2
    rw [add_sub_cancel_right] at p
    rw [sub_add_cancel] at q
    exact Prod.ext p q
  exact (exclusive (shift r) (shift b) sep (fun n => par (n+1))).imp (back r) (back b)

/-- Compactness makes pointwise discrimination uniform. Only continuity
on the restricted family is needed. The index can enumerate space and time. -/
theorem finite_margin {X : Type} [TopologicalSpace X] (S : Set X) (k : IsCompact S)
    (p : ℕ → X → ℝ) (c : ∀ i, ContinuousOn (p i) S) (d : ∀ x ∈ S, ∃ i, 0 < p i x) :
    ∃ n : ℕ, ∀ x ∈ S, ∃ i ≤ n, 1 / ((n:ℝ)+1) < p i x := by
  let U (n : ℕ) : Set S := {x | ∃ i ≤ n, 1 / ((n:ℝ)+1) < p i x}
  have m : Monotone U := by
    intro n j h x
    rintro ⟨i,l,a⟩
    exact ⟨i,l.trans h,lt_of_le_of_lt (by gcongr) a⟩
  have o (n : ℕ) : IsOpen (U n) := by
    rw [show U n = ⋃ i ≤ n, {x : S | 1 / ((n:ℝ)+1) < p i x} by ext; simp [U]]
    exact isOpen_iUnion (fun i => isOpen_iUnion fun _ =>
      isOpen_lt continuous_const (c i).restrict)
  have cov : (Set.univ : Set S) ⊆ ⋃ n, U n := by
    intro x _
    obtain ⟨i,a⟩ := d x x.property
    obtain ⟨n,h⟩ := exists_nat_one_div_lt a
    exact Set.mem_iUnion.mpr ⟨max i n, show x ∈ U (max i n) from ⟨i,le_max_left _ _,lt_of_le_of_lt (by gcongr; exact le_max_right _ _) h⟩⟩
  haveI : CompactSpace S := isCompact_iff_compactSpace.mp k
  obtain ⟨n,h⟩ := isCompact_univ.elim_directed_cover U o cov m.directed_le
  exact ⟨n,fun x hx => h (Set.mem_univ (⟨x,hx⟩ : S))⟩

end Genesis.BarrierLaws
