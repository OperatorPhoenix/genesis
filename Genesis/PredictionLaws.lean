import Mathlib

-- Released under MIT + No Capture License (MITNC-1.1) as described in the file LICENSE.

/-! Predictions and candidate constraints live outside the physical step.
Each history may admit a different set of experimental continuations. -/
namespace Genesis.PredictionLaws

section
variable {H V W P Y : Type*} (o : H → V) (allow : H → P → Prop) (read : H → P → Y)

def Predicts : Prop :=
  ∃ g : V → P → Option Y, ∀ h p, allow h p → g (o h) p = some (read h p)

theorem common : Predicts o allow read ↔
    ∀ h k p, o h = o k → allow h p → allow k p → read h p = read k p := by
  constructor
  · rintro ⟨g,hg⟩ h k p he a b
    apply Option.some.inj
    rw [← hg _ _ a,← hg _ _ b,he]
  · intro agree
    classical
    let ok (v : V) (p : P) := ∃ h, o h = v ∧ allow h p
    refine ⟨fun v p => if hv : ok v p then some (read hv.choose p) else none, ?_⟩
    intro h p a
    have hv : ok (o h) p := ⟨h,rfl,a⟩
    dsimp only
    rw [dif_pos hv]
    exact congrArg some (agree _ _ _ hv.choose_spec.1 hv.choose_spec.2 a)

theorem obstruction : ¬Predicts o allow read ↔
    ∃ h k p, o h = o k ∧ allow h p ∧ allow k p ∧ read h p ≠ read k p := by
  rw [common]
  push Not
  rfl

theorem refine (r : H → W) (fine : ∀ h k, r h = r k → o h = o k)
    (old : Predicts o allow read) : Predicts r allow read :=
  (common _ _ _).mpr fun h k p e => (common _ _ _).mp old h k p (fine h k e)

theorem restrictProbes (narrow : H → P → Prop)
    (sub : ∀ h p, narrow h p → allow h p) (old : Predicts o allow read) :
    Predicts o narrow read :=
  (common _ _ _).mpr fun h k p e a b =>
    (common _ _ _).mp old h k p e (sub _ _ a) (sub _ _ b)

theorem necessary (r : H → W) (new : Predicts r allow read)
    {h k : H} {p : P} (a : allow h p) (b : allow k p) (split : read h p ≠ read k p) :
    r h ≠ r k := fun e => split ((common _ _ _).mp new h k p e a b)

end

section
variable {M : Type*} (s : Finset M) (p : M → Prop)

/-- An empty version space is an inconsistent evidence set. It cannot
force either label. A mixed fiber is compatible in both directions. -/
def Forced : Prop := s.Nonempty ∧ ∀ m ∈ s, p m
def Compatible : Prop := ∃ m ∈ s, p m
def Inconsistent : Prop := ¬Compatible s p

theorem classify :
    (s = ∅ ∧ ¬Forced s p ∧ ¬Forced s (fun m => ¬p m)) ∨
    Forced s p ∨ (Compatible s p ∧ Compatible s (fun m => ¬p m)) ∨
    (s.Nonempty ∧ Inconsistent s p) := by
  by_cases ne : s.Nonempty
  · by_cases yes : Compatible s p
    · by_cases all : ∀ m ∈ s, p m
      · exact Or.inr (Or.inl ⟨ne,all⟩)
      · push Not at all
        exact Or.inr (Or.inr (Or.inl ⟨yes,all⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨ne,yes⟩))
  · exact Or.inl ⟨Finset.not_nonempty_iff_eq_empty.mp ne,fun h => ne h.1,fun h => ne h.1⟩

theorem forced_iff : Forced s p ↔ Compatible s p ∧ Inconsistent s (fun m => ¬p m) := by
  constructor
  · rintro ⟨⟨m,hm⟩,all⟩
    exact ⟨⟨m,hm,all m hm⟩,fun ⟨k,hk,n⟩ => n (all k hk)⟩
  · rintro ⟨⟨m,hm,_⟩,no⟩
    exact ⟨⟨m,hm⟩,fun k hk => by_contra fun n => no ⟨k,hk,n⟩⟩

theorem surviving {t : Finset M} (sub : t ⊆ s) (live : t.Nonempty)
    (f : Forced s p) : Forced t p := ⟨live,fun k hk => f.2 k (sub hk)⟩

theorem separates {Y : Type*} (test : M → Y) (value : Y) [DecidableEq Y]
    (live : ∃ m ∈ s, test m = value) (lost : ∃ k ∈ s, test k ≠ value) :
    (s.filter (fun m => test m = value)).Nonempty ∧
      (s.filter (fun m => test m = value)).card < s.card := by
  obtain ⟨m,hm,e⟩ := live
  obtain ⟨k,hk,d⟩ := lost
  exact ⟨⟨m,Finset.mem_filter.mpr ⟨hm,e⟩⟩,Finset.card_lt_card
    ⟨Finset.filter_subset _ _,fun sub => d (Finset.mem_filter.mp (sub hk)).2⟩⟩

end

/-- State includes any retained record or environment available to the
probe. Equal partial readings are insufficient for this conclusion. -/
theorem merged {X I Y : Type*} (step : X → I → X) (read : X → Y)
    (left right future : List I) (x y : X)
    (same : left.foldl step x = right.foldl step y) (t : ℕ) :
    read ((left ++ future.take t).foldl step x) =
      read ((right ++ future.take t).foldl step y) := by
  rw [List.foldl_append,List.foldl_append,same]

end Genesis.PredictionLaws
