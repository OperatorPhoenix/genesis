import Genesis.PredictionLaws
import Genesis.DriftLaws

-- Released under MIT + No Capture License (MITNC-1.1) as described in the file LICENSE.

/-! Autonomous retention and a common read experiment. The timing proof
uses the free masks. Contact outcomes and isolation are distinct premises. -/
namespace Genesis.RecordLaws
open Genesis.PredictionLaws Genesis.DriftLaws
section
variable {X I Y : Type*}

theorem retained {F : X → X} {A B : Set X} (ha : Set.MapsTo F A A)
    (hb : Set.MapsTo F B B) (d : Disjoint A B) {x y : X} (u : x ∈ A) (v : y ∈ B)
    (n m : ℕ) : F^[n] x ≠ F^[m] y := by
  intro e
  exact Set.disjoint_left.mp d ((ha.iterate n) u) (e.symm ▸ (hb.iterate m) v)

theorem invariant_iff (F : X → X) (x y : X) :
    (∀ n m : ℕ, F^[n] x ≠ F^[m] y) ↔
    ∃ A B : Set X, x ∈ A ∧ y ∈ B ∧ Set.MapsTo F A A ∧ Set.MapsTo F B B ∧ Disjoint A B := by
  constructor
  · intro sep
    let orbit (z : X) := Set.range fun n : ℕ => F^[n] z
    have keep (z : X) : Set.MapsTo F (orbit z) (orbit z) := by
      rintro _ ⟨n,rfl⟩
      exact ⟨n+1,Function.iterate_succ_apply' _ _ _⟩
    refine ⟨orbit x,orbit y,⟨0,rfl⟩,⟨0,rfl⟩,keep x,keep y,Set.disjoint_left.mpr ?_⟩
    rintro _ ⟨n,rfl⟩ ⟨m,h⟩
    exact sep n m h.symm
  · rintro ⟨A,B,h,k,a,b,d⟩
    exact retained a b d h k

/-- A fixed tester separates the stored alternatives, while the
unprobed readout remains constant. No access to preparation labels. -/
theorem causal {F : X → X} {A B : Set X} (ha : Set.MapsTo F A A)
    (hb : Set.MapsTo F B B) {x y : X} (u : x ∈ A) (v : y ∈ B)
    (test : I → X → Y) (idle probe : I) (off on : Y) (diff : off ≠ on)
    (a : ∀ z ∈ A, test idle z = off ∧ test probe z = off)
    (b : ∀ z ∈ B, test idle z = off ∧ test probe z = on) :
    Disjoint A B ∧ ∀ n : ℕ,
      test idle (F^[n] x) = test idle (F^[n] y) ∧
      test probe (F^[n] x) ≠ test probe (F^[n] y) := by
  constructor
  · exact Set.disjoint_left.mpr fun {z} f g => diff ((a z f).2.symm.trans (b z g).2)
  intro n
  obtain ⟨h,k⟩ := a _ (ha.iterate n u)
  obtain ⟨l,m⟩ := b _ (hb.iterate n v)
  exact ⟨h.trans l.symm,by rw [k,m]; exact diff⟩

theorem erased {S : Type*} (localState : S → X) (step : X → I → X) (read : X → Y)
    {x y : S} (e : localState x = localState y) (w : List I) (t : ℕ) :
    read ((w.take t).foldl step (localState x)) = read ((w.take t).foldl step (localState y)) :=
  merged step read [] [] w _ _ e t

/-- Mere membership in the same invariant set permits later differences. -/
theorem same_set : ∃ A : Set Bool, Set.MapsTo id A A ∧ true ∈ A ∧ false ∈ A ∧
    id true ≠ id false := ⟨Set.univ,fun _ _ => trivial,trivial,trivial,by decide⟩

end

theorem phases : step (455,17) = (455,238) ∧ step (455,238) = (455,17) ∧
    T 27 = 27 ∧ jump 27 = -1 ∧ T 78 = 78 ∧ jump 78 = 1 := by decide +kernel

theorem storage (n : ℕ) : step^[n] (455,17) =
    if n%2 = 0 then (455,17) else (455,238) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih]
    split_ifs <;> first | omega | exact phases.1 | exact phases.2.1

theorem flight (a : ℤ) (n : ℕ) :
    step^[n] (a,27) = (a-n,27) ∧ step^[n] (a,78) = (a+n,78) := by
  obtain ⟨_,_,p,q,r,s⟩ := phases
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply' step n (a,78),
      ih.1,ih.2]
    change (a-n+jump 27,T 27) = _ ∧ (a+n+jump 78,T 78) = _
    rw [p,q,r,s]
    constructor <;> congr 1 <;> omega

theorem timing (t : ℕ) (late : 501 ≤ t) (odd : t%2 = 1) :
    step^[450] (2,78) = (452,78) ∧ step^[450] (455,17) = (455,17) ∧
    step^[t] (455,17) = (455,238) ∧ step^[t] (458+t,27) = (458,27) ∧
    step^[t+11] (458+t,27) = (447,27) ∧
    (∀ n : ℕ, n ≤ 461 → 456 + 11 + 2 < (458+(t:ℤ)-n)) ∧
    (∀ n : ℕ, n < t → 455 + 4 ≤ (458+(t:ℤ)-n)) := by
  rw [(flight 2 450).2,storage 450,storage t,(flight _ t).1,(flight _ (t+11)).1]
  norm_num [odd]
  refine ⟨by ring,?_,?_⟩ <;> intros <;> omega

/-- The two-tick hold clock starts on the odd phase at 461. A common
read test reports the status of the probe at t+11. The eleven-step
contact certificate and non-interference up to contact are premises. -/
theorem later_read {X : Type*} {F : X → X} (read : X → Bool)
    (A B : Set X) (ha : Set.MapsTo F A A) (hb : Set.MapsTo F B B)
    (present : ∀ x ∈ A, read x = false) (vacant : ∀ x ∈ B, read x = true)
    (store empty : ℕ → X)
    (written : store 461 ∈ A ∧ empty 461 ∈ B)
    (hold : ∀ i : ℕ, 461 ≤ i → i%2 = 1 →
      store (i+2) = F (store i) ∧ empty (i+2) = F (empty i))
    (t : ℕ) (late : 501 ≤ t) (odd : t%2 = 1) :
    read (store t) = false ∧ read (empty t) = true ∧ store t ≠ empty t := by
  have go (n : ℕ) : store (461+2*n) ∈ A ∧ empty (461+2*n) ∈ B := by
    induction n with
    | zero => exact written
    | succ n ih =>
      obtain ⟨a,b⟩ := hold (461+2*n) (by omega) (by omega)
      rw [show 461+2*(n+1) = 461+2*n+2 by omega,a,b]
      exact ⟨ha ih.1,hb ih.2⟩
  have h := go ((t-461)/2)
  rw [show 461+2*((t-461)/2) = t by omega] at h
  have a := present _ h.1
  have b := vacant _ h.2
  refine ⟨a,b,fun e => ?_⟩
  rw [e,b] at a
  contradiction

end Genesis.RecordLaws
