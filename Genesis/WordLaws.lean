import Genesis.FabricLaws

-- Released under MIT + No Capture License (MITNC-1.1) as described in the file LICENSE.

/-! Endpoint tests on the raw sign stencil. Integer bitsets record
reachable middle words with most significant output first. -/
namespace Genesis.WordLaws
open Genesis.FabricLaws

def parity (a b c d : Bool) := a ^^ b ^^ c ^^ d

theorem sensitive (a b c d : Bool) :
    (gate false a b c d ^^ gate true a b c d)=parity a b c d ∧
    (gate a b c d false ^^ gate a b c d true)=parity a b c d := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

def union (f : Bool → ℕ) := f false ||| f true

theorem member (f : Bool → ℕ) (i : ℕ) :
    (union f).testBit i=true ↔ ∃ b, (f b).testBit i=true := by
  simp [union,Bool.exists_bool]

def offset (n : ℕ) (b : Bool) := if b then 2^n else 0

def table : ℕ → Bool → Bool → Bool → Bool → ℕ
  | 0,a,b,c,d => if parity a b c d then 1 else 0
  | n+1,a,b,c,d => union fun r => table n b c d r <<< offset n (gate a b c d r)

def path : ℕ → Bool → Bool → Bool → Bool → ℕ → Prop
  | 0,a,b,c,d,i => parity a b c d=true ∧ i=0
  | n+1,a,b,c,d,i => ∃ r j, path n b c d r j ∧ i=offset n (gate a b c d r)+j

theorem sound (n : ℕ) (a b c d : Bool) (i : ℕ) :
    (table n a b c d).testBit i=true ↔ path n a b c d i := by
  induction n generalizing a b c d i with
  | zero =>
    cases e : parity a b c d <;> simp [table,path,e,Nat.testBit_one_eq_true_iff_self_eq_zero]
  | succ n ih =>
    rw [table,member,path]
    simp only [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,ih]
    constructor
    · rintro ⟨r,h,k⟩
      exact ⟨r,_,k,by omega⟩
    · rintro ⟨r,j,h,rfl⟩
      exact ⟨r,by omega,by simpa⟩

def words (n : ℕ) :=
  union fun a => union fun b => union fun c => union fun d =>
    if parity a b c d then table n a b c d else 0

theorem reach (n i : ℕ) : (words n).testBit i=true ↔
    ∃ a b c d, parity a b c d=true ∧ path n a b c d i := by
  simp only [words,member]
  refine exists_congr fun a => exists_congr fun b => exists_congr fun c => exists_congr fun d => ?_
  cases e : parity a b c d <;> simp [sound]

set_option maxHeartbeats 2000000 in
theorem census (n : ℕ) (h : n≤10) : words n=2^(2^n)-1 := by
  interval_cases n <;> decide +kernel

theorem coverage (n i : ℕ) (h : n≤10) (v : i<2^n) :
    ∃ a b c d, parity a b c d=true ∧ path n a b c d i := by
  rw [← reach,census n h,Nat.testBit_two_pow_sub_one]
  exact decide_eq_true v

def population : ℕ → ℕ → ℕ
  | 0,x => x%2
  | n+1,x => population n (x % 2^(2^n)) + population n (x >>> 2^n)

set_option maxHeartbeats 2000000 in
theorem next_width : population 11 (words 11)=2024 ∧
    ¬ ∃ a b c d, parity a b c d=true ∧ path 11 a b c d 32 := by
  rw [← reach]
  decide +kernel

def split (f : Bool → Bool → ℝ) :=
  ∃ g h : Bool → ℝ, ∀ x y, f x y = g x+h y

theorem endpoints (f : Bool → Bool → ℝ) (u v : Bool → Bool)
    (a : (u false ^^ u true)=true) (b : (v false ^^ v true)=true)
    (l r : Bool → ℝ) (h : split (fun x y => f (u x) (v y)+l x+r y)) : split f := by
  obtain ⟨m,n,t⟩ := h
  have inv (w : Bool → Bool) (e : (w false ^^ w true)=true) (x : Bool) : w (w x)=x := by
    cases x <;> cases p : w false <;> cases q : w true <;> simp [p,q] at e ⊢
  refine ⟨fun x => m (u x)-l (u x),fun y => n (v y)-r (v y),?_⟩
  intro x y
  have z := t (u x) (v y)
  dsimp only at z ⊢
  rw [inv u a,inv v b] at z
  linarith

theorem last (f l r : Bool → ℝ)
    (h : split (fun x y => f (gate x false false false y)+l x+r y)) :
    f true=f false := by
  obtain ⟨a,b,t⟩ := h
  have w := t false false
  have x := t true false
  have y := t false true
  have z := t true true
  simp [gate] at w x y z
  linarith

/-- For each attainable middle word the four comparisons must isolate
the indicated output table up to two independent one-end terms. -/
theorem descend (n : ℕ) (h : n≤10) (f : ℕ → Bool → Bool → ℝ)
    (isolate : ∀ a b c d i, parity a b c d=true → path n a b c d i →
      ∃ u v : Bool → Bool, (u false ^^ u true)=true ∧ (v false ^^ v true)=true ∧
        ∃ l r : Bool → ℝ, split (fun x y => f i (u x) (v y)+l x+r y))
    (i : ℕ) (hi : i<2^n) : split (f i) := by
  obtain ⟨a,b,c,d,p,q⟩ := coverage n i h hi
  obtain ⟨u,v,g,k,l,r,m⟩ := isolate a b c d i p q
  exact endpoints _ _ _ g k l r m

/-- A time-dependent presentation. The presentation predicate is
external. It must narrow by one after all endpoint tables split.
No predecessor is assumed. -/
theorem forward {X : Type} (step : X → X) (Q : ℕ → X → ℝ)
    (conserve : ∀ t x, Q t x=Q (t+1) (step x))
    (width : ℕ → ℕ → Prop) (initial : width 0 12)
    (tables : ℕ → ℕ → ℕ → Bool → Bool → ℝ)
    (isolate : ∀ t n, width t (n+2) → ∀ a b c d i,
      parity a b c d=true → path n a b c d i →
      ∃ u v : Bool → Bool, (u false ^^ u true)=true ∧ (v false ^^ v true)=true ∧
        ∃ l r : Bool → ℝ, split (fun x y => tables t n i (u x) (v y)+l x+r y))
    (reduce : ∀ t n, width t (n+2) → (∀ i < 2^n, split (tables t n i)) → width (t+1) (n+1))
    (finish : ∀ t, width t 1 → ∀ x, Q (t+1) x=0) (x : X) : Q 0 x=0 := by
  have h (n : ℕ) (u : n≤10) (t : ℕ) (a : width t (n+2)) : width (t+1) (n+1) :=
    reduce t n a (descend n u _ (isolate t n a))
  have p (n : ℕ) : ∀ t, n≤11 → width t (n+1) → ∀ y, Q t y=0 := by
    induction n with
    | zero =>
      intro t _ w y
      rw [conserve,finish t w]
    | succ n ih =>
      intro t l w y
      rw [conserve]
      exact ih (t+1) (by omega) (h n (by omega) t w) _
  exact p 11 0 (by decide) initial x

end Genesis.WordLaws
