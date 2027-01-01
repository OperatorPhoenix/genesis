import Genesis.WitnessLaws

-- Released under MIT + No Capture License (MITNC-1.1) as described in the file LICENSE.

/-! Two evaluations at the same ports. Raw bits on X, not defects
relative to the fabric background. Counterfactual interventions are
separate from the autonomous evolution. -/
namespace Genesis.FeedbackLaws
open Genesis.FabricLaws Genesis.WitnessLaws

theorem cone (f g : Field) (n : ℕ) (x : ℤ)
    (h : ∀ i, x - 2*(n:ℤ) ≤ i → i ≤ x + 2*(n:ℤ) → f i = g i) :
    rule^[n] f x = rule^[n] g x := by
  induction n generalizing x with
  | zero => exact h x (by simp) (by simp)
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply' rule n g]
    unfold rule
    congr 1 <;> apply ih <;> intro i a b <;> apply h <;> omega

def neighborhood (f : Field) (r : ℕ) : List Bool := (List.range (2*r+1)).map fun j : ℕ => f (-(r:ℤ)+(j:ℤ))

def digits (w offset r : ℕ) :=
  (List.range (2*r+1)).map fun j => w.testBit (offset-r+j)

theorem sample {f : Field} {n w : ℕ} (h : Fits f n w) (r : ℕ) (hr : r < n) :
    neighborhood f r = digits w n r := by
  unfold neighborhood digits

  refine List.map_congr_left fun j hj => ?_
  have := List.mem_range.mp hj
  rw [← h (n-r+j) (by omega)]
  exact congrArg f (by omega)

theorem cell {f g : Field} {r : ℕ} (e : neighborhood f r = neighborhood g r)
    (i : ℤ) (lo : -(r:ℤ) ≤ i) (hi : i ≤ r) : f i = g i := by
  let j := (i+r).toNat
  have hj : j < 2*r+1 := by unfold j; omega
  have d := congrArg (fun l : List Bool => l[j]?) e
  have eq : -(r:ℤ) + (j:ℤ) = i := by unfold j; omega
  simp [neighborhood,hj,eq] at d
  exact d

def ports (f : Field) (u v : Bool) : Field := fun i =>
  if i = -1 then u else if i = 3 then v else f i

def table (f : Field) :=
  [rule^[2] (ports f false false) 0, rule^[2] (ports f false true) 0,
   rule^[2] (ports f true false) 0, rule^[2] (ports f true true) 0]

def early (p : Bool) := [false,false,false,true,true,true,false,p,false]
def late (extra p k : Bool) :=
  [true,k,false,true,extra,extra,extra,if extra then false else p,true]

def answers (extra k : Bool) :=
  if extra then [!k,k,k,!k] else [false,false,k,!k]

theorem early_gate (f : Field) (p : Bool) (h : neighborhood f 4 = early p) :
    f (-1) = true ∧ f 3 = p ∧ table f = [true,true,false,true] ∧ rule^[2] f 0 = p := by
  have r9 : List.range 9 = [0,1,2,3,4,5,6,7,8] := rfl
  norm_num [neighborhood,early,r9] at h
  rcases h with ⟨a,b,c,d,k,l,r,s,t⟩
  cases p <;> norm_num [table,Function.iterate_succ_apply,rule,ports,gate,a,b,c,d,k,l,r,s,t]

theorem late_gate (f : Field) (extra p k : Bool) (h : neighborhood f 4 = late extra p k) :
    f (-1) = true ∧ f 3 = (if extra then false else p) ∧ table f = answers extra k ∧
    rule^[2] f 0 = (if extra then k else p ^^ k) := by
  have r9 : List.range 9 = [0,1,2,3,4,5,6,7,8] := rfl
  norm_num [neighborhood,late,r9] at h
  rcases h with ⟨a,b,c,d,q,l,r,s,t⟩
  cases extra <;> cases p <;> cases k <;>
    norm_num [table,Function.iterate_succ_apply,rule,ports,gate,answers,a,b,c,d,q,l,r,s,t]

def start (extra p z : Bool) :=
  17205360001980041135 ^^^ (if p then 2^35 else 0) ^^^
    (if z then 2^12 else 0) ^^^ (if extra then 2^51 else 0 : ℕ)

def context (extra p k : Bool) :=
  [true,false,k,false,false,false,true,true,false,true,false,false,false,true,false,
   (!extra && !p),!extra,extra,true,!extra,true]

def central := [true,true,false,true,false,false,false,true,false]

set_option maxHeartbeats 5000000 in
theorem packed (extra p z : Bool) :
    let w := start extra p z
    digits w 32 4 = early p ∧
    digits (sweep^[10] w) 12 10 = context extra p (p ^^ z) ∧
    digits (sweep^[10] w) 12 4 = central ∧
    digits (sweep^[13] w) 6 4 = late extra p (p ^^ z) ∧
    (sweep^[2] w) ^^^ (sweep^[2] (start extra false z)) =
      (if p then 2^28 else 0) := by
  cases extra <;> cases p <;> cases z <;> decide +kernel

theorem evaluate {f : Field} {extra p z : Bool} (h : Fits f 32 (start extra p z)) :
    f (-1) = true ∧ f 3 = p ∧ table f = [true,true,false,true] ∧ rule^[2] f 0 = p ∧
    neighborhood (rule^[10] f) 10 = context extra p (p ^^ z) ∧
    neighborhood (rule^[10] f) 4 = central ∧
    neighborhood (rule^[13] f) 4 = late extra p (p ^^ z) ∧
    table (rule^[13] f) = answers extra (p ^^ z) ∧
    rule^[15] f 0 = (if extra then p ^^ z else z) := by
  obtain ⟨a,b,c,d,_⟩ := packed extra p z
  obtain ⟨h₁,h₂,h₃,h₄⟩ := early_gate f p ((sample h 4 (by decide)).trans a)
  have l := (sample (run h 13) 4 (by decide)).trans d
  obtain ⟨_,_,t,r⟩ := late_gate _ _ _ _ l
  refine ⟨h₁,h₂,h₃,h₄,(sample (run h 10) 10 (by decide)).trans b,
    (sample (run h 10) 4 (by decide)).trans c,l,t,?_⟩
  rw [show (15:ℕ) = 2+13 by decide,Function.iterate_add_apply,r]
  cases extra <;> cases p <;> cases z <;> rfl

theorem only_center {f g : Field} {extra z : Bool}
    (h : Fits f 32 (start extra false z)) (k : Fits g 32 (start extra true z))
    (same : ∀ i, i ≠ 3 → f i = g i) (i : ℤ) :
    rule^[2] f i ≠ rule^[2] g i ↔ i = 0 := by
  constructor
  · intro bad
    by_cases inside : -1 ≤ i ∧ i ≤ 7
    · let j := (i+28).toNat
      have hj : j < 2*(32-2*2) := by unfold j; omega
      have eq : (j:ℤ) - ((32-2*2:ℕ):ℤ) = i := by unfold j; omega
      have u := run h 2 j hj
      have v := run k 2 j hj
      rw [eq] at u v
      have r := congrArg (fun n : ℕ => n.testBit j) (packed extra true z).2.2.2.2
      rw [if_pos rfl,Nat.testBit_xor,Nat.testBit_two_pow,← u,← v] at r
      by_contra hn
      have ne : 28 ≠ j := by unfold j; omega
      simp [ne] at r
      exact bad r.symm
    · exact False.elim (bad (cone f g 2 i fun a l r => same a (by omega)))
  · rintro rfl
    rw [(evaluate h).2.2.2.1,(evaluate k).2.2.2.1]
    decide

/-- A convenient exterior extension for the dependency-cone proof. -/
def extend (w : ℕ) : Field := fun i => w.testBit (i+32).toNat

theorem fits_extend (w : ℕ) : Fits (extend w) 32 w := by
  intro j _
  simp [extend]

theorem five_steps {f : Field} {extra p k : Bool}
    (h : neighborhood f 10 = context extra p k) :
    neighborhood (rule^[3] f) 4 = late extra p k ∧
    table (rule^[3] f) = answers extra k ∧
    rule^[5] f 0 = (if extra then k else p ^^ k) := by
  let g := extend (start extra p (p ^^ k))
  have h₀ : Fits g 32 (start extra p (p ^^ k)) := fits_extend _
  obtain ⟨_,_,_,_,c,_,l,_,_⟩ := evaluate h₀
  rw [show (p ^^ (p ^^ k)) = k by cases p <;> cases k <;> rfl] at c l
  have eq : neighborhood (rule^[3] f) 4 = late extra p k := by
    rw [← l,show (13:ℕ) = 3+10 by decide,Function.iterate_add_apply]
    unfold neighborhood
    refine List.map_congr_left fun j hj => ?_
    have := List.mem_range.mp hj
    exact cone _ _ _ _ (fun i a b => cell (h.trans c.symm) i (by omega) (by omega))
  obtain ⟨_,_,a,b⟩ := late_gate _ _ _ _ eq
  exact ⟨eq,a,by rw [show (5:ℕ) = 2+3 by decide,Function.iterate_add_apply,b]⟩

def flipTwo (f : Field) (u v : Bool) : Field := fun i =>
  if i = -8 then f i ^^ u else if i = 5 then f i ^^ v else f i

theorem changed {f : Field} {p k : Bool} (h : neighborhood f 10 = context false p k)
    (u v : Bool) :
    neighborhood (flipTwo f u v) 10 = context false (p ^^ v) (k ^^ u) := by
  have r : List.range 21 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20] := rfl
  norm_num [neighborhood,context,r] at h ⊢
  rcases h with ⟨a,b,c,d,e,g,i,j,l,m,n,o,q,s,t,w,x,y,z,aa,bb⟩
  norm_num [flipTwo,a,b,c,d,e,g,i,j,l,m,n,o,q,s,t,w,x,y,z,aa,bb]

theorem reversal {f : Field} {p z : Bool} (h : Fits f 32 (start false p z)) (u v : Bool) :
    let g := flipTwo (rule^[10] f) u v
    table (rule^[3] g) = answers false (p ^^ z ^^ u) ∧
    rule^[5] g 0 = (z ^^ u ^^ v) := by
  have hc := (evaluate h).2.2.2.2.1
  obtain ⟨_,t,o⟩ := five_steps (changed hc u v)
  exact ⟨t,o.trans (by cases p <;> cases z <;> cases u <;> cases v <;> rfl)⟩

end Genesis.FeedbackLaws
