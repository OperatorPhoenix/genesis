import Genesis.DriftLaws

-- Released under MIT + No Capture License (MITNC-1.1) as described in the file LICENSE.

/-! Trial 19424. Prepared outgoing frames after the six-tick exchange.
The gap counts vacant sites, with positions on the unbounded line. -/
namespace Genesis.ExchangeLaws
open Genesis.DriftLaws
noncomputable section

def safe : ℕ → Frame → Frame → Bool
  | 0, _, _ => true
  | k+1, l, r => decide (l.1+5 ≤ r.1) && safe k (step l) (step r)

def cycleOK (m n k : ℕ) :=
  let l : Frame := (-1,m)
  let r : Frame := (4,n)
  let u := step^[k] l
  let v := step^[k] r
  valid m && valid n && decide (0 < k) && safe k l r &&
  u.2 == m && v.2 == n && decide (u.1 + 5 ≤ v.1)

set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
theorem cycles :
    cycleOK 185 141 9 = true ∧ cycleOK 86 160 171 = true ∧
    cycleOK 56 56 19 = true ∧ cycleOK 185 160 57 = true ∧ cycleOK 86 141 9 = true ∧
    (entry 185).speed = -19 ∧ (entry 141).speed = 19 ∧
    (entry 86).speed = -19 ∧ (entry 160).speed = -3 ∧ (entry 56).speed = -3 := by
  decide +kernel

theorem prefix_gap {k : ℕ} {l r : Frame} (h : safe k l r = true) {t : ℕ} (ht : t < k) :
    (step^[t] l).1 + 5 ≤ (step^[t] r).1 := by
  induction k generalizing l r t with
  | zero => omega
  | succ k ih =>
    simp only [safe, Bool.and_eq_true, decide_eq_true_eq] at h
    cases t with
    | zero => exact h.1
    | succ t =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
      exact ih h.2 (by omega)

theorem offset (f g : Frame) (h : f.2 = g.2) (t : ℕ) :
    (step^[t] f).2 = (step^[t] g).2 ∧
    (step^[t] f).1 - (step^[t] g).1 = f.1 - g.1 := by
  induction t with
  | zero => exact ⟨h,rfl⟩
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    simp only [step, ih.1, add_sub_add_right_eq_sub, ih.2, and_self]

theorem forever {m n k : ℕ} (h : cycleOK m n k = true) (t : ℕ) :
    (step^[t] (-1,m)).1 + 5 ≤ (step^[t] (4,n)).1 := by
  simp only [cycleOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨_,_⟩,hk⟩,hs⟩,hl⟩,hr⟩,hg⟩ := h
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases b : t < k
    · exact prefix_gap hs b
    have a := ih (t-k) (by omega)
    have l := (offset _ ((-1,m) : Frame) hl (t-k)).2
    have r := (offset _ ((4,n) : Frame) hr (t-k)).2
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega : k ≤ t)] at l r
    dsimp only at l r
    omega

theorem disjoint_rows {x y z : ℤ} (h : x + 5 ≤ y) (u : z ≤ x + 2) : z < y - 1 := by
  omega

theorem live_forever {a : ℝ} (h : a ∈ Set.Icc (49/100:ℝ) 1) (t : ℕ) :
    amplitude^[t] a ∈ Set.Icc (49/100:ℝ) 1 := by
  induction t with
  | zero => exact h
  | succ t ih => rw [Function.iterate_succ_apply']; exact trapped ih

/-- Lower envelope for aligned rows. The load multiplier can exceed the
signal multiplier on the first tick. -/
theorem lower {x l s d b : ℝ} (hl : 0 ≤ l) (hx : l ≤ x)
    (hd : 0 ≤ d) (hc : 0 ≤ s - (b + 1/2^20)*d)
    (h : (b + 1/2^20)*(16/11) ≤ (s - (b + 1/2^20)*d)*l^3) :
    b ≤ output s d x := by
  have z := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl hx 3) hc
  have nx : 0 ≤ x := hl.trans hx
  unfold output
  rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]
  linarith

def routeAmp (right : Bool) (a : ℝ) :=
  let x := if right then output 16 32 a else output 32 48 a
  let m : ℝ := if right then 16 else 8
  let f := output m m
  output 16 16 (output 16 16 (f (f (f x))))

theorem floor_six {a : ℝ} (ha : 88/100 ≤ a) (right : Bool) :
    49/100 ≤ routeAmp right a := by
  cases right <;> simp only [routeAmp, Bool.false_eq_true, if_false, if_true]
  · apply lower (l := 4969/10000) <;> try norm_num
    apply lower (l := 4478/10000) <;> try norm_num
    apply lower (l := 5283/10000) <;> try norm_num
    apply lower (l := 5884/10000) <;> try norm_num
    apply lower (l := 6382/10000) <;> try norm_num
    apply lower (l := 88/100) <;> first | exact ha | norm_num
  · apply lower (l := 807/1000) <;> try norm_num
    apply lower (l := 7259/10000) <;> try norm_num
    apply lower (l := 6222/10000) <;> try norm_num
    apply lower (l := 531/1000) <;> try norm_num
    apply lower (l := 4687/10000) <;> try norm_num
    apply lower (l := 88/100) <;> first | exact ha | norm_num

/-- Initial nibbles are negative-bit masks. Nibble zero is fully positive. -/
def seed (s : ℕ) (x : ℤ) : Q4 :=
  if x = -1 then L 6 else if x = 2 then L 15 else if x = 4 ∨ x = 5 then L 14
  else if x = 6 then L 0 else mask s x

def atOne (s : ℕ) (x : ℤ) (k : Fin 4) := tag (countRow (seed s) x k).1

def band (r : Bool) (t : ℕ) (x : ℤ) : Bool :=
  if r then decide (3 ≤ x ∧ x ≤ 7) else
  if t = 1 then decide (0 ≤ x ∧ x ≤ 1) else
  if t = 2 then decide (-1 ≤ x ∧ x ≤ 0) else
  if t = 3 then decide (-2 ≤ x ∧ x ≤ 1) else
  if t = 4 then decide (-1 ≤ x ∧ x ≤ 0) else
  decide (-2 ≤ x ∧ x ≤ 0)

/-- Discard the isolated sites at each stage. The two active bands are
separated by at least one empty site. -/
def path (s : ℕ) (r : Bool) : ℕ → ℤ → Q4
  | 0 => fun x => if band r 1 x && decide (x ≤ 4) then atOne s x else 0
  | t+1 => fun x k => if band r (t+2) x then tag (countRow (path s r t) x k).1 else 0

def firstOK (s : ℕ) (x : ℤ) (k : Fin 4) :=
  let z := countRow (seed s) x k
  if x = -2 ∨ x = 6 then true else
  if x = 0 ∨ x = 1 then z.1 == 0 || (z.1.natAbs == 4 && z.2 == 6)
  else if x = 3 ∨ x = 4 then z.1.natAbs == 2 && z.2 == 4
  else z.1 == 0

def checkRow (s q t : ℕ) (x : ℤ) (k : Fin 4) :=
  let u := countRow (path s false t) x k
  let v := countRow (path q true t) x k
  if band false (t+2) x then
    v.2 == 0 && (u.1 == 0 || (u.1.natAbs == u.2 && u.2 == (if t < 3 then 1 else 2)))
  else if x = 3 ∧ (t = 0 ∨ t = 2) then u.1 == 0 && v.1 == 0
  else if band true (t+2) x then
    u.2 == 0 && (v.1 == 0 || (v.1.natAbs == 2 && v.2 == 2))
  else if x = 2 ∧ (t = 0 ∨ t = 2) then true
  else if x = -3 ∧ t = 2 then true
  else u.1 == 0 && v.1 == 0

def cert (s q l r : ℕ) :=
  (List.range 14).all fun j =>
    let x := (j:ℤ)-4
    ([0,1,2,3] : List (Fin 4)).all fun k =>
      firstOK s x k && firstOK q x k &&
      (x != 4 || atOne s x k == atOne q x k) &&
      ((List.range 5).all fun t => checkRow s q t x k) &&
      path s false 5 x k == mask l (x+1) k && path q true 5 x k == mask r (x-4) k

set_option maxHeartbeats 20000000 in
theorem routes : cert 7 7 185 141 = true ∧ cert 153 153 86 160 = true ∧
    cert 112 112 56 56 = true ∧ cert 7 153 185 160 = true ∧
    cert 153 7 86 141 = true := by decide +kernel

end
end Genesis.ExchangeLaws
