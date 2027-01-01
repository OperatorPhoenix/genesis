import Genesis.DriftLaws

-- Released under MIT + No Capture License (MITNC-1.1) as described in the file LICENSE.

/-! Conditional two-in/two-out balance on all moving labels of trial 44176.
The twelve indices in order are original cycle numbers
1,2,3,4,5,9,10,11,13,15,16,19. Reflection permutes them by
(0 6)(1 8)(2 9)(3 7)(4 10)(5 11). There are no extinction equations.
Only the integer mask representation is reused from trial 19424. -/
namespace Genesis.SurvivorLaws
open Genesis.DriftLaws
noncomputable section

theorem survivor_kernel (w : Fin 12 → ℝ) :
    (w 0 + w 1 = w 0 + w 8 ∧
     w 0 + w 11 = w 0 + w 5 ∧
     w 0 + w 9 = w 0 + w 2 ∧
     w 7 + w 4 = w 7 + w 10 ∧
     w 2 + w 0 = w 9 + w 2 ∧
     w 3 + w 1 = w 7 + w 3 ∧
     w 2 + w 0 = w 9 + w 10 ∧
     w 6 + w 11 = w 0 + w 6 ∧
     w 5 + w 1 = w 11 + w 5 ∧
     w 8 + w 1 = w 1 + w 8 ∧
     w 6 + w 8 = w 6 + w 1 ∧
     w 6 + w 5 = w 6 + w 11 ∧
     w 6 + w 2 = w 6 + w 9 ∧
     w 3 + w 10 = w 3 + w 4 ∧
     w 9 + w 6 = w 2 + w 9 ∧
     w 7 + w 8 = w 3 + w 7 ∧
     w 9 + w 6 = w 2 + w 4 ∧
     w 0 + w 5 = w 6 + w 0 ∧
     w 11 + w 8 = w 5 + w 11 ∧
     w 1 + w 8 = w 8 + w 1) ↔
    ∀ i, w i = w 0 := by
  constructor
  · rintro ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19⟩ i
    fin_cases i
    · change w 0 = w 0
      rfl
    · change w 1 = w 0
      linarith
    · change w 2 = w 0
      linarith
    · change w 3 = w 0
      linarith
    · change w 4 = w 0
      linarith
    · change w 5 = w 0
      linarith
    · change w 6 = w 0
      linarith
    · change w 7 = w 0
      linarith
    · change w 8 = w 0
      linarith
    · change w 9 = w 0
      linarith
    · change w 10 = w 0
      linarith
    · change w 11 = w 0
      linarith
  · intro h
    simp only [h, and_self]

theorem odd_kernel (w : Fin 12 → ℝ) (constant : ∀ i, w i = w 0)
    (odd : w 8 = -w 1) (i : Fin 12) : w i = 0 := by
  linarith [constant i, constant 1, constant 8]

theorem reversal (p : Fin 12 → ℝ) (h : p 0 + p 1 = p 0 + p 8) :
    p 1 = p 8 := add_left_cancel h

/-- Independent four-channel wiring of seed 227. -/
def products (u v : Q4) (outer : Bool) : Fin 4 → ℤ × ℤ :=
  if outer then
    ![(u 0*u 2*v 3,-u 0*u 1*v 1),(-u 1*u 2*v 3,u 0*u 0*v 1),
      (u 1*u 2*v 1,-u 0*u 0*v 3),(u 2*u 2*v 3,-u 1*u 2*v 1)]
  else
    ![(u 3*v 1*v 2,u 1*u 2*v 2),(-u 3*v 0*v 1,-u 1*u 2*v 0),
      (u 2*u 3*v 2,u 1*v 1*v 2),(u 3*v 1*v 1,u 1*u 2*v 1)]

def rule (s : ℕ) : ℕ × ℤ :=
  if s = 125 then (25,-1) else if s = 25 then (8,-1) else
  if s = 8 then (41,-1) else if s = 41 then (126,1) else
  if s = 126 then (125,1) else if s = 9 then (9,-1) else (144,1)

def move (f : Frame) : Frame := (f.1+(rule f.2).2,(rule f.2).1)

theorem slow_phase :
    move^[39] (0,125) = (-9,126) ∧ move^[5] (0,125) = (-1,125) ∧
    rule 9 = (9,-1) ∧ rule 144 = (144,1) ∧ 9*16 = (144:ℕ) := by
  decide +kernel

theorem counts :
    [125,25,8,41,126,9,144].all (fun s =>
      [true,false].all fun o => [true,false].all fun d =>
        ([0,1,2,3] : List (Fin 4)).all fun i =>
          let z := if d then products (L s) (R s) o i else products (R s) (L s) o i
          load z == 2 && signal z == 2 * mask (rule s).1 (position o d - (rule s).2) i) = true := by
  decide +kernel

end
end Genesis.SurvivorLaws
