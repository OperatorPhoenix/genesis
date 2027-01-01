import Genesis.CenterRepairLaws

-- Released under MIT + No Capture License (MITNC-1.1) as described in the file LICENSE.

/-! Mirrored tests on the rational reader grid. The free scalar
coefficient sequence uses half-lags: m represents the two shifts ±2m.
The force of the affine moment hypothesis is supplied as a cleared
finite convolution with the free energy symbol. -/
noncomputable section
namespace Genesis.ChosenEnergyLaws

def J (z : ℝ × ℝ) : ℝ × ℝ := (-z.2,z.1)
def dot (z w : ℝ × ℝ) := z.1*w.1+z.2*w.2
def coin (a b x y : ℝ) : ℝ × ℝ := (a*x-b*y,b*x+a*y)

theorem mirror (a b x y : ℝ) :
    coin a b (-y) x=J (coin a b x y) := by
  simp [coin,J]; constructor <;> ring

theorem parity (s : ℝ) (d r : ℝ × ℝ) :
    s • J (d+(-s) • J r) = s • J d + r ↔
      s^2*r.1=r.1 ∧ s^2*r.2=r.2 := by
  rw [Prod.ext_iff]
  simp [J]
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith

def v (f : ℝ) : ℝ × ℝ := (2+f,1-2*f)

def overlap (d : ℝ × ℝ) (ξ σ f : ℝ) :=
  σ*dot d (J (v f))+ξ*dot (J d) (v f)

theorem bonds (ξ σ f : ℝ) :
    overlap (9/5,12/5) ξ σ f-overlap (9/5,12/5) ξ σ (-f)=12*(σ-ξ)*f ∧
    overlap (4/5,-3/5) ξ σ f-overlap (4/5,-3/5) ξ σ (-f)=2*(σ-ξ)*f := by
  unfold overlap dot v J
  constructor <;> ring

def energy (m : ℕ) : ℝ := if m=0 then 41/50 else if m=1 then -9/100 else 0

theorem strip (g : ℕ → ℝ) (finite : ∃ N, ∀ n ≥ N, g n=0)
    (link : ∀ m ≥ 2, 6*g m+g (m+1)=0) : ∀ m ≥ 2, g m=0 := by
  obtain ⟨N,h⟩ := finite
  intro m hm
  have go (n : ℕ) : g (m+n)=0 → g m=0 := by
    induction n with
    | zero => exact id
    | succ n ih =>
      intro e
      apply ih
      rw [← Nat.add_assoc] at e
      linarith [link (m+n) (by omega)]
  exact go N (h _ (by omega))

theorem chosen (g : ℕ → ℝ) (finite : ∃ N, ∀ n ≥ N, g n=0)
    (signal : ℝ) (live : signal≠0)
    (matchLink : ∀ m ≥ 2, g m*(12*signal)+g (m+1)*(2*signal)=0)
    (D : ℕ → ℝ) (tail : ∃ N, ∀ n ≥ N, D n=0)
    (trace0 : 82*D 0-18*D 1=80*g 0)
    (traceStep : ∀ n, 82*D (n+1)-9*(D n+D (n+2))=80*g (n+1)) :
    ∃ c : ℝ, ∀ m, g m=c*energy m := by
  have h := strip g finite (by
    intro m hm
    apply mul_right_cancel₀ live
    linear_combination (matchLink m hm)/2)
  obtain ⟨N,z⟩ := tail
  have t (m : ℕ) (hm : 1 ≤ m) : D m=0 := by
    have go (n : ℕ) : D (m+n)=0 → D (m+n+1)=0 → D m=0 := by
      induction n with
      | zero => exact fun a _ => a
      | succ n ih =>
        intro a b
        change D (m+n+1)=0 at a
        change D (m+n+2)=0 at b
        apply ih _ a
        have k := traceStep (m+n)
        rw [a,b,h _ (by omega)] at k
        linarith
    exact go N (z _ (by omega)) (z _ (by omega))
  have d := traceStep 0
  norm_num at d
  rw [t 1 le_rfl,t 2 (by decide)] at d
  rw [t 1 le_rfl] at trace0
  refine ⟨5/4*D 0,fun m => ?_⟩
  unfold energy
  split
  next e => rw [e]; linarith
  next e =>
    split
    next f => rw [f]; linarith
    next f => rw [h m (by omega),mul_zero]

theorem arc :
    (4*(182/1000)*(708/1000)+4*(11/1000)*(708/1000)/(3/5*(16/25)*(18/100))+
      (8*(708/1000)+2*(22/7)*(5/8))/(2048*(11/1000)))/(314/100:ℝ)<48/100 := by
  norm_num

end Genesis.ChosenEnergyLaws
