import Genesis.Core.Substrate

-- Released under MIT + No Capture License (MITNC-1.1) as described in the file LICENSE.

/-! Six synchronized real registers. Existence of itineraries does not
supply a probability law, a robust decoder, or a finite-precision orbit. -/
noncomputable section
namespace Genesis.BranchesLaws
open Genesis.Core.Substrate Set

def pairs : List (Fin 6 × Fin 6) :=
  [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,1),(1,2),(1,3),(1,4),(1,5),
   (2,2),(2,3),(2,4),(2,5),(3,3),(3,4),(3,5),(4,4),(4,5),(5,5)]

def row : List (OneLawTerm 6) :=
  ((List.finRange 6).map fun i => ⟨.pos,4,[i]⟩) ++
  (pairs.map fun p => ⟨.neg,8,[p.1,p.2]⟩)

def net : OneLawHypergraph 6 := ⟨fun _ => row⟩
def τ : ℝ := 1/2^20
def f (x : ℝ) := shrinkTau τ ((24*x-168*x^2)/(16/11+24*|x|+168*x^2))
def tick := ol1Step (11/32) (1/2) τ net 0

theorem native : row.length = 27 ∧ (row.map OneLawTerm.factors).Nodup ∧
    (∀ e ∈ row, 1 ≤ e.mult ∧ e.mult ≤ 8 ∧ 1 ≤ e.factors.length ∧ e.factors.length ≤ 3) ∧
    ∀ i j : Fin 6, (i,j) ∈ pairs ↔ i ≤ j := by decide

theorem diagonal (x : ℝ) : tick (fun _ => x) = fun _ => f x := by
  funext i
  have s : net.signedSum (fun _ => x) i = 24*x-168*x^2 := by
    simp [OneLawHypergraph.signedSum,net,row,
      OneLawTerm.evalProd,TermSign.toReal,pairs,List.finRange_succ]
    ring
  have d : net.denomSum (fun _ => x) i = 24*|x|+168*x^2 := by
    simp [OneLawHypergraph.denomSum,net,row,
      OneLawTerm.evalProd,pairs,List.finRange_succ]
    ring
  unfold tick ol1Step ol1Target f
  rw [s,d,Pi.zero_apply,abs_zero,zero_add,add_zero]
  congr 1
  have h : 0 < 16/11+24*|x|+168*x^2 := by positivity
  have k : 0 < 1/2+11/32*(24*|x|+168*x^2) := by positivity
  exact (div_eq_div_iff k.ne' h.ne').mpr (by ring)

theorem trajectory (x : ℝ) (n : ℕ) :
    tick^[n] (fun _ => x) = fun _ => f^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih,diagonal,Function.iterate_succ_apply']

def I := Icc (0:ℝ) (1/7)
def J (b : Bool) := if b then Icc (9/100:ℝ) (1/7) else Icc (0:ℝ) (1/50)

theorem cont : Continuous f := by
  have e : shrinkTau τ = fun y => max 0 (y-τ) - max 0 (-y-τ) := by
    funext y
    have ht : 0 < τ := by unfold τ; positivity
    unfold shrinkTau
    split_ifs
    · rw [max_eq_right (by linarith : 0 ≤ y-τ),max_eq_left (by linarith : -y-τ ≤ 0)]; ring
    · rw [max_eq_left (by linarith : y-τ ≤ 0),max_eq_right (by linarith : 0 ≤ -y-τ)]; ring
    · rw [max_eq_left (by linarith : y-τ ≤ 0),max_eq_left (by linarith : -y-τ ≤ 0)]; ring
  unfold f
  rw [e]
  fun_prop (disch := intros; positivity)

theorem cover (b : Bool) (y : ℝ) (hy : y ∈ I) : ∃ x ∈ J b, f x = y := by
  cases b
  · apply intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1/50) cont.continuousOn
    exact ⟨le_trans (by norm_num [f,shrinkTau,τ]) hy.1,
      le_trans hy.2 (by norm_num [f,shrinkTau,τ])⟩
  · apply intermediate_value_Icc' (by norm_num : (9:ℝ)/100 ≤ 1/7) cont.continuousOn
    exact ⟨le_trans (by norm_num [f,shrinkTau,τ]) hy.1,
      le_trans hy.2 (by norm_num [f,shrinkTau,τ])⟩

theorem word (w : ℕ → Bool) (n : ℕ) (z : ℝ) (hz : z ∈ I) :
    ∃ x ∈ I, f^[n] x = z ∧ ∀ j < n, f^[j] x ∈ J (w j) := by
  induction n generalizing w with
  | zero => exact ⟨z,hz,rfl,by simp⟩
  | succ n ih =>
    obtain ⟨y,hy,t,r⟩ := ih (fun j => w (j+1))
    obtain ⟨x,hx,e⟩ := cover (w 0) y hy
    refine ⟨x,?_,by rw [Function.iterate_succ_apply,e,t],?_⟩
    · unfold J at hx
      split at hx <;> exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
    · rintro (_|j) hj
      · exact hx
      · rw [Function.iterate_succ_apply,e]
        exact r j (by omega)

theorem infinite (w : ℕ → Bool) :
    ∃ x ∈ I, ∀ j : ℕ, ∀ i : Fin 6, tick^[j] (fun _ => x) i ∈ J (w j) := by
  let t := fun n : ℕ => I ∩ ⋂ j < n, (f^[j]) ⁻¹' J (w j)
  have cl (n : ℕ) : IsClosed (t n) := by
    apply isClosed_Icc.inter
    refine isClosed_iInter fun j => isClosed_iInter fun _ => IsClosed.preimage (cont.iterate j) ?_
    unfold J
    split <;> exact isClosed_Icc
  have ne (n : ℕ) : (t n).Nonempty := by
    obtain ⟨x,hx,_,h⟩ := word w n 0 ⟨le_rfl,by norm_num⟩
    exact ⟨x,hx,mem_iInter.mpr fun j => mem_iInter.mpr fun hj => h j hj⟩
  have sub (i : ℕ) : t (i+1) ⊆ t i := fun x h =>
    ⟨h.1,mem_iInter.mpr fun j => mem_iInter.mpr fun hj =>
      mem_iInter.mp (mem_iInter.mp h.2 j) (by omega)⟩
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    t sub ne (isCompact_Icc.of_isClosed_subset (cl 0) inter_subset_left) cl
  refine ⟨x,(mem_iInter.mp hx 0).1,fun j i => ?_⟩
  rw [trajectory]
  exact mem_iInter.mp (mem_iInter.mp (mem_iInter.mp hx (j+1)).2 j) j.lt_succ_self


theorem gap {b c : Bool} {x y : ℝ} (h : b ≠ c) (hx : x ∈ J b) (hy : y ∈ J c) :
    7/100 ≤ |x-y| := by
  cases b <;> cases c <;> simp [J] at h hx hy
  all_goals linarith [le_abs_self (x-y),neg_le_abs (x-y)]

/-- A family indexed by 2^n words, separated at one coordinate
by time n-1. The n=0 case has just one word. -/
theorem separated (n : ℕ) :
    ∃ seed : (Fin n → Bool) → ℝ, (∀ w, seed w ∈ I) ∧
      ∀ w v, w ≠ v → ∃ t < n,
        7/100 ≤ |tick^[t] (fun _ => seed w) 0 - tick^[t] (fun _ => seed v) 0| := by
  let extend (w : Fin n → Bool) (t : ℕ) := if h : t < n then w ⟨t,h⟩ else false
  choose seed hi mem using fun w => infinite (extend w)
  refine ⟨seed,hi,fun w v ne => ?_⟩
  obtain ⟨i,di⟩ := Function.ne_iff.mp ne
  exact ⟨i.val,i.isLt,gap (by simpa [extend] using di) (mem w i.val 0) (mem v i.val 0)⟩

end Genesis.BranchesLaws
