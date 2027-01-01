import Genesis.GrainLaws
import Genesis.NormalizedLaws

-- Released under MIT + No Capture License (MITNC-1.1) as described in the file LICENSE.

/-! An activity condition for the two-bank walk. All bounds are imposed
along the measured trajectory. The theorem does not assume that an
arbitrary initial state enters the paired regime. -/
noncomputable section
namespace Genesis.WedgeLaws

def update (u k s : ℝ) := max 0 ((s+16*k)/(16/11+s+32*u^2)-1/2^20)

theorem barrier (H r u k s : ℝ) (a : 1/3 ≤ H) (b : H ≤ 1)
    (p : 1/10 ≤ r) (q : r ≤ 3/20) (l : 1199/1000*r ≤ u)
    (v : k ≤ r^2) (m : 0 ≤ s) (n : s ≤ 2*H) :
    update u k s ≤ H-1/300 := by
  have d : 0 < 16/11+s+32*u^2 := by positivity
  apply max_le (by linarith)
  apply le_trans (sub_le_self _ (by norm_num))
  apply (div_le_iff₀ d).mpr
  have w : 0 ≤ u-1199/1000*r := by linarith
  have t : (1199/1000*r)^2 ≤ u^2 := by nlinarith
  have first : 2*H+16*r^2 ≤ (H-1/300)*(16/11+2*H+32*u^2) := by
    have f := mul_nonneg (sub_nonneg.mpr a) (sq_nonneg u)
    nlinarith only [a,f,t,sq_nonneg (H-1/3),show r^2≤(3/20:ℝ)^2 by nlinarith]
  nlinarith only [first,v,mul_nonneg (sub_nonneg.mpr n) (show 0 ≤ 1+1/300-H by linarith)]

def cap (n : ℕ) := max (33/100:ℝ) (1-n/300)
theorem eventual {I : Type} (h u r k s : ℕ → I → ℝ)
    (init : ∀ i, h 0 i ≤ 1)
    (bounds : ∀ n i, 1/10 ≤ r n i ∧ r n i ≤ 3/20 ∧
      1199/1000*r n i ≤ u n i ∧ k n i ≤ r n i^2 ∧ 0 ≤ s n i)
    (neighbors : ∀ n H, (∀ i, h n i ≤ H) → ∀ i, s n i ≤ 2*H)
    (tick : ∀ n i, h (n+1) i = update (u n i) (k n i) (s n i))
    (n : ℕ) (t : 201 ≤ n) (i : I) : 0 ≤ h n i ∧ h n i ≤ 33/100 := by
  have f (j : ℕ) : ∀ a, h j a ≤ cap j := by
    induction j with
    | zero => simpa [cap,show (33:ℝ)/100 ≤ 1 by norm_num] using init
    | succ j ih =>
      intro a
      let H := max (1/3:ℝ) (1-j/300)
      have m : cap j ≤ H := max_le_max (by norm_num) le_rfl
      have l : H ≤ 1 := max_le (by norm_num) (sub_le_self _ (by positivity))
      have v := neighbors j H (fun b => (ih b).trans m) a
      obtain ⟨p,q,d,b,c⟩ := bounds j a
      rw [tick]
      apply le_trans (barrier H _ _ _ _ (le_max_left _ _) l p q d b c v)
      unfold H cap
      rw [Nat.cast_succ]
      rcases le_total (1/3:ℝ) (1-j/300) with a|a
      · rw [max_eq_right a]
        exact le_trans (by linarith : _ ≤ 1-((j:ℝ)+1)/300) (le_max_right _ _)
      · rw [max_eq_left a]
        exact le_trans (by norm_num : (1:ℝ)/3-1/300 ≤ 33/100) (le_max_left _ _)
  have a := f n i
  have g : (201:ℝ) ≤ n := by exact_mod_cast t
  unfold cap at a
  rw [max_eq_left (by linarith : (1:ℝ)-n/300 ≤ 33/100)] at a
  refine ⟨?_,a⟩
  obtain _|n := n
  · omega
  rw [tick]
  exact le_max_left _ _

def coin (h a b : ℝ) := ((1-h^2)*a-2*h*b)/(5*(1+h^2))

theorem lower (h a b : ℝ) (p : 0 ≤ h) (q : h ≤ 33/100) (u : 3 ≤ |a|) (v : |b| ≤ 4) :
    1/200 ≤ |coin h a b| := by
  have t : 0 < 5*(1+h^2) := by positivity
  unfold coin
  rw [abs_div,abs_of_pos t]
  apply (le_div_iff₀ t).mpr
  have hh : h^2 ≤ (33/100:ℝ)^2 := by nlinarith
  have m : 0 ≤ 1-h^2 := by linarith
  have l := abs_sub_abs_le_abs_sub ((1-h^2)*a) (2*h*b)
  rw [abs_mul,abs_mul,abs_of_nonneg m,abs_of_nonneg (by positivity : 0 ≤ 2*h)] at l
  linarith only [l,mul_le_mul_of_nonneg_left u m,mul_le_mul_of_nonneg_left v p,q,hh]

def good (x : ℝ) := 1/200 ≤ |x| ∧ |x| ≤ 99999/100000

theorem turned (h a b : ℝ) (p : 0 ≤ h) (q : h ≤ 33/100)
    (u : (|a|=3 ∧ |b|=4) ∨ (|a|=4 ∧ |b|=3)) :
    coin h a b ^2 + coin h b (-a)^2 = 1 ∧ good (coin h a b) ∧ good (coin h b (-a)) := by
  have e : a^2+b^2=25 := by
    rw [← sq_abs a,← sq_abs b]
    rcases u with u|u <;> rw [u.1,u.2] <;> norm_num
  have f : coin h a b ^2 + coin h b (-a)^2 = 1 := by
    unfold coin
    have t : 0 < 1+h^2 := by positivity
    field_simp
    linear_combination (1+h^2)^2*e
  have x := lower h a b p q (by rcases u with u|u <;> linarith) (by rcases u with u|u <;> linarith)
  have y := lower h b (-a) p q (by rcases u with u|u <;> linarith)
    (by rw [abs_neg]; rcases u with u|u <;> linarith)
  refine ⟨f,⟨x,?_⟩,y,?_⟩ <;> nlinarith [sq_abs (coin h a b),sq_abs (coin h b (-a))]

open Genesis.ReferenceLaws Genesis.SourceLaws Genesis.GrainLaws

/-- A forward row and the matching inverse column. The diagonal must
not vanish and must be separated from unit modulus. -/
def Test (x y : ℝ) (w : Pair) :=
  (y=0 → w.1=0 → x=0 ∧ w=0) ∧
  (w.1=0 → |y| ≤ 99999/100000*|w.2|)

theorem diagonal (x y a b c d : ℝ) (w : Pair)
    (p : w.1=a*x+b*y) (q : w.2=c*x+d*y) (v : y=b*w.1+d*w.2)
    (ha : good a) (hd : good d) : Test x y w := by
  constructor
  · intro u l
    have m : x=0 := (mul_eq_zero.mp (show a*x=0 by rw [u] at p; linarith)).resolve_left
      (abs_pos.mp (by linarith [ha.1]))
    exact ⟨m,Prod.ext l (by rw [m,u] at q; simpa using q)⟩
  · intro u
    rw [v,u,mul_zero,zero_add,abs_mul]
    exact mul_le_mul_of_nonneg_right hd.2 (abs_nonneg _)

theorem rotate_coin (x y a b : ℝ) (e : a^2+b^2=1) (g : good a) :
    Test x y (rotate a b (x,y)) ∧ Test y x ((rotate a b (x,y)).2,(rotate a b (x,y)).1) := by
  constructor
  · apply diagonal x y a (-b) b a _ _ _ _ g g <;> simp [rotate] <;>
      solve | ring | linear_combination -y*e
  · apply diagonal y x a b (-b) a _ _ _ _ g g <;> simp [rotate] <;>
      solve | ring | linear_combination -x*e

def Rows (z : ℕ → State) :=
  ∀ t j, Test (z t (j-1)).1 (z t (j+1)).2 (z (t+1) j)

variable (z : ℕ → State) (e : Rows z)
include e
theorem tip (t : ℕ) (r : ℤ) (h : Wall z t r) : (z t r).1=0 := by
  have m := (e t (r+1)).1
  rw [add_sub_cancel_right,h t le_rfl _ (by omega),h (t+1) (by omega) _ (by omega)] at m
  exact (m rfl rfl).1

theorem retreat (t : ℕ) (r : ℤ) (h : Wall z t r) :
    Wall z (t+1) (r-1) ∧ |(z t r).2| ≤ 99999/100000*|(z (t+1) (r-1)).2| := by
  have b : Wall z (t+1) (r-1) := by
    intro n hn i hi
    by_cases k : r < i
    · exact h n (by omega) i k
    obtain _|n := n
    · omega
    have f : i=r := by omega
    subst i
    have m := tip z e (n+1) r (fun m p => h m (by omega))
    exact ((e n r).1 (by rw [h n (by omega) _ (by omega)]; rfl) m).2
  have q := (e t (r-1)).2 (tip z e _ _ b)
  exact ⟨b,by simpa only [sub_add_cancel] using q⟩

theorem edge_zero (M : ℝ) (u : ∀ n i, |(z n i).2| ≤ M)
    (t : ℕ) (r : ℤ) (h : Wall z t r) : z t r=0 := by
  let S : Set ℝ := {v | ∃ n j, Wall z n j ∧ v=|(z n j).2|}
  have ne : S.Nonempty := ⟨_,t,r,h,rfl⟩
  have m : BddAbove S := by
    refine ⟨M,?_⟩
    rintro _ ⟨n,j,_,rfl⟩
    exact u _ _
  have b : sSup S ≤ 99999/100000*sSup S := by
    apply csSup_le ne
    rintro _ ⟨n,j,p,rfl⟩
    obtain ⟨a,d⟩ := retreat z e n j p
    exact d.trans (mul_le_mul_of_nonneg_left (le_csSup m ⟨_,_,a,rfl⟩) (by norm_num))
  have k : |(z t r).2| ≤ sSup S := le_csSup m ⟨t,r,h,rfl⟩
  exact Prod.ext (tip z e t r h) (abs_nonpos_iff.mp (by linarith))

theorem beyond (M : ℝ) (u : ∀ n i, |(z n i).2| ≤ M)
    (t : ℕ) (r : ℤ) (h : Wall z t r) (j : ℤ) : z t j=0 := by
  have b (k : ℕ) : Wall z t (r-k) := by
    induction k with
    | zero => simpa using h
    | succ k ih =>
      intro n hn i p
      by_cases v : i > r-k
      · exact ih n hn i v
      have d : i=r-k := by omega
      subst i
      exact edge_zero z e M u n _ (fun a m => ih a (by omega))
  exact b (r-j+1).toNat t le_rfl j (by omega)

omit e
def reflected (v : ℕ → State) (n : ℕ) (i : ℤ) : Pair := ((v n (-i)).2,(v n (-i)).1)

theorem no_strip (rgt : Rows z) (lft : Rows (reflected z))
    (M : ℝ) (u : ∀ n i, |(z n i).2| ≤ M ∧ |(z n i).1| ≤ M)
    (t : ℕ) (r : ℤ) (h : Wall z t r ∨ ∀ n, t ≤ n → ∀ i, i < r → z n i=0) :
    z t=0 := by
  ext1 j
  rcases h with h|h
  · exact beyond z rgt M (fun n i => (u n i).1) t r h j
  have m : Wall (reflected z) t (-r) := by
    intro n p i v
    simp [reflected,h n p (-i) (by omega)]
  have q := beyond _ lft M (fun n i => (u n (-i)).2) t _ m (-j)
  simp [reflected,Prod.mk_eq_zero] at q
  exact Prod.ext q.2 q.1

/-- The row coefficients may depend on every site and tick. Orthogonality
is supplied by the inverse equations, with no orientation restriction. -/
theorem banks (law : ∀ t j, ∃ a b c d : ℝ, good a ∧ good d ∧
    let x := (z t (j-1)).1
    let y := (z t (j+1)).2
    let w := z (t+1) j
    w.1=a*x+b*y ∧ w.2=c*x+d*y ∧ x=a*w.1+c*w.2 ∧ y=b*w.1+d*w.2) :
    Rows z ∧ Rows (reflected z) := by
  constructor
  · intro t j
    obtain ⟨a,b,c,d,p,q,A,B,_,D⟩ := law t j
    exact diagonal _ _ a b c d _ A B D p q
  · intro t j
    obtain ⟨a,b,c,d,p,q,A,B,C,_⟩ := law t (-j)
    simp only [reflected,show -(j-1)= -j+1 by omega,show -(j+1)= -j-1 by omega]
    apply diagonal _ _ d c b a _ _ _ _ q p
    · dsimp only at B ⊢; linarith
    · dsimp only at A ⊢; linarith
    · dsimp only at C ⊢; linarith

theorem translated (rgt : Rows z) (lft : Rows (reflected z))
    (M : ℝ) (u : ∀ n i, |(z n i).2| ≤ M ∧ |(z n i).1| ≤ M)
    (p : ℕ) (hp : 0 < p) (d R : ℤ)
    (finite : ∀ t < p, ∀ i, R < |i| → z t i=0)
    (repeatStep : ∀ n i, z (n+p) (i+d)=z n i) : z 0=0 := by
  have cut (n : ℕ) : ∀ i, (d ≤ 0 ∧ R < i) ∨ (0 ≤ d ∧ i < -R) → z n i=0 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro i a
      by_cases b : n < p
      · apply finite n b
        rw [lt_abs]
        omega
      have v := repeatStep (n-p) (i-d)
      rw [Nat.sub_add_cancel (by omega),sub_add_cancel] at v
      rw [v]
      exact ih (n-p) (by omega) _ (by omega)
  rcases le_total d 0 with a|a
  · exact no_strip z rgt lft M u 0 R (Or.inl fun n _ i b => cut n i (.inl ⟨a,b⟩))
  · exact no_strip z rgt lft M u 0 (-R) (Or.inr fun n _ i b => cut n i (.inr ⟨a,b⟩))

end Genesis.WedgeLaws
