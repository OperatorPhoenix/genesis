import Genesis.CurrentLaws

-- Released under MIT + No Capture License (MITNC-1.1) as described in the file LICENSE.

/-! Second-order obstruction for compact interactions. The ring acts
on the coefficient tensors. No spectral inversion or division by a
formal operator is needed. -/
noncomputable section
namespace Genesis.JetLaws
section operators
variable {R X : Type} [CommRing R] [AddCommGroup X] [Module R X]
variable (a b c x y z t : R)

theorem factor (p : x^2=a*(a-t)) (q : y^2=b*(b-t)) (r : z^2=c*(c-t)) :
    ((a-t)*b*c+a*y*z+x*(y*c+z*b))*((a-t)*b*c+a*y*z-x*(y*c+z*b)) =
      t^2*b*c*(a-b)*(a-c) := by
  linear_combination -(y*c+z*b)^2*p + (a^2*z^2-a*(a-t)*c^2)*q +
    (a^2*b*(b-t)-a*(a-t)*b^2)*r

theorem eliminate (p : x^2=a*(a-t)) (q : y^2=b*(b-t)) (r : z^2=c*(c-t))
    (u v w : X) (n : u+v+w=0) (e : a • u + b • v + c • w=0)
    (k : x • u + y • v + z • w=0) :
    (t^2*b*c*(a-b)*(a-c)) • u=0 := by
  have d : ((a-t)*b*c+a*y*z-x*(y*c+z*b)) • u=0 := by
    calc
      _ = (b*c+y*z) • (a • u + b • v + c • w) -
          (y*c+z*b) • (x • u + y • v + z • w) - (t*b*c) • (u+v+w) +
          ((y^2-b*(b-t))*c) • v + ((z^2-c*(c-t))*b) • w := by module
      _ = 0 := by simp [n,e,k,q,r]
  rw [← factor a b c x y z t p q r,mul_smul,d,smul_zero]

theorem cancel (u : X) (ht : Function.Injective (fun v : X => t • v))
    (hb : Function.Injective (fun v : X => b • v))
    (hc : Function.Injective (fun v : X => c • v))
    (h : (t^2*b*c*(a-b)*(a-c)) • u=0) : ((a-b)*(a-c)) • u=0 := by
  rw [mul_assoc (t^2*b*c),show t^2*b*c=t*(t*(b*c)) by ring,mul_smul,mul_smul,mul_smul,mul_smul] at h
  have l (g : R) (i : Function.Injective (fun v : X => g • v)) (v : X)
      (k : g • v=0) : v=0 := i (k.trans (smul_zero g).symm)
  exact l c hc _ (l b hb _ (l t ht _ (l t ht _ h)))
end operators

/-- One exposed stencil coefficient is enough. A tensor may extend
arbitrarily far parallel to score-zero translations. -/
theorem exposed {I X : Type} [AddCommGroup X] (score : I → ℤ) (read : I → X → ℝ)
    (sep : ∀ x, (∀ i, read i x=0) → x=0)
    (op : X → X) (zero : ∀ i, read i 0=0)
    (edge : ∀ x i, (∀ j, score i < score j → read j x=0) →
      ∃ k, read k (op x)= -9/100 * read i x)
    (x : X) (bound : BddAbove {n | ∃ i, score i=n ∧ read i x≠0})
    (h : op x=0) : x=0 := by
  apply sep
  intro i
  by_contra p
  have ne : {n | ∃ j, score j=n ∧ read j x≠0}.Nonempty := ⟨_,i,rfl,p⟩
  obtain ⟨j,r,q⟩ := Int.csSup_mem ne bound
  have m (k) (g : score j < score k) : read k x=0 := by
    by_contra v
    rw [r] at g
    exact g.not_ge (le_csSup bound ⟨k,rfl,v⟩)
  obtain ⟨k,l⟩ := edge x j m
  rw [h,zero] at l
  exact q (by linarith)

/-- A whole group with a common normalized denominator and zero
quadratic jet. Strip off the leading t. The remaining correction
is t² w. The equality is after clearing the denominator. -/
theorem ray {ι : Type} [Fintype ι] (u w : ι → ℝ) (b c : ℝ)
    (h : ∀ t : ℝ, ∑ i, ((1+b*t+c*t^2)*u i+t^2*w i)^2 =
      (1+b*t+c*t^2)^2 * ∑ i, (u i)^2) : w=0 := by
  have eq (t : ℝ) :
      (2*(1+b*t+c*t^2)*t^2) * (∑ i, u i*w i) + t^4 * (∑ i, w i^2)=0 := by
    have p := h t
    have f (i : ι) : ((1+b*t+c*t^2)*u i+t^2*w i)^2 =
        (1+b*t+c*t^2)^2*u i^2 + (2*(1+b*t+c*t^2)*t^2)*(u i*w i) + t^4*w i^2 := by ring
    simp only [f,Finset.sum_add_distrib,← Finset.mul_sum] at p
    linarith only [p]
  have q : (∑ i, u i*w i)=0 := by linarith only [eq 1,eq (-1),eq 2,eq (-2)]
  have p := eq 1
  rw [q] at p
  ext i
  have m : w i^2 ≤ ∑ j, w j^2 :=
    Finset.single_le_sum (f := fun j => w j^2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  simp only [Pi.zero_apply]
  nlinarith

abbrev Tensor := ℤ → ℤ → ℤ → ℝ

def strip (x : Tensor) := ∃ n : ℤ, ∀ i j k, n < j+k-2*i → x i j k=0

def stencil (a b c : ℝ) := 41/50*b-9/100*(a+c)

def H₁ (x : Tensor) : Tensor := fun i j k => stencil (x (i-2) j k) (x i j k) (x (i+2) j k)
def H₂ (x : Tensor) : Tensor := fun i j k => stencil (x i (j-2) k) (x i j k) (x i (j+2) k)
def H₃ (x : Tensor) : Tensor := fun i j k => stencil (x i j (k-2)) (x i j k) (x i j (k+2))

theorem max_entry {x : Tensor} (s : strip x) (n : x≠0) :
    ∃ i j k, x i j k≠0 ∧ ∀ a b c, j+k-2*i < b+c-2*a → x a b c=0 := by
  let S : Set ℤ := {t | ∃ i j k, j+k-2*i=t ∧ x i j k≠0}
  obtain ⟨N,h⟩ := s
  have bound : BddAbove S := by
    refine ⟨N,?_⟩
    rintro _ ⟨i,j,k,rfl,m⟩
    exact le_of_not_gt fun q => m (h i j k q)
  have ne : S.Nonempty := by
    by_contra e
    apply n
    ext i j k
    by_contra p
    exact e ⟨_,i,j,k,rfl,p⟩
  obtain ⟨i,j,k,r,p⟩ := Int.csSup_mem ne bound
  refine ⟨i,j,k,p,?_⟩
  intro a b c g
  by_contra v
  rw [r] at g
  exact g.not_ge (le_csSup bound ⟨a,b,c,rfl,v⟩)
theorem second (x : Tensor) (s : strip x) (e : H₂ x=0) : x=0 := by
  by_contra n
  obtain ⟨i,j,k,p,h⟩ := max_entry s n
  have a := congrArg (fun z : Tensor => z i (j+2) k) e
  simp only [H₂,stencil,Pi.zero_apply,add_sub_cancel_right] at a
  repeat rw [h _ _ _ (by omega)] at a
  rw [h i (j+2+2) k (by omega)] at a
  exact p (by linarith)

theorem third (x : Tensor) (s : strip x) (e : H₃ x=0) : x=0 := by
  by_contra n
  obtain ⟨i,j,k,p,h⟩ := max_entry s n
  have a := congrArg (fun z : Tensor => z i j (k+2)) e
  simp only [H₃,stencil,Pi.zero_apply,add_sub_cancel_right] at a
  repeat rw [h _ _ _ (by omega)] at a
  rw [h i j (k+2+2) (by omega)] at a
  exact p (by linarith)

theorem first_second (x : Tensor) (s : strip x) (e : H₁ x-H₂ x=0) : x=0 := by
  by_contra n
  obtain ⟨i,j,k,p,h⟩ := max_entry s n
  have a := congrArg (fun z : Tensor => z (i-2) j k) e
  simp only [Pi.sub_apply,H₁,H₂,stencil,Pi.zero_apply,sub_add_cancel] at a
  repeat rw [h _ _ _ (by omega)] at a
  rw [h (i-2) (j-2) k (by omega),h (i-2) (j+2) k (by omega)] at a
  exact p (by linarith)

theorem first_third (x : Tensor) (s : strip x) (e : H₁ x-H₃ x=0) : x=0 := by
  by_contra n
  obtain ⟨i,j,k,p,h⟩ := max_entry s n
  have a := congrArg (fun z : Tensor => z (i-2) j k) e
  simp only [Pi.sub_apply,H₁,H₃,stencil,Pi.zero_apply,sub_add_cancel] at a
  repeat rw [h _ _ _ (by omega)] at a
  rw [h (i-2) j (k-2) (by omega),h (i-2) j (k+2) (by omega)] at a
  exact p (by linarith)


theorem tower (x : Tensor) (s : strip x)
    (e : H₂ (H₃ (H₁ (H₁ x-H₃ x)-H₂ (H₁ x-H₃ x)))=0) : x=0 := by
  have diff (z : Tensor) (sz : strip z) : strip (H₁ z-H₂ z) ∧ strip (H₁ z-H₃ z) := by
    obtain ⟨n,h⟩ := sz
    constructor <;> refine ⟨n+4,?_⟩ <;> intro i j k g <;>
      simp only [Pi.sub_apply,H₁,H₂,H₃,stencil] <;>
      repeat rw [h _ _ _ (by omega)]
    all_goals ring
  have move (z : Tensor) (sz : strip z) : strip (H₃ z) := by
    obtain ⟨n,h⟩ := sz
    refine ⟨n+2,?_⟩
    intro i j k g
    unfold H₃ stencil
    repeat rw [h _ _ _ (by omega)]
    ring
  have p := (diff x s).2
  have q := (diff _ p).1
  exact first_third x s (first_second _ p (third _ q (second _ (move _ q) e)))

end Genesis.JetLaws
