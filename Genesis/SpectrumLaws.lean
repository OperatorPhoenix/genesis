import Genesis.PlaneLaws

-- Released under MIT + No Capture License (MITNC-1.1) as described in the file LICENSE.

/-! Finite defects relative to the ordinary product vacuum on the sign
shell. Cardinalities count defect sites at the full-generation strobe. -/
namespace Genesis.SpectrumLaws
open Genesis.FabricLaws Genesis.PlaneLaws
noncomputable section

def value (p l a x b : Bool) : ℕ :=
  let row := if p then [2,0,1,1,1,0,1,1,2,2,2,1,1,2,2,1]
             else [2,1,0,0,2,2,2,1,1,1,0,1,2,1,1,2]
  row[8*l.toNat + 4*a.toNat + 2*x.toNat + b.toNat]?.getD 0

theorem potential (p l a x b r : Bool) :
    value (!p) a x b r ≤ value p l a x b + (localBit p l a x b r).toNat := by
  revert p l a x b r
  decide +kernel

theorem ignite (p : Bool) :
    value (!p) false false false true ≤ (localBit p false false false false true).toNat ∧
    value p false false false false = 2 := by cases p <;> decide +kernel

def cost (f : Field) (i : ℤ) :=
  value (decide (i%2=1)) (f (i-2)) (f (i-1)) (f i) (f (i+1))

theorem slide (f : Field) (i : ℤ) : cost f (i+1) ≤ cost f i + (F f i).toNat := by
  unfold cost F
  rw [show decide ((i+1)%2=1) = (!decide (i%2=1)) by
        apply Bool.eq_iff_iff.mpr; simp; omega,
      show i+1-2=i-1 by omega,show i+1-1=i by omega,show i+1+1=i+2 by omega]
  exact potential _ _ _ _ _ _

def finiteLine (f : Field) := ∃ lo hi : ℤ, ∀ i, f i = true → lo ≤ i ∧ i ≤ hi

theorem escapes (f : Field) (hf : finiteLine f) (live : ∃ i, f i = true) (q : ℤ) :
    ∃ j, F f j = true ∧ j ≠ q := by
  obtain ⟨lo,hi,h⟩ := hf
  obtain ⟨z,hz,first⟩ := Int.exists_least_of_bdd
    (P:=fun i => f i = true) ⟨lo,fun i a => (h i a).1⟩ live
  have off (j : ℤ) (hj : j < z) : f j = false := by
    apply Bool.eq_false_iff.mpr; intro p; have := first j p; omega
  by_contra! bad
  have pay (i : ℤ) :
      (if q < i then 1 else 0 : ℕ) + (F f i).toNat ≤ (if q < i+1 then 1 else 0) := by
    cases e : F f i
    · simp only [Bool.toNat_false]; split_ifs <;> omega
    · have := bad i e
      simp only [Bool.toNat_true]; split_ifs <;> omega
  have charge (i : ℤ) (p : z-1 ≤ i) :
      cost f i ≤ (if q < i then 1 else 0 : ℕ) := by
    induction i, p using Int.leInduction with
    | base =>
      have init : cost f (z-1) ≤ (F f (z-2)).toNat := by
        unfold cost F
        rw [show decide ((z-1)%2=1) = (!decide ((z-2)%2=1)) by
              apply Bool.eq_iff_iff.mpr; simp; omega,
          off _ (by omega),off _ (by omega),off _ (by omega),show z-1+1=z by omega,hz,
          off _ (by omega),off _ (by omega),off _ (by omega),off _ (by omega),
          show z-2+2=z by omega,hz]
        exact (ignite _).1
      have := pay (z-2)
      rw [show z-2+1=z-1 by omega] at this
      omega
    | succ i hi ih =>
      have := slide f i
      have := pay i
      omega
  have dark (j : ℤ) (hj : hi < j) : f j = false := by
    apply Bool.eq_false_iff.mpr; intro p; have := h j p; omega
  have := h z hz
  have e := charge (hi+3) (by omega)
  unfold cost at e
  rw [dark _ (by omega),dark _ (by omega),dark _ (by omega),dark _ (by omega),
      (ignite _).2] at e
  split at e <;> omega

theorem line_two (f : Field) (hf : finiteLine f) (live : ∃ i, f i = true) :
    ∃ i j, i ≠ j ∧ F f i = true ∧ F f j = true := by
  obtain ⟨x,hx,_⟩ := escapes f hf live 0
  obtain ⟨y,hy,h⟩ := escapes f hf live x
  exact ⟨x,y,h.symm,hx,hy⟩

def finitePlane (u : Plane) :=
  ∃ lo hi : ℤ, ∀ i j, u i j = true → lo ≤ i ∧ i ≤ hi ∧ lo ≤ j ∧ j ≤ hi

theorem row_live (u : Plane) (h : finitePlane u) (j : ℤ) (p : ∃ i, u i j = true) :
    ∃ x y, x ≠ y ∧ across u x j = true ∧ across u y j = true := by
  obtain ⟨lo,hi,q⟩ := h
  exact line_two (fun i => u i j) ⟨lo,hi,fun i a => ⟨(q i j a).1,(q i j a).2.1⟩⟩ p

theorem preimage (f : Field) (j : ℤ) (h : F f j = true) : ∃ i, f i = true := by
  by_contra! q
  have b : f = empty := by funext i; exact Bool.eq_false_iff.mpr (q i)
  rw [b,vacuum] at h
  contradiction

theorem col_live (u : Plane) (h : finitePlane u) (i : ℤ)
    (p : ∃ j, across u i j = true) :
    ∃ x y, x ≠ y ∧ step u i x = true ∧ step u i y = true := by
  obtain ⟨lo,hi,q⟩ := h
  refine line_two (across u i) ⟨lo,hi,?_⟩ p
  intro j a
  obtain ⟨k,b⟩ := preimage (fun x => u x j) i a
  exact (q k j b).2.2

def records (s : Finset (ℤ × ℤ)) (z : Plane) := ∀ x y, (x,y) ∈ s ↔ z x y = true

theorem exclude (u : Plane) (h : finitePlane u) (p : ∃ i j, u i j = true)
    (s : Finset (ℤ × ℤ)) (cert : records s (step u)) : s.card = 4 ∨ 6 ≤ s.card := by
  obtain ⟨i,j,l⟩ := p
  obtain ⟨x,y,xy,hx,hy⟩ := row_live u h j ⟨i,l⟩
  obtain ⟨a,b,ab,ha,hb⟩ := col_live u h x ⟨j,hx⟩
  obtain ⟨c,d,cd,hc,hd⟩ := col_live u h y ⟨j,hy⟩
  by_cases third : ∃ z k, across u z k = true ∧ z ≠ x ∧ z ≠ y
  · obtain ⟨z,k,hz,zx,zy⟩ := third
    obtain ⟨e,f,ef,he,hf⟩ := col_live u h z ⟨k,hz⟩
    have sub : ({(x,a),(x,b),(y,c),(y,d),(z,e),(z,f)} : Finset _) ⊆ s := by
      simp [Finset.insert_subset_iff,cert _ _,ha,hb,hc,hd,he,hf]
    right
    simpa [Finset.card_insert_of_notMem,xy,zx.symm,zy.symm,ab,cd,ef] using Finset.card_le_card sub
  push Not at third
  have same : across u x = across u y := by
    funext k
    by_cases g : ∃ z, u z k = true
    · obtain ⟨v,w,vw,hv,hw⟩ := row_live u h k g
      have t := third v k hv
      have r := third w k hw
      rcases (show (x=v ∧ y=w) ∨ (x=w ∧ y=v) by omega) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
        simp [hv,hw]
    · have b : (fun z => u z k) = empty := by
        funext z; exact Bool.eq_false_iff.mpr fun a => g ⟨z,a⟩
      simp only [across,b,vacuum,empty]
  let t := s.image Prod.snd
  have equal : s = ({x,y} : Finset ℤ) ×ˢ t := by
    ext ⟨r,k⟩
    rw [Finset.mem_product]
    constructor
    · intro b
      obtain ⟨j,hj⟩ := preimage (across u r) k ((cert r k).mp b)
      exact ⟨by simp; have := third r j hj; omega, Finset.mem_image.mpr ⟨(r,k),b,rfl⟩⟩
    · rintro ⟨z,g⟩
      obtain ⟨⟨w,j⟩,e,rfl⟩ := Finset.mem_image.mp g
      obtain ⟨m,hm⟩ := preimage (across u w) j ((cert w j).mp e)
      have q := (cert w j).mp e
      apply (cert _ _).mpr
      simp at z
      have : w = x ∨ w = y := by have := third w m hm; omega
      rcases z with rfl | rfl <;> rcases this with rfl | rfl <;>
        simp only [step,along,same] at q ⊢ <;> exact q
  have bound : 2 ≤ t.card := by
    have sub : ({a,b} : Finset ℤ) ⊆ t := by
      have a1 : a ∈ t := Finset.mem_image.mpr ⟨(x,a),(cert _ _).mpr ha,rfl⟩
      have b1 : b ∈ t := Finset.mem_image.mpr ⟨(x,b),(cert _ _).mpr hb,rfl⟩
      simp [Finset.insert_subset_iff,a1,b1]
    simpa [ab] using Finset.card_le_card sub
  have v := congrArg Finset.card equal
  rw [Finset.card_product,show ({x,y} : Finset ℤ).card = 2 by simp [xy]] at v
  omega

/-- A width m block of height two. For odd sizes remove its lower left
corner and add two neighboring cells on top at the left end. -/
def block (m d : ℤ) : Plane := fun i j => decide (
  (j=0 ∧ d ≤ i ∧ i < m) ∨ (j=1 ∧ 0 ≤ i ∧ i < m) ∨ (j=2 ∧ 0 ≤ i ∧ i < 2*d))

def sites (m d : ℤ) : Finset (ℤ × ℤ) :=
  ((Finset.Ico d m ×ˢ {0}) ∪ (Finset.Ico 0 m ×ˢ {1})) ∪ (Finset.Ico 0 (2*d) ×ˢ {2})

theorem site_card {m d : ℤ} (hd : 0 ≤ d) (hm : 2+d ≤ m) :
    (sites m d).card = (2*m+d).toNat := by
  unfold sites
  rw [Finset.card_union_of_disjoint,Finset.card_union_of_disjoint]
  · simp only [Finset.card_product,Int.card_Ico,Finset.card_singleton,mul_one]
    omega
  all_goals
    rw [Finset.disjoint_left]
    simp only [Finset.mem_union,Finset.mem_product,Finset.mem_singleton]
    rintro ⟨i,j⟩
    dsimp
    omega

theorem moves {m d : ℤ} (hd : 0 ≤ d) (hd' : d ≤ 1) (hm : 2+d ≤ m) (a : ℤ) :
    step (lift (fun i j => block m d (i-a) (j-a))) =
    lift (fun i j => block m d (i-(a+1)) (j-(a+1))) := by
  rw [step,horizontal,vertical]
  have hor : sx (fun i j => block m d (i-a) (j-a)) =
      fun i j => block m d (i-(a+1)) (j-a) := by
    funext i j
    apply Bool.eq_iff_iff.mpr
    simp only [sx,shift_spec,block,decide_eq_true_eq,decide_eq_false_iff_not,decide_eq_decide]
    omega
  rw [hor]
  congr 1
  funext i j
  apply Bool.eq_iff_iff.mpr
  simp only [sy,shift_spec,block,decide_eq_true_eq,decide_eq_false_iff_not,decide_eq_decide]
  omega

def coords (t : ℕ) (p : ℤ × ℤ) : ℤ × ℤ := (-1-2*(p.1+t),2*(p.2+t))

theorem injective (t : ℕ) : Function.Injective (coords t) := by
  rintro ⟨i,j⟩ ⟨x,y⟩ e
  simp only [coords,Prod.mk.injEq] at e ⊢
  omega

theorem exact_sites (m d : ℤ) (t : ℕ) :
    records ((sites m d).image (coords t))
      (lift (fun i j => block m d (i-t) (j-t))) := by
  intro x y
  have a (i j : ℤ) : (i,j) ∈ sites m d ↔ block m d i j = true := by
    simp [sites,block]; tauto
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨i,j⟩,h,e⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    change lift _ (-1-2*(i+t)) (2*(j+t)) = true
    rw [lift,if_pos (by omega)]
    rw [show (-1-(-1-2*(i+(t:ℤ))))/2-t=i by omega,show 2*(j+(t:ℤ))/2-t=j by omega]
    exact (a i j).mp h
  · intro h
    rw [lift] at h
    split at h
    · exact ⟨(((-1-x)/2-t),y/2-t),(a _ _).mpr h, by simp only [coords,Prod.mk.injEq]; omega⟩
    · contradiction

theorem travelers (k : ℕ) (h : k = 4 ∨ 6 ≤ k) :
    ∃ (s : Finset (ℤ × ℤ)) (z : Plane), s.card = k ∧ finitePlane z ∧
      (∃ i j, z i j = true) ∧ ∀ t : ℕ, records (s.image (coords t)) (step^[t] z) := by
  let m : ℤ := k/2
  let d : ℤ := k%2
  have hd : 0 ≤ d := by unfold d; omega
  have hu : d ≤ 1 := by unfold d; omega
  have hm : 2+d ≤ m := by unfold d m; omega
  refine ⟨sites m d,lift (block m d), ?_, ?_, ?_, ?_⟩
  · rw [site_card hd hm]; unfold m d; omega
  · refine ⟨-2*m-2,5,?_⟩
    intro x y e
    simp only [lift,block] at e
    split at e
    · rw [decide_eq_true_eq] at e
      omega
    · contradiction
  · exact ⟨-1,2,by rw [lift,if_pos (by decide),block,decide_eq_true_eq]; omega⟩
  · intro t
    have r : step^[t] (lift (block m d)) =
        lift (fun i j => block m d (i-t) (j-t)) := by
      induction t with
      | zero => simp
      | succ t ih =>
        rw [Function.iterate_succ_apply',ih,moves hd hu hm,Nat.cast_succ]
    rw [r]
    exact exact_sites m d t

theorem spectrum (k : ℕ) : (∃ (z : Plane) (s : Finset (ℤ × ℤ)), finitePlane z ∧
    (∃ i j, z i j = true) ∧ records s (step z) ∧ s.card = k) ↔ k = 4 ∨ 6 ≤ k := by
  constructor
  · rintro ⟨z,s,h,p,r,rfl⟩
    exact exclude z h p s r
  · intro h
    obtain ⟨s,z,a,b,c,e⟩ := travelers k h
    exact ⟨z,_,b,c,e 1,(Finset.card_image_of_injective s (injective 1)).trans a⟩

end
end Genesis.SpectrumLaws
