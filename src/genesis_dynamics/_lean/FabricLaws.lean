import Genesis.SquareLaws

-- Released under MIT + No Capture License (MITNC-1.1) as described in the file LICENSE.

/-! A two-channel fabric on the integer line. A bit denotes a negative
sign. Defect bits are relative to the period-eight background. -/
namespace Genesis.FabricLaws
open Genesis.SquareLaws Genesis.Core.Substrate
noncomputable section

abbrev Field := ℤ → Bool

def cubic (l a x b r : ℝ) :=
  4*x*x*x + 2*a*a*x + 2*x*b*b + 8*l*a*b + 8*a*b*r - 8*l*x*r

def signed (s : Bool) (x : ℝ) := if s then -x else x
def gate (l a x b r : Bool) := if l = r then l ^^ a ^^ b else x

theorem interference (l a x b r : Bool) (y : ℝ) :
    cubic (signed l y) (signed a y) (signed x y) (signed b y) (signed r y) =
    signed (gate l a x b r) (16*y^3) := by
  cases l <;> cases a <;> cases x <;> cases b <;> cases r <;>
    simp [cubic,signed,gate] <;> ring

def bg (i : ℤ) := decide (4 ≤ i%8)
def encode (f : Field) : Field := fun i => bg i ^^ f i
def rule (f : Field) : Field := fun i => gate (f (i-2)) (f (i-1)) (f i) (f (i+1)) (f (i+2))
def localBit (odd l a x b r : Bool) :=
  if l = r then x else odd ^^ l ^^ a ^^ b
def F (f : Field) : Field := fun i =>
  localBit (decide (i%2=1)) (f (i-2)) (f (i-1)) (f i) (f (i+1)) (f (i+2))

theorem decode (f : Field) : rule (encode f) = encode (F f) := by
  have check : ∀ j : Fin 8, ∀ l a x b r : Bool,
      gate (bg (j.val-2:ℤ) ^^ l) (bg (j.val-1:ℤ) ^^ a) (bg j.val ^^ x)
        (bg (j.val+1:ℤ) ^^ b) (bg (j.val+2:ℤ) ^^ r) =
      (bg j.val ^^ localBit (decide (j.val%2=1)) l a x b r) := by decide +kernel
  funext i
  let j : Fin 8 := ⟨(i%8).toNat,by omega⟩
  have e : (j.val:ℤ) = i%8 := by unfold j; simp; omega
  have h (k : ℤ) : bg (i+k) = bg (j.val+k:ℤ) := by
    unfold bg
    rw [e,Int.emod_add_emod]
  have q := check j (f (i-2)) (f (i-1)) (f i) (f (i+1)) (f (i+2))
  rw [show decide (j.val%2=1) = decide (i%2=1) by rw [decide_eq_decide]; omega] at q
  simp only [rule,encode,F]
  rw [show bg i = bg j.val by simpa using h 0,
      show bg (i-2) = bg (j.val-2:ℤ) by simpa [sub_eq_add_neg] using h (-2),
      show bg (i-1) = bg (j.val-1:ℤ) by simpa [sub_eq_add_neg] using h (-1),h 1,h 2]
  exact q

def empty : Field := fun _ => false
theorem vacuum : F empty = empty := by funext; simp [F,empty,localBit]
theorem background : rule bg = bg := by
  have h := decode empty
  rw [vacuum,show encode empty = bg by funext; simp [encode,empty]] at h
  exact h

def rev (f : Field) : Field := fun i => f (3-i)
theorem reflect (f : Field) : F (rev f) = rev (F f) := by
  have h : ∀ p l a x b r : Bool, localBit p l a x b r = localBit (!p) r b x a l :=
    by decide +kernel
  funext i
  simp only [F,rev]
  rw [h,show (!decide (i%2=1)) = decide ((3-i)%2=1) by apply Bool.eq_iff_iff.mpr; simp; omega,
    show 3-(i+2) = 3-i-2 by ring, show 3-(i+1) = 3-i-1 by ring,
    show 3-(i-1) = 3-i+1 by ring, show 3-(i-2) = 3-i+2 by ring]

def chain (m n : ℕ) : Field := fun i =>
  decide ((-4*(m:ℤ) ≤ i ∧ i ≤ 0 ∧ i%4=0) ∨ (3 ≤ i ∧ i ≤ 3+4*(n:ℤ) ∧ i%4=3))
def incoming (m n : ℕ) : Field := fun i =>
  decide ((-4*((m:ℤ)+1) ≤ i ∧ i ≤ 0 ∧ i%4=0) ∨
    (3 ≤ i ∧ i ≤ 3+4*(n:ℤ) ∧ i%4=3) ∨ i = -4*(m:ℤ)-6)

theorem chain_reflect (m n : ℕ) : rev (chain m n) = chain n m := by
  funext i
  simp only [rev,chain,decide_eq_decide]
  omega

theorem bit_spec (p l a x b r : Bool) :
    localBit p l a x b r = true ↔
    (l = r ∧ x = true) ∨ (l ≠ r ∧ ((p = l) ↔ (a ≠ b))) := by
  revert p l a x b r
  decide +kernel

theorem negative_half (m n : ℕ) (i : ℤ) (h : i ≤ 0) :
    F (chain m n) i = chain m n i := by
  have a (j : ℤ) (p : j ≤ 2) :
      chain m n j = decide (-4*(m:ℤ) ≤ j ∧ j%4=0) := by
    rw [chain,decide_eq_decide]; omega
  rw [F,a _ (by omega),a _ (by omega),a _ (by omega),a _ (by omega),a _ (by omega)]
  apply Bool.eq_iff_iff.mpr
  simp only [bit_spec,decide_eq_decide,decide_eq_true_eq,ne_eq]
  omega

theorem stationary (m n : ℕ) : F (chain m n) = chain m n := by
  funext i
  by_cases a : i ≤ 0
  · exact negative_half m n i a
  by_cases b : 3 ≤ i
  · have h := negative_half n m (3-i) (by omega)
    change rev (F (chain n m)) i = rev (chain n m) i at h
    rwa [← reflect,chain_reflect] at h
  have c (j : ℤ) (p : -1 ≤ j) (q : j ≤ 4) :
      chain m n j = decide (j = 0 ∨ j = 3) := by
    rw [chain,decide_eq_decide]; omega
  rw [F,c _ (by omega) (by omega),c _ (by omega) (by omega),c _ (by omega) (by omega),
    c _ (by omega) (by omega),c _ (by omega) (by omega)]
  interval_cases i <;> decide

theorem extra (m n : ℕ) (i : ℤ) (h : i ≠ -4*(m:ℤ)-6) :
    incoming m n i = chain (m+1) n i := by
  rw [incoming,chain,decide_eq_decide]; omega

theorem attach (m n : ℕ) : F (incoming m n) = chain (m+1) n := by
  funext i
  by_cases p : -4*(m:ℤ)-8 ≤ i ∧ i ≤ -4*(m:ℤ)-4
  · have a (j : ℤ) (u : -4*(m:ℤ)-10 ≤ j) (v : j ≤ -4*(m:ℤ)-2) :
        incoming m n j = decide (j = -4*(m:ℤ)-6 ∨ j = -4*(m:ℤ)-4) := by
      rw [incoming,decide_eq_decide]; omega
    rw [F,a _ (by omega) (by omega),a _ (by omega) (by omega),a _ (by omega) (by omega),
      a _ (by omega) (by omega),a _ (by omega) (by omega)]
    apply Bool.eq_iff_iff.mpr
    simp only [bit_spec,chain,decide_eq_decide,decide_eq_true_eq,ne_eq]
    omega
  · rw [F,extra _ _ _ (by omega),extra _ _ _ (by omega),extra _ _ _ (by omega),
        extra _ _ _ (by omega),extra _ _ _ (by omega)]
    exact congrFun (stationary (m+1) n) i

theorem attach_right (m n : ℕ) : F (rev (incoming n m)) = chain m (n+1) := by
  rw [reflect,attach,chain_reflect]

theorem hold (m n t : ℕ) : F^[t] (chain m n) = chain m n :=
  Function.iterate_fixed (stationary m n) t

theorem incoming_spec (m n : ℕ) (i : ℤ) :
    incoming m n i = (chain m n i || decide (i = -4*(m:ℤ)-6 ∨ i = -4*(m:ℤ)-4)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [incoming,chain,Bool.or_eq_true,decide_eq_true_eq]
  omega

def single (x : ℤ) : Field := fun i => decide (i=x)
def pair (x : ℤ) : Field := fun i => decide (i=x ∨ i=x+2)
def kick (f : Field) : Field := fun i => f i ^^ chain 0 0 i

theorem expand (x : ℤ) (h : x%2=0) : F (single x) = pair x := by
  funext i
  apply Bool.eq_iff_iff.mpr
  simp only [F,bit_spec,single,pair,decide_eq_decide,decide_eq_true_eq,ne_eq]
  omega

theorem travel (x : ℤ) (h : x%2=0) : F (pair x) = pair (x+2) := by
  funext i
  apply Bool.eq_iff_iff.mpr
  simp only [F,bit_spec,pair,decide_eq_decide,decide_eq_true_eq,ne_eq]
  omega

theorem rev_pair (x : ℤ) : rev (pair x) = pair (1-x) := by
  funext i
  simp only [rev,pair,decide_eq_decide]
  omega

theorem mirror_iter (f : Field) (t : ℕ) : F^[t] (rev f) = rev (F^[t] f) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,reflect]

theorem flight (x : ℤ) (h : x%2=0) (t : ℕ) :
    F^[t] (pair x) = pair (x+2*t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply',ih,travel _ (by omega)]
    congr 1
    omega

theorem flight_left (x : ℤ) (h : x%2=1) (t : ℕ) :
    F^[t] (pair x) = pair (x-2*t) := by
  have a := mirror_iter (pair (1-x)) t
  rw [rev_pair,show 1-(1-x)=x by ring,flight (1-x) (by omega),rev_pair] at a
  rw [a]
  congr 1
  omega

theorem read_left_record (t : ℕ) :
    F^[t+1] (kick (chain 1 0)) = pair (-4+2*t) := by
  have h : kick (chain 1 0) = single (-4) := by
    funext i
    apply Bool.eq_iff_iff.mpr
    have xor (a b : Bool) : (a ^^ b) = true ↔ a ≠ b := by cases a <;> cases b <;> decide
    simp only [kick,xor,ne_eq,chain,single,decide_eq_decide,decide_eq_true_eq]
    omega
  rw [h,Function.iterate_succ_apply,expand _ (by decide),flight _ (by decide)]

theorem read_right_record (t : ℕ) :
    F^[t+1] (kick (chain 0 1)) = pair (5-2*t) := by
  have e : rev (kick (chain 1 0)) = kick (chain 0 1) := by
    change (fun i => rev (chain 1 0) i ^^ rev (chain 0 0) i) = _
    rw [chain_reflect,chain_reflect]
    rfl
  rw [← e,mirror_iter,read_left_record,rev_pair]
  congr 1
  omega

theorem read_empty (t : ℕ) : F^[t] (kick (chain 0 0)) = empty := by
  rw [show kick (chain 0 0) = empty by funext; simp [kick,empty]]
  exact Function.iterate_fixed vacuum t

def bits (xs : List ℤ) : Field := fun i => xs.contains i
def checkLink (xs ys : List ℤ) : Bool :=
  xs.all (fun j => decide (-20 ≤ j ∧ j ≤ 23)) &&
  ys.all (fun j => decide (-20 ≤ j ∧ j ≤ 23)) &&
  (List.range 50).all fun j => F (bits xs) (j-23:ℤ) == bits ys (j-23:ℤ)

theorem link {xs ys : List ℤ} (h : checkLink xs ys = true) :
    F (bits xs) = bits ys := by
  simp only [checkLink,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  funext i
  by_cases hi : -23 ≤ i ∧ i ≤ 26
  · have e := h.2 (i+23).toNat (List.mem_range.mpr (by omega))
    rwa [show ((i+23).toNat:ℤ)-23=i by omega] at e
  · have a (j : ℤ) (p : i-2 ≤ j) (q : j ≤ i+2) : bits xs j = false := by
      have b : j ∉ xs := fun r => by have := h.1.1 j r; omega
      simp [bits,b]
    have b : i ∉ ys := fun r => by have := h.1.2 i r; omega
    rw [F,a _ (by omega) (by omega),a _ (by omega) (by omega),a _ (by omega) (by omega),
        a _ (by omega) (by omega),a _ (by omega) (by omega)]
    simp [localBit,bits,b]

theorem formation :
    F^[5] (bits [-8,11]) = chain 0 0 ∧
    F^[9] (bits [-20,-8,11]) = chain 1 0 ∧
    F^[9] (bits [-8,11,23]) = chain 0 1 := by
  have core : F^[5] (bits [-8,11]) = bits [0,3] := by
    rw [show 5 = 4+1 by rfl,Function.iterate_succ_apply,
        link (ys:=[-8,-6,9,11]) (by decide +kernel),
        Function.iterate_succ_apply (n:=3),link (ys:=[-6,-4,7,9]) (by decide +kernel),
        Function.iterate_succ_apply (n:=2),link (ys:=[-4,-2,5,7]) (by decide +kernel),
        Function.iterate_succ_apply (n:=1),link (ys:=[-2,0,3,5]) (by decide +kernel)]
    exact link (by decide +kernel)
  have left : F^[9] (bits [-20,-8,11]) = bits [-4,0,3] := by
    rw [Function.iterate_succ_apply (n:=8),link (ys:=[-20,-18,-8,-6,9,11]) (by decide +kernel),
        Function.iterate_succ_apply (n:=7),link (ys:=[-18,-16,-6,-4,7,9]) (by decide +kernel),
        Function.iterate_succ_apply (n:=6),link (ys:=[-16,-14,-4,-2,5,7]) (by decide +kernel),
        Function.iterate_succ_apply (n:=5),link (ys:=[-14,-12,-2,0,3,5]) (by decide +kernel),
        Function.iterate_succ_apply (n:=4),link (ys:=[-12,-10,0,3]) (by decide +kernel),
        Function.iterate_succ_apply (n:=3),link (ys:=[-10,-8,0,3]) (by decide +kernel),
        Function.iterate_succ_apply (n:=2),link (ys:=[-8,-6,0,3]) (by decide +kernel),
        Function.iterate_succ_apply (n:=1),link (ys:=[-6,-4,0,3]) (by decide +kernel)]
    exact link (by decide +kernel)
  have b : ∀ (xs ys : List ℤ), rev (bits xs) = bits ys ↔
      ∀ i : ℤ, (3-i ∈ xs ↔ i ∈ ys) := by
    intro xs ys
    rw [funext_iff]
    apply forall_congr'
    intro i
    rw [Bool.eq_iff_iff]; simp [rev,bits]
  have c : bits [0,3] = chain 0 0 := by
    funext i
    apply Bool.eq_iff_iff.mpr
    simp [bits,chain]; omega
  have d : bits [-4,0,3] = chain 1 0 := by
    funext i
    apply Bool.eq_iff_iff.mpr
    simp [bits,chain]; omega
  refine ⟨core.trans c,left.trans d,?_⟩
  have r := (b [-20,-8,11] [-8,11,23]).mpr (by intro; simp; omega)
  rw [← r,mirror_iter,left,d,chain_reflect]

def G (a : ℝ) := 8*a/(16/11+8*a) - 1/2^20
def H (b : ℝ) := 16*b^3/(16/11+32*b^3) - 1/2^20

def Ready (a b : ℝ) := 0 < a ∧ 0 < b ∧ G a = b ∧ H b = a

theorem amplitudes : ∃ a b : ℝ, a ∈ Set.Icc (44/100:ℝ) (45/100) ∧ Ready a b := by
  let I := Set.Icc (44/100:ℝ) (45/100)
  have p (a : ℝ) (ha : a ∈ I) : 0 < a := lt_of_lt_of_le (by norm_num) ha.1
  have q (a : ℝ) (ha : a ∈ I) : 0 < G a := by
    have t := p a ha
    rw [G,sub_pos,lt_div_iff₀ (by positivity)]
    linarith [ha.1]
  have g : ContinuousOn G I := by
    unfold G
    apply ContinuousOn.sub _ continuousOn_const
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    exact fun x h => by have := p x h; positivity
  have h : ContinuousOn (fun a => H (G a)-a) I := by
    unfold H
    apply ContinuousOn.sub _ continuousOn_id
    apply ContinuousOn.sub _ continuousOn_const
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    exact fun x h => by have := q x h; positivity
  obtain ⟨a,ha,ea⟩ := intermediate_value_Icc' (by norm_num : (44/100:ℝ) ≤ 45/100)
    h (show (0:ℝ) ∈ Set.Icc (H (G (45/100))-45/100) (H (G (44/100))-44/100) by
      norm_num [H,G,Set.mem_Icc])
  exact ⟨a,G a,ha,p a ha,q a ha,rfl,sub_eq_zero.mp ea⟩

abbrev State := (ℤ → ℝ) × (ℤ → ℝ)

def tick (z : State) : State :=
  let y := z.2
  (fun i =>
    let l := y (i-2)
    let p := y (i-1)
    let x := y i
    let q := y (i+1)
    let r := y (i+2)
    clip (cubic l p x q r /
      (16/11+4*|x|^3+2*|p|^2*|x|+2*|x| *|q|^2+
       8*|l| *|p| *|q|+8*|p| *|q| *|r|+8*|l| *|x| *|r|)),
   fun i => clip (8*z.1 i/(16/11+8*|z.1 i|)))

def scene (a b : ℝ) (f g : Field) : State :=
  (fun i => signed (encode f i) a, fun i => signed (encode g i) b)

theorem abs_signed (s : Bool) {a : ℝ} (h : 0 < a) : |signed s a| = a := by
  cases s <;> simp [signed,h.le]

theorem readout (s : Bool) {n d a : ℝ} (ha : 0 < a) (h : n/d-1/2^20 = a) :
    clip (signed s n / d) = signed s a := by
  cases s <;> simp only [signed, Bool.false_eq_true,if_false,if_true,neg_div,clip,shrinkTau]
  · rw [if_pos (by linarith)]
    exact h
  · rw [if_neg (by linarith),if_pos (by linarith)]
    linarith

theorem step_scene {a b : ℝ} (h : Ready a b) (f g : Field) :
    tick (scene a b f g) = scene a b (F g) f := by
  obtain ⟨ha,hb,eqG,eqH⟩ := h
  apply Prod.ext
  · funext i
    simp only [tick,scene,abs_signed _ hb,interference,← decode]
    rw [show 16/11+4*b^3+2*b^2*b+2*b*b^2+8*b*b*b+8*b*b*b+8*b*b*b =
      16/11+32*b^3 by ring]
    exact readout _ ha eqH
  · funext i
    simp only [tick,scene,abs_signed _ ha]
    rw [show 8*signed (encode f i) a = signed (encode f i) (8*a) by
      cases encode f i <;> simp [signed]]
    exact readout _ hb eqG

theorem generations {a b : ℝ} (h : Ready a b) (f : Field) (n : ℕ) :
    tick^[2*n] (scene a b f f) = scene a b (F^[n] f) (F^[n] f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ,Function.iterate_succ_apply',Function.iterate_succ_apply',ih,
      step_scene h,step_scene h,Function.iterate_succ_apply']

/-- Every held sign chain is a one-tick fixed state on the uniform
two-amplitude manifold. -/
theorem held_state {a b : ℝ} (h : Ready a b) (m n t : ℕ) :
    tick^[t] (scene a b (chain m n) (chain m n)) =
    scene a b (chain m n) (chain m n) := by
  apply Function.iterate_fixed
  rw [step_scene h, stationary]

def flip (z : State) : State :=
  (fun i => if i=0 ∨ i=3 then -z.1 i else z.1 i,
   fun i => if i=0 ∨ i=3 then -z.2 i else z.2 i)

theorem flip_scene (a b : ℝ) (f : Field) :
    flip (scene a b f f) = scene a b (kick f) (kick f) := by
  have p (i : ℤ) (x : ℝ) :
      (if i=0 ∨ i=3 then -signed (encode f i) x else signed (encode f i) x)
        = signed (encode (kick f) i) x := by
    have e : chain 0 0 i = decide (i=0 ∨ i=3) := by
      rw [chain,decide_eq_decide]; omega
    unfold encode kick
    rw [e]
    by_cases hi : i=0 ∨ i=3 <;> cases bg i <;> cases f i <;> simp [hi,signed]
  exact Prod.ext (funext fun i => p i a) (funext fun i => p i b)

theorem write_read {a b : ℝ} (h : Ready a b) (t n : ℕ) :
    let emit := fun f => tick^[2*(n+1)] (flip (tick^[t] (tick^[2*9] (scene a b f f))))
    emit (bits [-20,-8,11]) = scene a b (pair (-4+2*n)) (pair (-4+2*n)) ∧
    emit (bits [-8,11,23]) = scene a b (pair (5-2*n)) (pair (5-2*n)) ∧
    tick^[2*(n+1)] (flip (tick^[t] (tick^[2*5] (scene a b (bits [-8,11]) (bits [-8,11]))))) =
      scene a b empty empty := by
  dsimp only
  obtain ⟨base,left,right⟩ := formation
  constructor
  · rw [generations h,left,held_state h,flip_scene,generations h,read_left_record]
  constructor
  · rw [generations h,right,held_state h,flip_scene,generations h,read_right_record]
  · rw [generations h,base,held_state h,flip_scene,generations h,read_empty]

end
end Genesis.FabricLaws
