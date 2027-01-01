import Genesis.RecordLaws

-- Released under MIT + No Capture License (MITNC-1.1) as described in the file LICENSE.

/-! Multiple records of one event. Access choices can be fixed at
initialization. No measurement choice enters the autonomous update. -/
namespace Genesis.ManyLaws
open Genesis.DriftLaws Genesis.RecordLaws

section
variable {I : Type*} {X : I → Type*}

/-- Each receiver can use a different alphabet, clock and encoding.
Every subset of read launches is admitted. Locality includes the state
of an unread receiver, not merely absence of a response. -/
theorem independent (state : Bool → (I → Bool) → (i : I) → X i)
    (hold : (i : I) → X i → X i)
    (region : (i : I) → Bool → Set (X i))
    (decode : (i : I) → X i → Bool)
    (reply : Bool → (I → Bool) → I → Bool)
    (stored : ∀ b i, state b (fun _ => false) i ∈ region i b)
    (stable : ∀ i b, Set.MapsTo (hold i) (region i b) (region i b))
    (sound : ∀ i b y, y ∈ region i b → decode i y = b)
    (answered : ∀ b i, reply b (fun _ => true) i = b)
    (locality : ∀ b i p q, p i = q i →
      state b p i = state b q i ∧ reply b p i = reply b q i) :
    (∀ i, Disjoint (region i true) (region i false)) ∧
    ∀ b p i, (p i = true → reply b p i = b) ∧
      (p i = false → ∀ n : ℕ, decode i ((hold i)^[n] (state b p i)) = b) := by
  constructor
  · intro i
    apply Set.disjoint_left.mpr
    intro y u v
    exact (by decide : true ≠ false) ((sound i true y u).symm.trans (sound i false y v))
  intro b p i
  constructor
  · intro h
    exact (locality b i p (fun _ => true) h).2.trans (answered b i)
  · intro h n
    rw [(locality b i p (fun _ => false) h).1]
    exact sound i b _ ((stable i b).iterate n (stored b i))

/-- A sufficient condition for locality at every time. The region can
change with the clock. Closure must be discharged on the histories of
interest, including any approaching probes. -/
theorem local_history {W : Type*} (F : W → W) (init : (I → Bool) → W)
    (project : ℕ → W → (i : I) → X i) (i : I) (p q : I → Bool)
    (same : p i = q i)
    (initial : p i = q i → project 0 (init p) i = project 0 (init q) i)
    (closed : ∀ n, project n (F^[n] (init p)) i = project n (F^[n] (init q)) i →
      project (n+1) (F (F^[n] (init p))) i = project (n+1) (F (F^[n] (init q))) i)
    (n : ℕ) : project n (F^[n] (init p)) i = project n (F^[n] (init q)) i := by
  induction n with
  | zero => exact initial same
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact closed n ih

/-- The same event can be encoded by opposite polarities. -/
theorem complementary (b : Bool) :
    let raw := (b,!b)
    raw.1 ≠ raw.2 ∧ raw.1 = b ∧ (!raw.2) = b := by cases b <;> decide
end

/-- A chain uses contact time and anchor, not a velocity input.
After each forwarding reaction the next contact is 400 ticks later
and 401 sites farther. The final station can instead absorb. -/
def contact (i : ℕ) : ℕ × ℤ × ℕ :=
  (400+400*i,401+401*(i:ℤ),if i%2 = 0 then 177 else 78)

def forward (p : ℕ × ℤ × ℕ) : ℕ × ℤ × ℕ :=
  (p.1+400,p.2.1+401,255-p.2.2)

theorem relay (i : ℕ) : forward (contact i) = contact (i+1) := by
  simp only [forward,contact,Prod.mk.injEq]
  split_ifs <;> omega

theorem chain {X : Type*} (arrive : ℕ → (ℕ × ℤ × ℕ) → X → Prop)
    (z : ℕ → X) (N : ℕ)
    (start : arrive 0 (400,401,177) (z 0))
    (link : ∀ i < N, ∀ p, arrive i p (z i) → arrive (i+1) (forward p) (z (i+1))) :
    ∀ i ≤ N, arrive i (contact i) (z i) := by
  intro i hi
  induction i with
  | zero => simpa [contact] using start
  | succ i ih =>
    rw [← relay]
    exact link i hi _ (ih (Nat.le_of_succ_le hi))

theorem advance_site (i : ℕ) :
    (contact i).2.1 = 1 + ((contact i).1 : ℤ) + i ∧ (contact i).1 % 2 = 0 ∧
    (contact i).2.1 + 4 + 206 < (contact (i+1)).2.1 + 3 ∧
    (contact i).2.1 + 207 + (400-206:ℤ) = (contact (i+1)).2.1 := by
  simp only [contact]
  omega

theorem write_phases : step (-401,7) = (-401,143) ∧ step (-401,143) = (-401,7) ∧
    step (454,238) = (454,17) ∧ step (454,17) = (454,238) ∧
    T 177 = 177 ∧ jump 177 = 1 := by decide +kernel

theorem even_phase (n : ℕ) : step^[2*n] (-401,7) = (-401,7) ∧
    step^[2*n] (454,238) = (454,238) := by
  obtain ⟨a,b,c,d,_⟩ := write_phases
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [Nat.mul_succ,Nat.add_comm (2*n),Function.iterate_add_apply,
      Function.iterate_add_apply,ih.1,ih.2]
    change step (step (-401,7)) = _ ∧ step (step (454,238)) = _
    rw [a,b,c,d]
    exact ⟨rfl,rfl⟩

theorem east (a : ℤ) (n : ℕ) : step^[n] (a,177) = (a+n,177) := by
  obtain ⟨_,_,_,_,h,j⟩ := write_phases
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih]
    change (a+n+jump 177,T 177) = _
    rw [h,j]
    congr 1
    omega

theorem schedule :
    step^[400] (2,27) = (-398,27) ∧ step^[450] (1,177) = (451,177) ∧
    step^[400] (-401,7) = (-401,7) ∧ step^[450] (454,238) = (454,238) ∧
    step^[600] (-401,7) = (-401,7) ∧ step^[650] (454,238) = (454,238) ∧
    step^[600] (-1004,177) = (-404,177) ∧ step^[650] (1107,27) = (457,27) ∧
    step^[700] (-1004,177) = (-304,177) ∧ step^[700] (1107,27) = (407,27) := by
  exact ⟨by rw [(flight _ 400).1]; norm_num, by rw [east]; norm_num,
    (even_phase 200).1,(even_phase 225).2,(even_phase 300).1,(even_phase 325).2,
    by rw [east]; norm_num,by rw [(flight _ 650).1]; norm_num,
    by rw [east]; norm_num,by rw [(flight _ 700).1]; norm_num⟩

theorem read_window (n : ℕ) (hn : n ≤ 700) :
    (-1004:ℤ)+n+4 ≤ 1107-n ∧ -1004+(n:ℤ)+4 ≤ 454 ∧ -401+4 ≤ 1107-(n:ℤ) := by
  omega

/-- All stations can start at phase 17. A spatial gap g costs
g-1 ticks. Consecutive even gaps preserve the forwarding match. -/
def arrival (g : ℕ → ℕ) : ℕ → ℕ
  | 0 => 400
  | i+1 => arrival g i + (g i - 1)

def wave (g : ℕ → ℕ) (i : ℕ) : ℕ × ℤ × ℕ :=
  (arrival g i,1+(arrival g i:ℤ)+i,if i%2 = 0 then 177 else 78)

def follow (gap : ℕ) (p : ℕ × ℤ × ℕ) : ℕ × ℤ × ℕ :=
  (p.1+(gap-1),p.2.1+gap,255-p.2.2)

theorem gap (g : ℕ → ℕ) (i : ℕ) (h : 401 ≤ g i) :
    follow (g i) (wave g i) = wave g (i+1) ∧
    (wave g i).1+400 ≤ (wave g (i+1)).1 ∧
    (wave g i).2.1+4+206 < (wave g (i+1)).2.1+3 := by
  simp only [wave,follow,arrival,Prod.mk.injEq]
  simp only [true_and]
  split_ifs <;> omega

theorem parity (g : ℕ → ℕ) (i : ℕ) (h : 401 ≤ g i)
    (matchPhase : arrival g i % 2 = i%2) :
    arrival g (i+1) % 2 = (i+1)%2 ↔ g i % 2 = 0 := by
  rw [arrival]
  omega

/-- N forwarding contacts followed by an unmatched phase. Arrival is
a relation so the local response and intervening flight remain premises. -/
theorem irregular {X : Type*} (arrive : ℕ → (ℕ × ℤ × ℕ) → X → Prop)
    (z : ℕ → X) (N : ℕ) (pos : 0 < N) (g : ℕ → ℕ)
    (long : ∀ i < N, 401 ≤ g i)
    (even : ∀ i, i+1 < N → g i % 2 = 0) (last : g (N-1) % 2 = 1)
    (start : arrive 0 (400,401,177) (z 0))
    (link : ∀ i < N, arrival g i % 2 = i%2 →
      arrive i (wave g i) (z i) → arrive (i+1) (follow (g i) (wave g i)) (z (i+1))) :
    (∀ i ≤ N, arrive i (wave g i) (z i)) ∧
      (∀ i < N, arrival g i % 2 = i%2) ∧ arrival g N % 2 ≠ N%2 := by
  have phase (i : ℕ) (hi : i < N) : arrival g i % 2 = i%2 := by
    induction i with
    | zero => norm_num [arrival]
    | succ i ih =>
      exact (parity g i (long i (by omega)) (ih (by omega))).mpr (even i hi)
  refine ⟨?_,phase,?_⟩
  · intro i hi
    induction i with
    | zero => simpa [wave,arrival] using start
    | succ i ih =>
      rw [← (gap g i (long i hi)).1]
      exact link i hi (phase i hi) (ih (by omega))
  · have h := parity g (N-1) (long _ (by omega)) (phase _ (by omega))
    rw [Nat.sub_add_cancel pos] at h
    omega

end Genesis.ManyLaws
