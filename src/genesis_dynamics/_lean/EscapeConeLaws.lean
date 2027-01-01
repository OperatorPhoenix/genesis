import Mathlib

-- Released under MIT + No Capture License (MITNC-1.1) as described in the file LICENSE.

/-! Power charts and the difference cone for a return. All analytic
bounds on the physical map are hypotheses, including local openness. -/
noncomputable section
namespace Genesis.EscapeConeLaws

open Set Metric

theorem cover {X Y : Type} [MetricSpace X] [MetricSpace Y]
    (f : X → Y) (x : X) (r K : ℝ) (hr : 0<r) (hk : 0<K)
    (compact : IsCompact (closedBall x r)) (cont : ContinuousOn f (closedBall x r))
    (op : IsOpen (f '' ball x r))
    (bound : ∀ p ∈ closedBall x r, dist p x ≤ K*dist (f p) (f x))
    (connected : IsPreconnected (ball (f x) (r/K))) :
    ball (f x) (r/K) ⊆ f '' ball x r := by
  apply connected.subset_of_closure_inter_subset op
  · exact ⟨f x,mem_ball_self (div_pos hr hk),mem_image_of_mem _ (mem_ball_self hr)⟩
  · rintro y ⟨hy,h⟩
    have e : y ∈ f '' closedBall x r :=
      closure_minimal (image_mono ball_subset_closedBall) (compact.image_of_continuousOn cont).isClosed hy
    obtain ⟨p,hp,rfl⟩ := e
    rw [mem_ball,lt_div_iff₀ hk,mul_comm] at h
    exact ⟨p,mem_ball.mpr ((bound p hp).trans_lt h),rfl⟩

theorem symmetry {X Y : Type} (s : Set X) (P : X → Y) (R : X → X)
    (uniq : InjOn P s) (x : X) (h : x ∈ s) (stable : R x ∈ s)
    (budget : P (R x)=P x) : R x=x := uniq stable h budget

theorem cone_step (a b ε u v U V : ℝ) (p : 0<u) (q : v≤u)
    (k : 0≤b) (gap : b+ε<a-ε)
    (expand : a*u-ε*u ≤ U) (other : V ≤ b*v+ε*u) :
    (a-ε)*u ≤ U ∧ V<U := by
  constructor
  · linarith
  · nlinarith [mul_le_mul_of_nonneg_left q k,mul_lt_mul_of_pos_right gap p]

/-- P is the expanding projection norm, d the ambient distance.
The tail bound is used only for differences already in the cone. -/
theorem window (C ε d P B : ℝ) (e : 0≤ε) (p : 0≤P)
    (small : ε*C≤1/2) (cone : d≤C*P) (trunc : P≤B+ε*d) :
    P ≤ 2*B := by
  nlinarith [mul_le_mul_of_nonneg_left cone e,mul_le_mul_of_nonneg_right small p]

theorem graph (u v : ℕ → ℝ) (a b ε B : ℝ)
    (k : 0≤b) (gap : b+ε<a-ε) (expands : 1<a-ε)
    (nonneg : ∀ n, 0≤v n)
    (step : ∀ n, v n≤u n → a*u n-ε*u n ≤ u (n+1) ∧ v (n+1)≤b*v n+ε*u n)
    (tube : ∀ n, v n≤u n → u n≤B) :
    u 0≤v 0 := by
  by_contra! h
  have p := lt_of_le_of_lt (nonneg 0) h
  have bound (n : ℕ) : (a-ε)^n*u 0≤u n ∧ v n<u n := by
    induction n with
    | zero => simpa using h
    | succ n ih =>
      obtain ⟨i,j⟩ := step n ih.2.le
      obtain ⟨s,t⟩ := cone_step a b ε _ _ _ _ ((nonneg n).trans_lt ih.2) ih.2.le k gap i j
      rw [pow_succ',mul_assoc]
      exact ⟨(mul_le_mul_of_nonneg_left ih.1 (by linarith)).trans s,t⟩
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (B/u 0) expands
  exact (not_lt.mpr ((bound n).1.trans (tube n (bound n).2.le))) ((div_lt_iff₀ p).mp hn)

theorem launch (d b : ℝ) (p : 0≤d) (cost : 2*d+d^3/3 ≤ b)
    (gap : b^2<d^2*(2+d^2/3)^2) : False := by
  have g := pow_le_pow_left₀ (by positivity : 0≤2*d+d^3/3) cost 2
  rw [← mul_pow,show d*(2+d^2/3)=2*d+d^3/3 by ring] at gap
  exact (not_lt.mpr g) gap

/-- Testing the two endpoint squared radii bounds a receiver for
any intermediate radius, even if the ratio is decreasing. -/
theorem majorant (s t p c l x r B : ℝ)
    (hs : s≤t) (hl : l≤x) (hr : x≤r) (den : 0<c+s+32*(1199/1000)^2*x)
    (lo : t+16*l*p≤B*(c+t+32*(1199/1000)^2*l))
    (hi : t+16*r*p≤B*(c+t+32*(1199/1000)^2*r)) (cap : B≤1) :
    (s+16*x*p)/(c+s+32*(1199/1000)^2*x) ≤ B := by
  rw [div_le_iff₀ den]
  have g := mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr cap)
  rcases le_total (16*p) (B*(32*(1199/1000)^2)) with a|a
  · linarith [mul_le_mul_of_nonneg_right a (sub_nonneg.mpr hl)]
  · linarith [mul_le_mul_of_nonneg_right a (sub_nonneg.mpr hr)]

theorem chebyshev {R : Type} [Ring R] (W U : R) (a : W*U=1) (b : U*W=1) :
    W^4+1=W^2*((W+U)^2-2) := by
  have q : W*(W+U)=W^2+1 := by rw [mul_add,a,pow_two]
  have t : (W+U)*W=W^2+1 := by rw [add_mul,b,pow_two]
  have f : W^2*(W+U)^2=(W^2+1)^2 := by
    calc
      _ = W*(W*(W+U))*(W+U) := by noncomm_ring
      _ = W*((W+U)*W)*(W+U) := by rw [q,t]
      _ = (W*(W+U))^2 := by noncomm_ring
      _ = _ := by rw [q]
  rw [mul_sub,f]
  noncomm_ring

end Genesis.EscapeConeLaws
