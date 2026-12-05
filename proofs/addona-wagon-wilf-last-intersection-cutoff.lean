import OMAStatements.S_addona_wagon_wilf_last_intersection_cutoff
import Mathlib

/-!
# The exact cutoff for the two-coin game of Addona, Wagon and Wilf

Hrishikesh Huilgolkar. The authors proved eventual decrease at each fixed
index and asked for estimates on the first permanent decrease, suggesting
the upper bound 3j². The probability below is their independent-binomial
strict-win probability, with ties awarded to the stronger coin.
The theorem all_cutoffs gives every index, including the formula from j=12
and the eleven smaller values listed in exactCutoff.
https://arxiv.org/pdf/1002.1763#page=38
-/

namespace BinomialComparisonCutoff
open Finset

/-- A binomial mass before dividing by the nth power of a common denominator. -/
def mass {R : Type*} [CommRing R] (n k : ℕ) (head tail : R) : R :=
  (n.choose k : R) * head^k * tail^(n-k)

def winWeight {R : Type*} [CommRing R] (n : ℕ) (qh qt ph pt : R) : R :=
  ∑ i ∈ range (n+1), mass n i qh qt * ∑ k ∈ range i, mass n k ph pt

noncomputable def win (n : ℕ) (q p : ℝ) : ℝ := winWeight n q (1-q) p (1-p)

noncomputable def weak (j : ℕ) : ℝ := (1 - Real.sqrt (j / ((j:ℝ)+1))) / 2
noncomputable def strong (j n : ℕ) : ℝ := weak j + 1 / (2*(n:ℝ)+2*j-1)
def rounds (j n : ℕ) := n + 2*j - 1

def success (j n : ℕ) : Prop :=
  win (rounds j n + 1) (weak j) (strong j n) < win (rounds j n) (weak j) (strong j n)

def IsCutoff (j N : ℕ) : Prop :=
  1 ≤ N ∧ (∀ n ≥ N, success j n) ∧ ∀ k, 1 ≤ k → k < N → ∃ n ≥ k, ¬ success j n

private lemma map_weight {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (n : ℕ) (u v w z : R) :
    f (winWeight n u v w z) = winWeight n (f u) (f v) (f w) (f z) := by
  simp [winWeight, mass, map_sum]

private lemma scale_mass (n i : ℕ) (hi : i ≤ n) (c h t : ℝ) :
    mass n i (c*h) (c*t) = c^n * mass n i h t := by
  unfold mass
  rw [mul_pow, mul_pow, ← Nat.add_sub_of_le hi, Nat.add_sub_cancel_left]
  ring

private lemma scale_weight (n : ℕ) (c u v w z : ℝ) :
    winWeight n (c*u) (c*v) (c*w) (c*z) = (c^n)^2 * winWeight n u v w z := by
  unfold winWeight
  rw [mul_sum]
  apply sum_congr rfl
  intro i hi
  have hin : i ≤ n := by simpa using hi
  rw [scale_mass n i hin, show (∑ k ∈ range i, mass n k (c*w) (c*z)) =
      c^n * ∑ k ∈ range i, mass n k w z from by
    rw [mul_sum]
    exact sum_congr rfl (fun k hk => scale_mass n k (by have := mem_range.mp hk; omega) _ _ _)]
  ring

/-- Exact arithmetic in the quadratic field of the two coin biases. -/
def rad (j : ℕ) : ℤ := j*(j+1)
def gapDen (j n : ℕ) : ℤ := 2*n+2*j-1
def den (j n : ℕ) : ℤ := 2*(j+1)*gapDen j n
def weakNum (j n : ℕ) : Zsqrtd (rad j) := ⟨(j+1)*gapDen j n, -gapDen j n⟩
def strongNum (j n : ℕ) := weakNum j n + ((2*((j:ℤ)+1) : ℤ) : Zsqrtd (rad j))

noncomputable def eval (j : ℕ) : Zsqrtd (rad j) →+* ℝ := Zsqrtd.toReal (by unfold rad; positivity)

private lemma eval_eq (j : ℕ) (a : Zsqrtd (rad j)) :
    eval j a = (a.re : ℝ) + (a.im : ℝ) * √(rad j : ℝ) := rfl

private lemma bias_scaled (j n : ℕ) (hn : 1 ≤ n) :
    eval j (weakNum j n) = (den j n : ℝ) * weak j ∧
    eval j (strongNum j n) = (den j n : ℝ) * strong j n := by
  have hj : 0 < (j:ℝ)+1 := by positivity
  have hd : 0 < 2*(n:ℝ)+2*j-1 := by exact_mod_cast (show (0:ℤ) < 2*n+2*j-1 by omega)
  have hr : Real.sqrt ((j:ℝ)/((j:ℝ)+1)) = Real.sqrt ((j:ℝ)*((j:ℝ)+1))/((j:ℝ)+1) := by
    have h₁ := Real.sq_sqrt (show (0:ℝ) ≤ j/((j:ℝ)+1) by positivity)
    have h₂ := Real.sq_sqrt (show (0:ℝ) ≤ j*((j:ℝ)+1) by positivity)
    apply (eq_div_iff hj.ne').2
    apply (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    rw [mul_pow, h₁, div_mul_eq_mul_div]
    field_simp
    nlinarith
  have hq : eval j (weakNum j n) = (den j n : ℝ) * weak j := by
    rw [eval_eq, weak, hr]
    dsimp [weakNum, den, gapDen, rad]
    push_cast
    field_simp [hj.ne']
    ring
  refine ⟨hq, ?_⟩
  rw [strongNum, map_add, map_intCast, hq]
  have hc : (den j n : ℝ) = 2*((j:ℝ)+1)*(2*(n:ℝ)+2*j-1) := by
    unfold den gapDen
    push_cast
    ring
  rw [hc, strong]
  push_cast
  generalize hz : 2*(n:ℝ)+2*j-1 = z at hd ⊢
  field_simp [hd.ne']

def raw (j n m : ℕ) : Zsqrtd (rad j) :=
  let c : Zsqrtd (rad j) := den j n
  winWeight m (weakNum j n) (c-weakNum j n) (strongNum j n) (c-strongNum j n)

def delta (j n : ℕ) : Zsqrtd (rad j) :=
  raw j n (rounds j n + 1) - (den j n : Zsqrtd (rad j))^2 * raw j n (rounds j n)

private lemma eval_raw (j n m : ℕ) (hn : 1 ≤ n) :
    eval j (raw j n m) = ((den j n : ℝ)^m)^2 * win m (weak j) (strong j n) := by
  have h := bias_scaled j n hn
  simp only [raw, map_weight, map_sub, map_intCast, h.1, h.2]
  dsimp [win]
  convert scale_weight m (den j n) (weak j) (1-weak j) (strong j n) (1-strong j n) using 2 <;> ring

theorem eval_delta (j n : ℕ) (hn : 1 ≤ n) :
    eval j (delta j n) = ((den j n : ℝ)^(rounds j n+1))^2 *
      (win (rounds j n+1) (weak j) (strong j n) - win (rounds j n) (weak j) (strong j n)) := by
  simp only [delta, map_sub, map_mul, map_pow, map_intCast, eval_raw _ _ _ hn, pow_succ]
  ring

private def positiveCert (j : ℕ) (a : Zsqrtd (rad j)) : Prop :=
  (0 < a.re ∧ rad j * a.im^2 < a.re^2) ∨
  (0 ≤ a.im ∧ a.re^2 < rad j * a.im^2) ∨ (0 < a.re ∧ 0 ≤ a.im)

private instance (j) (a : Zsqrtd (rad j)) : Decidable (positiveCert j a) := by
  unfold positiveCert
  infer_instance

private lemma eval_pos {j : ℕ} {a : Zsqrtd (rad j)} (h : positiveCert j a) : 0 < eval j a := by
  rw [eval_eq]
  have hs : (√(rad j : ℝ)) ^ 2 = (rad j : ℝ) := Real.sq_sqrt (by unfold rad; positivity)
  have hp : ((a.im:ℝ)*√(rad j : ℝ))^2 = (rad j : ℝ)*(a.im:ℝ)^2 := by rw [mul_pow, hs, mul_comm]
  rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · have hi : (0:ℝ) < a.re := by exact_mod_cast h₁
    have hsq : (rad j : ℝ)*(a.im:ℝ)^2 < (a.re:ℝ)^2 := by exact_mod_cast h₂
    rw [← hp, sq_lt_sq] at hsq
    linarith [neg_abs_le ((a.im:ℝ)*√(rad j : ℝ)), abs_of_pos hi]
  · have hi : (0:ℝ) ≤ a.im := by exact_mod_cast h₁
    have hsq : (a.re:ℝ)^2 < (rad j : ℝ)*(a.im:ℝ)^2 := by exact_mod_cast h₂
    rw [← hp, sq_lt_sq, abs_of_nonneg (mul_nonneg hi (Real.sqrt_nonneg _))] at hsq
    linarith [neg_abs_le (a.re:ℝ)]
  · exact add_pos_of_pos_of_nonneg (by exact_mod_cast h₁)
      (mul_nonneg (by exact_mod_cast h₂) (Real.sqrt_nonneg _))

private lemma failure_of_cert (j n : ℕ) (hn : 1 ≤ n) (h : positiveCert j (delta j n)) :
    win (rounds j n) (weak j) (strong j n) < win (rounds j n+1) (weak j) (strong j n) := by
  have hd := eval_pos h
  rw [eval_delta _ _ hn] at hd
  exact sub_pos.mp (pos_of_mul_pos_right hd (sq_nonneg _))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem suggested_bound_counterexample :
    win 15 (weak 2) (strong 2 12) < win 16 (weak 2) (strong 2 12) := by
  apply failure_of_cert 2 12 (by decide)
  unfold delta raw winWeight mass
  simp only [Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

private lemma cutoff_lower_of_failure {j n N : ℕ} (h : ¬ success j n) (hc : IsCutoff j N) :
    n < N := by
  by_contra! hn
  exact h (hc.2.1 n hn)

theorem suggested_bound_false :
    ∀ N, IsCutoff 2 N → ¬ N < 3 * 2^2 := by
  intro N h
  have hf : ¬ success 2 12 := not_lt_of_gt suggested_bound_counterexample
  have := cutoff_lower_of_failure hf h
  omega

private lemma last_failure {j n : ℕ} (hn : 1 ≤ n) (h : positiveCert j (delta j n)) :
    ¬ success j n := not_lt_of_gt (failure_of_cert j n hn h)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem small_cutoff_lower_bounds :
    (∀ N, IsCutoff 2 N → 16 ≤ N) ∧
    (∀ N, IsCutoff 3 N → 31 ≤ N) ∧
    (∀ N, IsCutoff 4 N → 48 ≤ N) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro N h
  · exact cutoff_lower_of_failure (last_failure (j:=2) (n:=15) (by decide) (by
      unfold delta raw winWeight mass
      simp only [Nat.choose_eq_descFactorial_div_factorial]
      decide +kernel)) h
  · exact cutoff_lower_of_failure (last_failure (j:=3) (n:=30) (by decide) (by
      unfold delta raw winWeight mass
      simp only [Nat.choose_eq_descFactorial_div_factorial]
      decide +kernel)) h
  · exact cutoff_lower_of_failure (last_failure (j:=4) (n:=47) (by decide) (by
      unfold delta raw winWeight mass
      simp only [Nat.choose_eq_descFactorial_div_factorial]
      decide +kernel)) h


section Transition
variable {R : Type*} [CommRing R]

private lemma mass_zero (n : ℕ) (h t : R) : mass n 0 h t = t^n := by simp [mass]

private lemma mass_out (n k : ℕ) (h t : R) (hk : n < k) : mass n k h t = 0 := by
  simp [mass, Nat.choose_eq_zero_of_lt hk]

private lemma mass_step (n k : ℕ) (h t : R) :
    mass (n+1) (k+1) h t = t*mass n (k+1) h t + h*mass n k h t := by
  by_cases hk : k < n
  · have he : n-k = n-(k+1)+1 := by omega
    simp only [mass, Nat.choose_succ_succ, Nat.add_sub_add_right, Nat.cast_add]
    rw [he, pow_succ h, pow_succ t]
    ring
  · rcases eq_or_lt_of_le (le_of_not_gt hk) with rfl | hkn
    · simp [mass, pow_succ]
      ring
    · rw [mass_out _ _ _ _ (by omega), mass_out n (k+1) _ _ (by omega), mass_out n k _ _ hkn]
      ring

private lemma binomial_step_sum (n : ℕ) (h t : R) (F : ℕ → R) :
    ∑ k ∈ range (n+2), mass (n+1) k h t * F k =
      ∑ k ∈ range (n+1), mass n k h t * (t*F k + h*F (k+1)) := by
  have ht (k : ℕ) : mass (n+1) (k+1) h t * F (k+1) =
      t * (mass n (k+1) h t * F (k+1)) + h * (mass n k h t * F (k+1)) := by
    rw [mass_step]; ring
  rw [sum_range_succ', mass_zero]
  simp only [ht, sum_add_distrib, ← mul_sum]
  simp only [mul_add, sum_add_distrib]
  have h₁ : ∑ k ∈ range (n+1), mass n k h t * (t * F k) =
      t * ∑ k ∈ range (n+1), mass n k h t * F k := by
    rw [mul_sum]; exact sum_congr rfl (fun _ _ => by ring)
  have h₂ : ∑ k ∈ range (n+1), mass n k h t * (h * F (k+1)) =
      h * ∑ k ∈ range (n+1), mass n k h t * F (k+1) := by
    rw [mul_sum]; exact sum_congr rfl (fun _ _ => by ring)
  rw [h₁, h₂]
  have hf := sum_range_succ' (fun k => mass n k h t * F k) (n+1)
  rw [sum_range_succ, mass_out _ _ _ _ (Nat.lt_succ_self _), zero_mul, add_zero] at hf
  rw [hf, mass_zero, pow_succ]
  ring

private def below (n i : ℕ) (p : R) := ∑ k ∈ range i, mass n k p (1-p)
private def prev (n : ℕ) (p : R) : ℕ → R
  | 0 => 0
  | k+1 => mass n k p (1-p)

private lemma below_step (n i : ℕ) (p : R) :
    below (n+1) i p = below n i p - p * prev n p i := by
  induction i with
  | zero => simp [below, prev]
  | succ i ih =>
    simp only [below, sum_range_succ] at ih ⊢
    rw [ih]
    cases i with
    | zero => simp [prev, mass_zero, pow_succ]; ring
    | succ i => rw [mass_step]; simp only [prev]; ring

/-- Only a tie won in the last toss, or a one-point lead lost in that toss, can change a win. -/
theorem one_step (n : ℕ) (q p : ℝ) :
    win (n+1) q p - win n q p =
      q*(1-p) * (∑ k ∈ range (n+1), mass n k q (1-q) * mass n k p (1-p)) -
      (1-q)*p * (∑ k ∈ range (n+1), mass n k q (1-q) * prev n p k) := by
  change (∑ k ∈ range (n+2), mass (n+1) k q (1-q) * below (n+1) k p) -
    (∑ k ∈ range (n+1), mass n k q (1-q) * below n k p) = _
  rw [binomial_step_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro k hk
  simp only [below_step, prev]
  simp only [below, sum_range_succ]
  ring

end Transition

open Real MeasureTheory
open scoped Interval

/-- Arcsine moments, after the smooth substitution x=1−cos θ. -/
noncomputable def moment (K : ℝ) (m i : ℕ) : ℝ :=
  ∫ x in 0..π, (1-cos x)^i * (1-K*(1-cos x))^m

private lemma moment_pos (K : ℝ) (h₀ : 0 ≤ K) (h₁ : K < 1/2) (m i : ℕ) :
    0 < moment K m i := by
  apply intervalIntegral.integral_pos Real.pi_pos (by fun_prop)
  · intro x _
    have h := mul_le_mul_of_nonneg_left (show 1-cos x ≤ 2 by linarith [neg_one_le_cos x]) h₀
    exact mul_nonneg (pow_nonneg (sub_nonneg.mpr (cos_le_one _)) _) (pow_nonneg (by linarith) _)
  · refine ⟨π/2, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ?_⟩
    simp only [cos_pi_div_two, sub_zero, one_pow, mul_one, one_mul]
    exact pow_pos (by linarith) _

private lemma moment_lt_two (K : ℝ) (h₀ : 0 ≤ K) (h₁ : K < 1/2) (m i : ℕ) :
    moment K m (i+1) < 2*moment K m i := by
  unfold moment
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      Real.pi_pos (by fun_prop) (by fun_prop)
  · intro x _
    have hx : 1-cos x ≤ 2 := by linarith [neg_one_le_cos x]
    have ha : 0 ≤ 1-K*(1-cos x) := by linarith [mul_le_mul_of_nonneg_left hx h₀]
    have hm := mul_le_mul_of_nonneg_right hx
      (mul_nonneg (pow_nonneg (sub_nonneg.mpr (cos_le_one x)) i) (pow_nonneg ha m))
    rw [pow_succ]
    linarith
  · refine ⟨π/2, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ?_⟩
    simp only [cos_pi_div_two, sub_zero, one_pow, mul_one, one_mul]
    linarith [pow_pos (show 0 < 1-K by linarith) m]

/-- Integration by parts, including the boundary terms for i=0 and m=0. -/
theorem moment_recurrence (K : ℝ) (m i : ℕ) :
    (2*i+1 : ℝ)*moment K m i -
      ((i:ℝ)+1+(2*m+2*i+3)*K)*moment K m (i+1) +
      ((m:ℝ)+i+2)*K*moment K m (i+2) = 0 := by
  let g (s : ℕ) (x : ℝ) := (1-cos x)^s * (1-K*(1-cos x))^m
  let f (x : ℝ) := sin x * (1-cos x)^i * (1-K*(1-cos x))^(m+1)
  let f' (x : ℝ) := (2*i+1 : ℝ)*g i x -
      ((i:ℝ)+1+(2*m+2*i+3)*K)*g (i+1) x + ((m:ℝ)+i+2)*K*g (i+2) x
  have hd (x : ℝ) : HasDerivAt f (f' x) x := by
    have hy : HasDerivAt (fun z => 1-cos z) (sin x) x := by
      simpa using (hasDerivAt_cos x).const_sub 1
    have hz : HasDerivAt (fun z => 1-K*(1-cos z)) (-(K*sin x)) x := by
      simpa using (hy.const_mul K).const_sub 1
    have hh := ((hasDerivAt_sin x).mul (hy.pow i)).mul (hz.pow (m+1))
    apply hh.congr_deriv
    dsimp [f', g]
    cases i <;> simp only [Nat.cast_succ, Nat.cast_zero, pow_zero, Nat.succ_sub_one,
      zero_mul, zero_add, one_mul, mul_one, Nat.zero_sub, pow_succ] <;>
      ring_nf <;> rw [Real.sin_sq] <;> ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x (_ : x ∈ [[(0:ℝ),π]]) => hd x)
    (show IntervalIntegrable f' volume 0 π from
      (show Continuous f' by dsimp [f',g]; fun_prop).intervalIntegrable ..)
  dsimp [f', f] at hi
  simp only [sin_pi, sin_zero, zero_mul, sub_zero] at hi
  have hg (i : ℕ) : Continuous (g i) := by dsimp [g]; fun_prop
  rw [intervalIntegral.integral_add, intervalIntegral.integral_sub] at hi
  · simpa only [intervalIntegral.integral_const_mul, moment, g] using hi
  all_goals apply Continuous.intervalIntegrable; fun_prop

noncomputable def momentRatio (K : ℝ) (m i : ℕ) := moment K m (i+1) / moment K m i

def stepDen (K : ℝ) (m i : ℕ) (z : ℝ) :=
  (i:ℝ)+1+(2*m+2*i+3)*K-((m:ℝ)+i+2)*K*z

noncomputable def fractionStep (K : ℝ) (m i : ℕ) (z : ℝ) :=
  (2*i+1 : ℝ)/stepDen K m i z

private lemma den_lower {K z : ℝ} (m i : ℕ) (hK : 0 ≤ K) (hz : z ≤ 2) :
    (i:ℝ)+1-K ≤ stepDen K m i z := by
  unfold stepDen
  linarith [mul_le_mul_of_nonneg_left hz (show 0 ≤ ((m:ℝ)+i+2)*K by positivity)]

private lemma fraction_maps {K z : ℝ} (m i : ℕ) (hK : 0 < K) (hhalf : K < 1/2) (hz : z ≤ 2) :
    0 < fractionStep K m i z ∧ fractionStep K m i z < 2 := by
  have h := den_lower m i hK.le hz
  have hp : 0 < stepDen K m i z := by linarith [Nat.cast_nonneg (α:=ℝ) i]
  exact ⟨div_pos (by positivity) hp, (div_lt_iff₀ hp).2 (by linarith)⟩

private lemma fraction_mono {K z w : ℝ} (m i : ℕ) (hK : 0 < K) (hhalf : K < 1/2)
    (hzw : z < w) (hw : w ≤ 2) : fractionStep K m i z < fractionStep K m i w := by
  have hp : 0 < stepDen K m i w := by
    linarith [den_lower m i hK.le hw, Nat.cast_nonneg (α:=ℝ) i]
  apply div_lt_div_of_pos_left (by positivity) hp
  unfold stepDen
  linarith [mul_lt_mul_of_pos_left hzw (show 0 < ((m:ℝ)+i+2)*K by positivity)]

private lemma ratio_step {K : ℝ} (hK : 0 < K) (hhalf : K < 1/2) (m i : ℕ) :
    momentRatio K m i = fractionStep K m i (momentRatio K m (i+1)) := by
  have ha := moment_pos K hK.le hhalf m i
  have hb := moment_pos K hK.le hhalf m (i+1)
  have hc := moment_lt_two K hK.le hhalf m (i+1)
  have hs : momentRatio K m (i+1) ≤ 2 := le_of_lt ((div_lt_iff₀ hb).2 hc)
  have hd : 0 < stepDen K m i (momentRatio K m (i+1)) := by
    linarith [den_lower m i hK.le hs, Nat.cast_nonneg (α:=ℝ) i]
  apply (eq_div_iff hd.ne').2
  unfold momentRatio stepDen
  field_simp [ha.ne', hb.ne']
  nlinarith [moment_recurrence K m i]

noncomputable def approximant (K : ℝ) (m : ℕ) (terminal : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => terminal
  | d+1, i => fractionStep K m i (approximant K m terminal d (i+1))

private lemma approx_le_two {K z : ℝ} (hK : 0 < K) (hhalf : K < 1/2) (hz : z ≤ 2)
    (m d i : ℕ) : approximant K m z d i ≤ 2 := by
  induction d generalizing i with
  | zero => exact hz
  | succ d ih => exact (fraction_maps m i hK hhalf (ih (i+1))).2.le

/-- The two rational continued fractions bound the true ratio at every finite depth. -/
theorem continued_fraction_bounds {K : ℝ} (hK : 0 < K) (hhalf : K < 1/2) (m d i : ℕ) :
    approximant K m 0 d i < momentRatio K m i ∧
    momentRatio K m i < approximant K m 2 d i := by
  induction d generalizing i with
  | zero =>
    have hp := moment_pos K hK.le hhalf m i
    exact ⟨div_pos (moment_pos K hK.le hhalf m (i+1)) hp,
      (div_lt_iff₀ hp).2 (moment_lt_two K hK.le hhalf m i)⟩
  | succ d ih =>
    rw [ratio_step hK hhalf m i]
    have hb := ih (i+1)
    have ht := approx_le_two hK hhalf (le_refl (2:ℝ)) m d (i+1)
    exact ⟨fraction_mono m i hK hhalf hb.1 (hb.2.le.trans ht),
      fraction_mono m i hK hhalf hb.2 ht⟩


private def joint (n : ℕ) (q p : ℝ) (f : ℕ → ℕ → ℝ) :=
  ∑ i ∈ range (n+1), mass n i q (1-q) * ∑ k ∈ range (n+1), mass n k p (1-p) * f i k

private lemma joint_step (n : ℕ) (q p : ℝ) (f : ℕ → ℕ → ℝ) :
    joint (n+1) q p f = joint n q p (fun i k =>
      (1-q)*((1-p)*f i k+p*f i (k+1)) + q*((1-p)*f (i+1) k+p*f (i+1) (k+1))) := by
  unfold joint
  rw [binomial_step_sum]
  apply sum_congr rfl
  intro i _
  simp only [binomial_step_sum, mul_sum, mul_add, sum_add_distrib]
  ring_nf

private lemma joint_linear (n : ℕ) (q p a b c : ℝ) (f g h : ℕ → ℕ → ℝ) :
    joint n q p (fun i k => a*f i k + b*g i k + c*h i k) =
    a*joint n q p f + b*joint n q p g + c*joint n q p h := by
  simp only [joint, mul_sum, mul_add, sum_add_distrib, mul_left_comm]

private def level (d : ℤ) (i k : ℕ) : ℝ := if (i:ℤ)-k=d then 1 else 0
private def lead (n : ℕ) (q p : ℝ) (d : ℤ) := joint n q p (level d)
private def up (q p : ℝ) := q*(1-p)
private def down (q p : ℝ) := (1-q)*p
private def hold (q p : ℝ) := (1-q)*(1-p)+q*p

private lemma lead_step (n : ℕ) (q p : ℝ) (d : ℤ) :
    lead (n+1) q p d = hold q p * lead n q p d + up q p * lead n q p (d-1) +
        down q p * lead n q p (d+1) := by
  unfold lead
  rw [joint_step, ← joint_linear]
  congr 1
  funext i k
  have h₁ : level d (i+1) (k+1) = level d i k := by simp [level]
  have h₂ : level d (i+1) k = level (d-1) i k := by
    simp only [level, Nat.cast_add, Nat.cast_one]
    simp only [show ((i:ℤ)+1-k=d) ↔ (i:ℤ)-k=d-1 by omega]
  have h₃ : level d i (k+1) = level (d+1) i k := by
    simp only [level, Nat.cast_add, Nat.cast_one]
    simp only [show ((i:ℤ)-(k+1)=d) ↔ (i:ℤ)-k=d+1 by omega]
  rw [h₁, h₂, h₃]
  unfold up down hold
  ring

private lemma diagonal_leads (n : ℕ) (q p : ℝ) :
    lead n q p 0 = ∑ k ∈ range (n+1), mass n k q (1-q) * mass n k p (1-p) ∧
    lead n q p 1 = ∑ k ∈ range (n+1), mass n k q (1-q) * prev n p k := by
  constructor <;> unfold lead joint <;> apply sum_congr rfl <;> intro i hi <;> congr 1
  · have h (k : ℕ) : level 0 i k = if k=i then 1 else 0 := by
      simp only [level, show ((i:ℤ)-k=0) ↔ k=i by omega]
    simp [h, mul_ite, hi]
  · cases i with
    | zero =>
      have h (k : ℕ) : level 1 0 k = 0 := if_neg (by omega)
      simp [h, prev]
    | succ i =>
      have h (k : ℕ) : level 1 (i+1) k = if k=i then 1 else 0 := by
        simp only [level, Nat.cast_add, Nat.cast_one, show ((i:ℤ)+1-k=1) ↔ k=i by omega]
      have hi' : i ∈ range (n+1) := by have := mem_range.mp hi; exact mem_range.mpr (by omega)
      simp [h, mul_ite, hi', prev]

private noncomputable def spectrum (h a : ℝ) (n : ℕ) (d : ℤ) :=
  ∫ x in 0..π, cos ((d:ℝ)*x)*(h+2*a*cos x)^n

private lemma spectrum_zero (h a : ℝ) (d : ℤ) :
    spectrum h a 0 d = if d=0 then π else 0 := by
  unfold spectrum
  split_ifs with hd
  · simp [hd]
  · have hd' : (d:ℝ) ≠ 0 := by exact_mod_cast hd
    simp only [pow_zero, mul_one]
    have h₁ := intervalIntegral.integral_comp_mul_left
      (f:=cos) (a:=(0:ℝ)) (b:=π) (c:=(d:ℝ)) hd'
    simpa [integral_cos, sin_int_mul_pi] using h₁

private lemma spectrum_step (h a : ℝ) (n : ℕ) (d : ℤ) :
    spectrum h a (n+1) d = h*spectrum h a n d + a*spectrum h a n (d-1) +
        a*spectrum h a n (d+1) := by
  unfold spectrum
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add,
    ← intervalIntegral.integral_add]
  · apply intervalIntegral.integral_congr
    intro x _
    push_cast
    rw [sub_mul, add_mul, one_mul, cos_sub, cos_add, pow_succ]
    ring
  all_goals apply Continuous.intervalIntegrable; fun_prop

/-- Tilting the trinomial lead walk makes the two nonzero steps equiprobable.
Cosine orthogonality at n=0 and the three-term transition identify every Fourier mode. -/
private theorem lead_spectrum (q p r a : ℝ) (hr : 0 < r)
    (hu : up q p = a*r) (hd : down q p * r = a) (n : ℕ) (d : ℤ) :
    lead n q p d * π = r^d * spectrum (hold q p) a n d := by
  induction n generalizing d with
  | zero =>
    rw [spectrum_zero]
    by_cases ht : d=0
    · simp [ht, lead, joint, mass, level]
    · simp [ht, Ne.symm ht, lead, joint, mass, level]
  | succ n ih =>
    rw [lead_step, add_mul, add_mul, mul_assoc, mul_assoc, mul_assoc, ih, ih, ih, spectrum_step,
      zpow_sub_one₀ hr.ne', zpow_add_one₀ hr.ne', hu]
    rw [← hd]
    field_simp [hr.ne']

private lemma spectrum_moments (h a : ℝ) (hc : 0 < h+2*a) (n : ℕ) :
    spectrum h a n 0 = (h+2*a)^n * moment (2*a/(h+2*a)) n 0 ∧
    spectrum h a n 1 = (h+2*a)^n * (moment (2*a/(h+2*a)) n 0 - moment (2*a/(h+2*a)) n 1) := by
  have hf (x : ℝ) : h+2*a*cos x = (h+2*a) * (1-(2*a/(h+2*a))*(1-cos x)) := by
    field_simp [hc.ne']; ring
  constructor
  · unfold spectrum moment
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    simp [hf x, mul_pow]
  · unfold spectrum moment
    rw [← intervalIntegral.integral_sub, ← intervalIntegral.integral_const_mul]
    · apply intervalIntegral.integral_congr
      intro x _
      simp only [Int.cast_one, one_mul, pow_zero, pow_one, hf x, mul_pow]
      ring
    all_goals apply Continuous.intervalIntegrable; fun_prop

/-- Exact sign equivalence between the independent-binomial game and its moment ratio.
The hypotheses specify r²=U/D, a=Dr and K=2a/(H+2a), where U,D,H are the three step probabilities. -/
theorem win_decreases_iff (n : ℕ) (q p r a K : ℝ) (hr : 0 < r) (ha : 0 < a)
    (hu : q*(1-p)=a*r) (hd : ((1-q)*p)*r=a)
    (hc : 0 < (1-q)*(1-p)+q*p+2*a) (hK : K=2*a/((1-q)*(1-p)+q*p+2*a))
    (h₀ : 0 < K) (hhalf : K < 1/2) :
    win (n+1) q p < win n q p ↔ momentRatio K n 0 < 1-r := by
  have hs := spectrum_moments (hold q p) a hc n
  change K=2*a/(hold q p+2*a) at hK
  rw [← hK] at hs
  have ht := lead_spectrum q p r a hr hu hd n 0
  have hl := lead_spectrum q p r a hr hu hd n 1
  rw [hs.1, zpow_zero, one_mul] at ht
  rw [hs.2, zpow_one] at hl
  obtain ⟨he, hf⟩ := diagonal_leads n q p
  have hwin := one_step n q p
  rw [← he, ← hf] at hwin
  have hsign : (win (n+1) q p-win n q p)*π =
      a*(hold q p+2*a)^n * (moment K n 1 - (1-r)*moment K n 0) := by
    rw [hwin, sub_mul, mul_assoc (q*(1-p)), mul_assoc ((1-q)*p), ht, hl, hu]
    linear_combination (norm := ring) -((hold q p+2*a)^n *
      (moment K n 0-moment K n 1)) * hd
  have hp : 0 < a*(hold q p+2*a)^n := mul_pos ha (pow_pos hc _)
  have hm := moment_pos K h₀.le hhalf n 0
  rw [← sub_neg, ← mul_lt_mul_iff_left₀ Real.pi_pos, zero_mul, hsign,
    ← mul_zero (a*(hold q p+2*a)^n), mul_lt_mul_iff_right₀ hp, sub_neg, momentRatio, div_lt_iff₀ hm]


namespace Certificate

/-- Dense coefficient lists keep the polynomial sign certificates kernel-computable. -/
def plus {A : Type*} [Add A] : List A → List A → List A
  | [], ys => ys
  | x::xs, [] => x::xs
  | x::xs, y::ys => (x+y)::plus xs ys

def times {A : Type*} [CommRing A] : List A → List A → List A
  | [], _ => []
  | x::xs, ys => plus (ys.map (x*·)) (0::times xs ys)

def value {A : Type*} [CommRing A] (f : A →+* ℝ) (z : ℝ) : List A → ℝ
  | [] => 0
  | x::xs => f x+z*value f z xs

variable {A : Type*} [CommRing A]

private lemma value_plus (f : A →+* ℝ) (z : ℝ) (P Q : List A) :
    value f z (plus P Q) = value f z P + value f z Q := by
  induction P generalizing Q with
  | nil => simp [value,plus]
  | cons x xs ih =>
    cases Q with
    | nil => simp [value,plus]
    | cons y ys => simp only [plus,value,map_add,ih]; ring

private lemma value_scale (f : A →+* ℝ) (z : ℝ) (x : A) (P : List A) :
    value f z (P.map (x*·)) = f x * value f z P := by
  induction P with
  | nil => simp [value]
  | cons p ps ih => simp only [List.map_cons,value,map_mul,ih]; ring

private lemma value_times (f : A →+* ℝ) (z : ℝ) (P Q : List A) :
    value f z (times P Q) = value f z P * value f z Q := by
  induction P with
  | nil => simp [times,value]
  | cons p ps ih => simp only [times,value_plus,value_scale,value,map_zero,zero_add,ih]; ring

def pq (V B C : List A) (e : A) : ℕ → ℕ → List A × List A
  | 0, _ => ([e], [1])
  | d+1, i =>
    let (p,q) := pq V B C e d (i+1)
    let l := plus (V.map (((i+1:ℕ):A)*·)) (plus (C.map (2*·)) (B.map (((2*i+3:ℕ):A)*·)))
    let r := plus C (B.map (((i+2:ℕ):A)*·))
    ((times V q).map (((2*i+1:ℕ):A)*·), plus (times l q) ((times r p).map ((-1)*·)))

private theorem pq_evaluates (f : A →+* ℝ) (z K : ℝ) (m : ℕ) (V B C : List A) (e : A)
    (hE : f e ≤ 2) (hK : 0 < K) (hhalf : K < 1/2) (hV : 0 < value f z V)
    (hB : value f z B = K*value f z V) (hC : value f z C = (m:ℝ)*K*value f z V)
    (d i : ℕ) :
    0 < value f z (pq V B C e d i).2 ∧
    value f z (pq V B C e d i).1 =
      value f z (pq V B C e d i).2 * approximant K m (f e) d i := by
  induction d generalizing i with
  | zero => simp [pq, value, approximant]
  | succ d ih =>
    let T := pq V B C e d (i+1)
    have ht := ih (i+1)
    change 0 < value f z T.2 ∧ value f z T.1 = value f z T.2 * _ at ht
    let u := approximant K m (f e) d (i+1)
    have hu : u ≤ 2 := approx_le_two hK hhalf hE _ _ _
    have hd : 0 < stepDen K m i u := by linarith [den_lower m i hK.le hu, Nat.cast_nonneg (α:=ℝ) i]
    have hF : value f z (pq V B C e (d+1) i).2 = value f z V * value f z T.2 * stepDen K m i u := by
      unfold T u
      simp only [pq, value_plus, value_times, value_scale, map_natCast, map_ofNat, map_neg, map_one, hB, hC]
      rw [show value f z (pq V B C e d (i+1)).1 = _ from ht.2]
      unfold stepDen
      push_cast
      ring
    rw [hF]
    refine ⟨mul_pos (mul_pos hV ht.1) hd, ?_⟩
    simp only [pq, value_scale, value_times, map_natCast, approximant]
    change _ = _ * fractionStep K m i u
    unfold fractionStep
    push_cast
    field_simp [hd.ne']
    ring

private def firstN : List (Zsqrtd (rad 1)) := [2,1]
private def firstH : List (Zsqrtd (rad 1)) := [5,1]
private def firstY : Zsqrtd (rad 1) := ⟨3,-2⟩
private def diff (a b : List A) := plus a (b.map ((-1)*·))
private def firstV :=
  let s := plus firstN (firstH.map (firstY*·))
  times (times s s) (diff (times firstH firstH) (times firstN firstN))
private def firstB :=
  (times (times firstN firstH) (diff (times firstH firstH) (times firstN firstN))).map ((2*firstY)*·)
private def firstC :=
  times (times firstN firstH)
    (plus (times firstN firstN) ((times firstH firstH).map ((2*firstY+firstY^2)*·)))
private def firstTest :=
  let pair := pq firstV firstB firstC 2 24 0
  diff (times (diff firstH firstN) pair.2) (times firstH pair.1)

private def allGood {j : ℕ} (P : List (Zsqrtd (rad j))) : Bool :=
  P.all (fun a => decide (a=0 ∨ positiveCert j a)) &&
  P.any (fun a => decide (positiveCert j a))

private lemma allGood_pos {j : ℕ} (P : List (Zsqrtd (rad j))) (hp : allGood P = true)
    {z : ℝ} (hz : 0 < z) : 0 < value (eval j) z P := by
  have hgood : ∀ a ∈ P, 0 ≤ eval j a := by
    have h := (Bool.and_eq_true_iff.mp hp).1
    intro a ha
    have hw := List.all_eq_true.mp h a ha
    rcases of_decide_eq_true hw with rfl | hpos
    · simp
    · exact (eval_pos hpos).le
  have hex : ∃ a ∈ P, 0 < eval j a := by
    obtain ⟨a, ha, hh⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp hp).2
    exact ⟨a, ha, eval_pos (of_decide_eq_true hh)⟩
  clear hp
  have haux (Q : List (Zsqrtd (rad j))) (hh : ∀ a ∈ Q, 0 ≤ eval j a) :
      0 ≤ value (eval j) z Q := by
    induction Q with
    | nil => simp [value]
    | cons a q ih => exact add_nonneg (hh a (by simp)) (mul_nonneg hz.le (ih (by grind)))
  induction P with
  | nil => simp at hex
  | cons a q ih =>
    obtain ⟨b,hb,hs⟩ := hex
    rcases List.mem_cons.mp hb with rfl | hq
    · exact add_pos_of_pos_of_nonneg hs (mul_nonneg hz.le (haux q (by grind)))
    · exact add_pos_of_nonneg_of_pos (hgood _ (by simp)) (mul_pos hz (ih (by grind) ⟨b,hq,hs⟩))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
private theorem firstTest_verified : allGood firstTest = true := by decide +kernel

private theorem first_fraction (m : ℕ) (K z r y : ℝ) (hz : 0 < z) (hr : 0 < r) (hr' : r < 1)
    (hy : 0 < y) (hY : eval 1 firstY = y) (hK : 0 < K) (hhalf : K < 1/2)
    (hN : 2+z = r*(5+z)) (hk : K*(r+y)^2 = 2*y*r)
    (hm : 2*(m:ℝ)*y*(1-r^2) = r^2 + 2*y + y^2) :
    momentRatio K m 0 < 1-r := by
  let H := 5+z
  have hH : 0 < H := by dsimp [H]; linarith
  have nval : value (eval 1) z firstN = r*H := by simpa [firstN,value,H,map_ofNat] using hN
  have hval : value (eval 1) z firstH = H := by simp [firstH,value,H,map_ofNat]
  have hv : value (eval 1) z firstV = (r+y)^2*(1-r^2)*H^4 := by
    simp only [firstV,diff,value_times,value_plus,value_scale,map_neg,map_one,nval,hval,hY]; ring
  have vb : value (eval 1) z firstB = K*value (eval 1) z firstV := by
    simp only [firstB,diff,value_times,value_plus,value_scale,map_mul,map_ofNat,map_neg,map_one,nval,hval,hY,hv]
    linear_combination (norm := ring) -(1-r^2)*H^4*hk
  have vc : value (eval 1) z firstC = (m:ℝ)*K*value (eval 1) z firstV := by
    simp only [firstC,value_times,value_plus,value_scale,map_add,map_mul,map_ofNat,map_pow,nval,hval,hY,hv]
    linear_combination (norm := ring) -(m:ℝ)*(1-r^2)*H^4*hk - r*H^4*hm
  have hvpos : 0 < value (eval 1) z firstV := by
    rw [hv]
    have : 0 < 1-r^2 := by nlinarith [mul_pos (sub_pos.mpr hr') (show 0 < 1+r by linarith)]
    positivity
  have hpair := pq_evaluates (eval 1) z K m firstV firstB firstC 2 (by rw [map_ofNat])
    hK hhalf hvpos vb vc 24 0
  let pair := pq firstV firstB firstC 2 24 0
  change 0 < value (eval 1) z pair.2 ∧ value (eval 1) z pair.1 =
    value (eval 1) z pair.2 * approximant K m ((eval 1) 2) 24 0 at hpair
  obtain ⟨hq,hp⟩ := hpair
  rw [map_ofNat] at hp
  have hs := allGood_pos firstTest firstTest_verified hz
  change 0 < value (eval 1) z (diff (times (diff firstH firstN) pair.2) (times firstH pair.1)) at hs
  simp only [diff,value_plus,value_times,value_scale,map_neg,map_one,hval,nval,hp] at hs
  apply (continued_fraction_bounds hK hhalf m 24 0).2.trans
  have hw : 0 < H*value (eval 1) z pair.2 * (1-r-approximant K m 2 24 0) := by linarith only [hs]
  linarith [pos_of_mul_pos_right hw (mul_pos hH hq).le]

end Certificate

private theorem first_game (n : ℕ) (hn : 1 ≤ n) : success 1 n := by
  let q := weak 1
  let p := strong 1 n
  let m := rounds 1 n
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hm : m = n+1 := by dsimp [m,rounds]
  have hw : q = (1-√(1/2))/2 := by norm_num [q,weak]
  have hrt := Real.sq_sqrt (show (0:ℝ) ≤ 1/2 by norm_num)
  have hq : 1/7 < q ∧ q < 1/6 := by
    rw [hw]
    constructor <;> nlinarith [Real.sqrt_nonneg (1/2:ℝ)]
  have hp : p = q+1/(2*(n:ℝ)+1) := by
    dsimp [p,strong,q]
    congr 2
    push_cast
    ring
  have hdpos : 0 < 2*(n:ℝ)+1 := by positivity
  have hδ : (p-q)*(2*(n:ℝ)+1)=1 := by rw [hp]; field_simp [hdpos.ne']; ring
  have hpq : q < p := by rw [hp]; linarith [one_div_pos.mpr hdpos]
  have hp' : p < 1/2 := by
    have hsmall : 1/(2*(n:ℝ)+1) ≤ 1/3 := by apply (div_le_div_iff₀ hdpos (by norm_num)).2; linarith
    linarith [hq.2]
  let y := q/(1-q)
  have hy : 0 < y := div_pos (by linarith [hq.1]) (by linarith [hq.2])
  have hy' : y < 1/5 := (div_lt_iff₀ (by linarith [hq.2])).2 (by linarith [hq.2])
  have hyq : y*(1-q)=q := div_mul_cancel₀ _ (by linarith [hq.2])
  have hY : eval 1 Certificate.firstY = y := by
    rw [eval_eq]
    norm_num [Certificate.firstY,rad]
    change (3:ℝ) + -(2*√2) = q/(1-q)
    apply (eq_div_iff (by linarith [hq.2])).2
    rw [hw]
    have ht : √(1/2:ℝ) = √2/2 := by
      apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
      nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
    rw [ht]
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  let D := (1-q)*p
  let U := q*(1-p)
  have hd : 0 < D := mul_pos (by linarith [hq.2]) (by linarith [hq.1])
  have hu : 0 < U := mul_pos (by linarith [hq.1]) (by linarith)
  let r := √(U/D)
  have hr : 0 < r := sqrt_pos.mpr (div_pos hu hd)
  have hrs : r^2*D=U := by dsimp [r]; rw [sq_sqrt (div_pos hu hd).le, div_mul_cancel₀ _ hd.ne']
  have hr' : r < 1 := by
    have hh : U < D := by dsimp [U,D]; linarith
    have hb : r^2 < 1 := by rw [show r^2=U/D from sq_sqrt (div_pos hu hd).le]; exact (div_lt_one hd).2 hh
    nlinarith
  have hrmin : 2/5 < r := by
    have hl : 4/25*D < U := by
      dsimp [D,U]
      nlinarith [mul_pos (show 0 < q-1/7 by linarith [hq.1]) (show 0 < 1-p by linarith),
        mul_pos (show 0 < 1/2-p by linarith) (show 0 < 1-q by linarith [hq.2])]
    have hs : 4/25 < r^2 := (mul_lt_mul_iff_left₀ hd).mp (hrs.symm ▸ hl)
    nlinarith
  let a := D*r
  have ha : 0 < a := mul_pos hd hr
  have hur : U=a*r := by dsimp [a]; linarith only [hrs]
  have hqform : q = y/(1+y) := (eq_div_iff (by positivity)).2 (by linarith only [hyq])
  have hpform : p = y/(r^2+y) := by
    apply (eq_div_iff (by positivity)).2
    have hs := hrs
    dsimp [D,U] at hs
    apply (mul_right_inj' (show 1-q ≠ 0 by linarith [hq.2])).mp
    linear_combination (norm:=ring) hs + (p-1)*hyq
  have hmass : 2*(m:ℝ)*y*(1-r^2) = r^2+2*y+y^2 := by
    rw [hm, Nat.cast_add, Nat.cast_one]
    rw [hpform,hqform] at hδ
    field_simp [show 1+y ≠ 0 by positivity, show r^2+y ≠ 0 by positivity] at hδ
    linarith only [hδ]
  let K := 2*y*r/(r+y)^2
  have hk : K*(r+y)^2=2*y*r := div_mul_cancel₀ _ (by positivity)
  have hK : 0 < K := by dsimp [K]; positivity
  have hhalf : K < 1/2 := by
    apply (div_lt_iff₀ (by positivity)).2
    nlinarith [sq_pos_of_pos (show 0 < r-y by linarith)]
  have hc : 0 < (1-q)*(1-p)+q*p+2*a := by
    have h₁ : 0 < (1-q)*(1-p) := mul_pos (by linarith [hq.2]) (by linarith)
    have h₂ : 0 < q*p := mul_pos (by linarith [hq.1]) (by linarith [hq.1])
    linarith
  have hKform : K=2*a/((1-q)*(1-p)+q*p+2*a) := by
    apply (eq_div_iff hc.ne').2
    dsimp [a,D]
    rw [hqform,hpform]
    field_simp [show 1+y ≠ 0 by positivity, show r^2+y ≠ 0 by positivity]
    linear_combination (norm:=ring) hk
  apply (win_decreases_iff m q p r a K hr ha hur rfl hc hKform hK hhalf).2
  let z := (5*r-2)/(1-r)
  have hz : 0 < z := div_pos (by linarith) (by linarith)
  have hnz : 2+z = r*(5+z) := by dsimp [z]; field_simp [show 1-r ≠ 0 by linarith]; ring
  exact Certificate.first_fraction m K z r y hz hr hr' hy hY hK hhalf hnz hk hmass

/-- The open question following Corollary 9.15 in the journal version. -/
theorem first_cutoff : IsCutoff 1 1 :=
  ⟨le_rfl, first_game, fun _k hk hlt => False.elim ((not_lt_of_ge hk) hlt)⟩



namespace Certificate

variable {A : Type*} [CommRing A]

private def odds (j : ℕ) : Zsqrtd (rad j) := ⟨2*(j:ℤ)+1,-2⟩
private def linePoly (j l u : ℕ) : List (Zsqrtd (rad j)) := [l,u]
private def winV (N H : List A) (Y : A) :=
  let S := plus N (H.map (Y*·))
  times (times S S) (diff (times H H) (times N N))
private def winB (N H : List A) (Y : A) :=
  (times (times N H) (diff (times H H) (times N N))).map ((2*Y)*·)
private def winC (N H : List A) (Y : A) (j : ℕ) :=
  times (times N H)
    (plus ((plus (times N N) ((times H H).map (Y*·))).map ((1+Y)*·))
      ((diff (times H H) (times N N)).map (((2*(j:A)-1)*Y)*·)))

private def testWindow (j l u b : ℕ) (upper : Bool) : List (Zsqrtd (rad j)) :=
  let N := linePoly j l u
  let H := linePoly j b b
  let Y := odds j
  let pair := pq (winV N H Y) (winB N H Y) (winC N H Y j) (if upper then 2 else 0) 24 0
  let S := diff (times (diff H N) pair.2) (times H pair.1)
  if upper then S else S.map ((-1)*·)

private lemma signed_value (f : A →+* ℝ) (z : ℝ) (s : Bool) (P : List A)
    (h : 0 < value f z (if s then P else P.map ((-1)*·))) :
    (if s then 0 < value f z P else value f z P < 0) := by
  cases s with
  | false =>
    change 0 < value f z (P.map ((-1)*·)) at h
    rw [value_scale,map_neg,map_one,neg_one_mul,neg_pos] at h
    exact h
  | true => exact h

private lemma bracket_choice (s : Bool) (c L U v t : ℝ)
    (h : if s then 0 < c*(t-(if s then U else L)) else c*(t-(if s then U else L)) < 0)
    (hc : 0 < c) (hv : L<v ∧ v<U) : if s then v<t else t<v := by
  cases s
  · change c*(t-L) < 0 at h
    have := neg_of_mul_neg_right h hc.le
    exact lt_trans (by linarith) hv.1
  · change 0 < c*(t-U) at h
    have := pos_of_mul_pos_right h hc.le
    exact hv.2.trans (by linarith)

private theorem window_sign (j m l u b : ℕ) (upper : Bool)
    (K z r y : ℝ) (hz : 0 < z) (hr : 0 < r) (hr' : r < 1)
    (hy : 0 < y) (hY : eval j (odds j) = y) (hK : 0 < K) (hhalf : K < 1/2)
    (hb : 0 < b) (hN : (l:ℝ)+u*z = r*((b:ℝ)+b*z))
    (hk : K*(r+y)^2 = 2*y*r)
    (hm : 2*(m:ℝ)*y*(1-r^2) = (1+y)*(r^2+y)+(2*(j:ℝ)-1)*y*(1-r^2))
    (hc : allGood (testWindow j l u b upper) = true) :
    if upper then momentRatio K m 0 < 1-r else 1-r < momentRatio K m 0 := by
  let H := linePoly j b b
  let N := linePoly j l u
  let Y := odds j
  let T : ℝ := (b:ℝ)+b*z
  have hT : 0 < T := by dsimp [T]; positivity
  have nval : value (eval j) z N = r*T := by simpa [N,linePoly,value,T,mul_comm] using hN
  have hval : value (eval j) z H = T := by simp [H,linePoly,value,T,mul_comm]
  let V := winV N H Y
  let B := winB N H Y
  let C := winC N H Y j
  have hv : value (eval j) z V = (r+y)^2*(1-r^2)*T^4 := by
    simp only [V,winV,diff,value_times,value_plus,value_scale,map_neg,map_one,nval,hval,
      show (eval j) Y=y from hY]; ring
  have vb : value (eval j) z B = K*value (eval j) z V := by
    simp only [B,winB,diff,value_times,value_plus,value_scale,map_mul,map_ofNat,map_neg,map_one,nval,hval,
      show (eval j) Y=y from hY,hv]
    linear_combination (norm := ring) -(1-r^2)*T^4*hk
  have vc : value (eval j) z C = (m:ℝ)*K*value (eval j) z V := by
    simp only [C,winC,diff,value_times,value_plus,value_scale,map_mul,map_sub,map_natCast,
      map_neg,map_one,map_add,map_ofNat,nval,hval,show (eval j) Y=y from hY,hv]
    linear_combination (norm := ring) -(m:ℝ)*(1-r^2)*T^4*hk - r*T^4*hm
  have hvpos : 0 < value (eval j) z V := by
    rw [hv]
    have : 0 < 1-r^2 := by nlinarith [mul_pos (sub_pos.mpr hr') (show 0 < 1+r by linarith)]
    positivity
  let e : Zsqrtd (rad j) := if upper then 2 else 0
  have he : eval j e ≤ 2 := by cases upper <;> simp [e,map_ofNat]
  let pair := pq V B C e 24 0
  obtain ⟨hq,hp⟩ := pq_evaluates (eval j) z K m V B C e he hK hhalf hvpos vb vc 24 0
  change 0 < value (eval j) z pair.2 at hq
  change value (eval j) z pair.1 = value (eval j) z pair.2 * approximant K m ((eval j) e) 24 0 at hp
  let S := diff (times (diff H N) pair.2) (times H pair.1)
  have hS : value (eval j) z S = T*value (eval j) z pair.2 * (1-r-approximant K m ((eval j) e) 24 0) := by
    simp only [S,diff,value_plus,value_times,value_scale,map_neg,map_one,hval,nval,hp]; ring
  have hs := allGood_pos _ hc hz
  change 0 < value (eval j) z (if upper then S else S.map ((-1)*·)) at hs
  have hev : (eval j) e = if upper then (2:ℝ) else 0 := by
    dsimp only [e]
    split <;> simp only [map_ofNat,map_zero]
  rw [hev] at hS
  have hfac : 0 < T*value (eval j) z pair.2 := mul_pos hT hq
  have hnum := signed_value (eval j) z upper S hs
  have pick : approximant K m (if upper then 2 else 0) 24 0 =
      if upper then approximant K m 2 24 0 else approximant K m 0 24 0 := by split <;> rfl
  rw [hS,pick] at hnum
  exact bracket_choice upper _ _ _ _ _ hnum hfac (continued_fraction_bounds hK hhalf m 24 0)

end Certificate

private structure Frame (j n : ℕ) where
  r : ℝ
  y : ℝ
  K : ℝ
  hr : 0 < r
  hr' : r < 1
  hy : 0 < y
  hY : eval j (Certificate.odds j) = y
  hK : 0 < K
  hhalf : K < 1/2
  hk : K*(r+y)^2=2*y*r
  hm : 2*(rounds j n:ℝ)*y*(1-r^2) = (1+y)*(r^2+y)+(2*(j:ℝ)-1)*y*(1-r^2)
  hd : 0 < (1-weak j)*strong j n
  hr2 : r^2*((1-weak j)*strong j n) = weak j*(1-strong j n)
  win_iff : success j n ↔ momentRatio K (rounds j n) 0 < 1-r
  win_reverse : 1-r < momentRatio K (rounds j n) 0 → ¬success j n

private noncomputable def makeFrame (j n : ℕ) (hj : 1 ≤ j) (hn : 1 ≤ n) : Frame j n := by
  let q := weak j
  let p := strong j n
  let m := rounds j n
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hm : (m:ℝ) = n+2*(j:ℝ)-1 := by dsimp [m,rounds]; rw [Nat.cast_sub (by omega)]; push_cast; ring
  let s := √((j:ℝ)/((j:ℝ)+1))
  have hs : s^2 = (j:ℝ)/((j:ℝ)+1) := sq_sqrt (by positivity)
  have hs' : s^2*((j:ℝ)+1) = j := by rw [hs]; field_simp
  have hs0 : 0 ≤ s := sqrt_nonneg _
  have hs2 : (1:ℝ)/2 ≤ s^2 ∧ s^2 < 1 := by
    rw [hs]; exact ⟨(le_div_iff₀ (by positivity)).2 (by linarith), (div_lt_one (by positivity)).2 (by linarith)⟩
  have hq : 0 < q ∧ q < 1/6 := by change 0 < (1-s)/2 ∧ (1-s)/2 < 1/6; constructor <;> nlinarith [hs2.1,hs2.2]
  let gap := 2*(n:ℝ)+2*j-1
  have hgap : 3 ≤ gap := by dsimp [gap]; linarith
  have hgap' : 0 < gap := by linarith
  have hpq : q < p := by change q < q+1/gap; linarith [one_div_pos.mpr hgap']
  have hp : p < 1/2 := by
    have ht : 1/gap ≤ 1/3 := (div_le_div_iff₀ hgap' (by norm_num)).2 (by linarith)
    change q+1/gap < 1/2
    linarith [hq.2]
  have hδ : (p-q)*gap=1 := by change (q+1/gap-q)*gap=1; field_simp [hgap'.ne']; ring
  let y := q/(1-q)
  have hy : 0 < y := div_pos hq.1 (by linarith [hq.2])
  have hy' : y < 1 := (div_lt_one (by linarith [hq.2])).2 (by linarith [hq.2])
  have hyq : y*(1-q)=q := div_mul_cancel₀ _ (by linarith [hq.2])
  have hY : eval j (Certificate.odds j)=y := by
    rw [eval_eq]
    dsimp [Certificate.odds,rad,y]
    push_cast
    have ht : √((j:ℝ)*((j:ℝ)+1)) = s*((j:ℝ)+1) := by
      apply (sq_eq_sq₀ (sqrt_nonneg _) (by positivity)).mp
      rw [sq_sqrt (by positivity),mul_pow,hs]
      field_simp
    rw [ht]
    change _ = (1-s)/2/(1-(1-s)/2)
    apply (eq_div_iff (show 1-(1-s)/2 ≠ 0 by linarith)).2
    nlinarith only [hs']
  let D := (1-q)*p
  let U := q*(1-p)
  have hd : 0 < D := mul_pos (by linarith [hq.2]) (by linarith [hq.1])
  have hu : 0 < U := mul_pos hq.1 (by linarith)
  let r := √(U/D)
  have hr : 0 < r := sqrt_pos.mpr (div_pos hu hd)
  have hrs : r^2*D=U := by dsimp [r]; rw [sq_sqrt (div_pos hu hd).le, div_mul_cancel₀ _ hd.ne']
  have hr' : r < 1 := by
    have hh : U < D := by dsimp [U,D]; linarith
    have hb : r^2 < 1 := by rw [show r^2=U/D from sq_sqrt (div_pos hu hd).le]; exact (div_lt_one hd).2 hh
    nlinarith
  have hry : y < r := by
    have hl : y*D < U := by dsimp [D,U]; rw [← mul_assoc,hyq]; nlinarith [mul_pos hq.1 (show 0 < 1-2*p by linarith)]
    have hs₂ : y < r^2 := (mul_lt_mul_iff_left₀ hd).mp (hrs.symm ▸ hl)
    nlinarith [mul_pos hr (sub_pos.mpr hr')]
  let a := D*r
  have ha : 0 < a := mul_pos hd hr
  have hur : U=a*r := by dsimp [a]; linarith only [hrs]
  have hqform : q = y/(1+y) := (eq_div_iff (by positivity)).2 (by linarith only [hyq])
  have hpform : p = y/(r^2+y) := by
    apply (eq_div_iff (by positivity)).2
    have hs₃ := hrs
    dsimp [D,U] at hs₃
    apply (mul_right_inj' (show 1-q ≠ 0 by linarith [hq.2])).mp
    linear_combination (norm:=ring) hs₃ + (p-1)*hyq
  have hmass : 2*(m:ℝ)*y*(1-r^2) = (1+y)*(r^2+y)+(2*(j:ℝ)-1)*y*(1-r^2) := by
    rw [hm]
    rw [hpform,hqform] at hδ
    dsimp [gap] at hδ
    field_simp [show 1+y ≠ 0 by positivity, show r^2+y ≠ 0 by positivity] at hδ
    linarith only [hδ]
  let K := 2*y*r/(r+y)^2
  have hk : K*(r+y)^2=2*y*r := div_mul_cancel₀ _ (by positivity)
  have hK : 0 < K := by dsimp [K]; positivity
  have hhalf : K < 1/2 := by
    apply (div_lt_iff₀ (by positivity)).2
    nlinarith [sq_pos_of_pos (sub_pos.mpr hry)]
  have hc : 0 < (1-q)*(1-p)+q*p+2*a := by
    have h₁ : 0 < (1-q)*(1-p) := mul_pos (by linarith [hq.2]) (by linarith)
    have h₂ : 0 < q*p := mul_pos hq.1 (by linarith [hq.1])
    linarith
  have hKform : K=2*a/((1-q)*(1-p)+q*p+2*a) := by
    apply (eq_div_iff hc.ne').2
    dsimp [a,D]
    rw [hqform,hpform]
    field_simp [show 1+y ≠ 0 by positivity, show r^2+y ≠ 0 by positivity]
    linear_combination (norm:=ring) hk
  have hw := win_decreases_iff m q p r a K hr ha hur rfl hc hKform hK hhalf
  exact ⟨r,y,K,hr,hr',hy,hY,hK,hhalf,hk,hmass,hd,hrs,hw, fun h h' => (not_lt_of_gt h) (hw.mp h')⟩

private def pointTest (j n l b : ℕ) : Zsqrtd (rad j) :=
  let c : Zsqrtd (rad j) := den j n
  let q := weakNum j n
  let p := strongNum j n
  (b : Zsqrtd (rad j))^2*q*(c-p) - (l : Zsqrtd (rad j))^2*(c-q)*p

private noncomputable def realTest (j n l b : ℕ) : ℝ :=
  (b:ℝ)^2*(weak j*(1-strong j n)) - (l:ℝ)^2*((1-weak j)*strong j n)

private lemma point_formula (j n l b : ℕ) (hn : 1 ≤ n) :
    eval j (pointTest j n l b) = (den j n : ℝ)^2 * realTest j n l b := by
  have h := bias_scaled j n hn
  simp only [pointTest,map_sub,map_mul,map_pow,map_natCast,map_intCast,h.1,h.2,realTest]
  ring

private lemma test_mono (j k n l b : ℕ) (hj : 1 ≤ j) (hk : 1 ≤ k) (hn : k ≤ n) :
    realTest j k l b ≤ realTest j n l b := by
  have hd : 0 < 2*(k:ℝ)+2*j-1 := by
    have : (1:ℝ) ≤ k := by exact_mod_cast hk
    linarith [Nat.cast_nonneg (α:=ℝ) j]
  have hden : 2*(k:ℝ)+2*j-1 ≤ 2*(n:ℝ)+2*j-1 := by exact_mod_cast (show (2*k+2*j-1:ℤ) ≤ 2*n+2*j-1 by omega)
  have hpn : strong j n ≤ strong j k := by
    unfold strong
    gcongr
  have hq : 0 ≤ weak j ∧ weak j ≤ 1 := by
    unfold weak
    have hσ := Real.sq_sqrt (show 0 ≤ (j:ℝ)/(j+1) by positivity)
    have ht : (j:ℝ)/(j+1) < 1 := (div_lt_one (by positivity)).2 (by linarith)
    constructor <;> nlinarith [Real.sqrt_nonneg ((j:ℝ)/(j+1))]
  have hcoef : 0 ≤ (b:ℝ)^2*weak j + (l:ℝ)^2*(1-weak j) :=
    add_nonneg (mul_nonneg (sq_nonneg _) hq.1) (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hq.2))
  unfold realTest
  nlinarith [mul_nonneg hcoef (sub_nonneg.mpr hpn)]

private lemma frame_test {j n l b : ℕ} (F : Frame j n) (_hb : 0 < b) :
    (0 < realTest j n l b ↔ (l:ℝ) < F.r*b) ∧
    (realTest j n l b < 0 ↔ F.r*b < l) := by
  have h : realTest j n l b = ((F.r*b)^2-(l:ℝ)^2)*((1-weak j)*strong j n) := by
    unfold realTest
    rw [← F.hr2]
    ring
  have h₀ : 0 ≤ F.r*(b:ℝ) := mul_nonneg F.hr.le (Nat.cast_nonneg _)
  constructor
  · rw [h, mul_pos_iff_of_pos_right F.hd, sub_pos, sq_lt_sq₀ (Nat.cast_nonneg _) h₀]
  · rw [h, ← zero_mul ((1-weak j)*strong j n), mul_lt_mul_iff_left₀ F.hd, sub_lt_zero,
      sq_lt_sq₀ h₀ (Nat.cast_nonneg _)]

private lemma in_window (j n l u b : ℕ) (upper : Bool) (F : Frame j n) (hb : 0 < b)
    (hl : (l:ℝ) < F.r*b) (hu : F.r*b < u)
    (hc : Certificate.allGood (Certificate.testWindow j l u b upper) = true) :
    if upper then success j n else ¬success j n := by
  let z := (F.r*b-l)/(u-F.r*b)
  have hz : 0 < z := div_pos (sub_pos.mpr hl) (sub_pos.mpr hu)
  have hN : (l:ℝ)+u*z = F.r*((b:ℝ)+b*z) := by
    dsimp [z]
    generalize F.r=r at *
    field_simp [(sub_pos.mpr hu).ne']
    ring
  have hw := Certificate.window_sign j (rounds j n) l u b upper F.K z F.r F.y
    hz F.hr F.hr' F.hy F.hY F.hK F.hhalf hb hN F.hk F.hm hc
  cases upper with
  | true => exact F.win_iff.mpr hw
  | false => exact F.win_reverse hw

private structure CutRow where
  j : ℕ
  N : ℕ
  pass : ℕ
  fail : ℕ

private def resolution := 1000000000

private def fastRaw (j n m : ℕ) : Zsqrtd (rad j) :=
  let c : Zsqrtd (rad j) := den j n
  let q := weakNum j n
  let p := strongNum j n
  let f (k : ℕ) (h : Zsqrtd (rad j)) :=
    ((m.descFactorial k / k.factorial : ℕ) : Zsqrtd (rad j))*h^k*(c-h)^(m-k)
  ∑ i ∈ range (m+1), f i q * ∑ k ∈ range i, f k p

private def fastDelta (j n : ℕ) :=
  fastRaw j n (rounds j n+1) - (den j n : Zsqrtd (rad j))^2*fastRaw j n (rounds j n)

private lemma fastDelta_eq (j n : ℕ) : fastDelta j n = delta j n := by
  simp only [fastDelta,delta,raw,winWeight,mass,fastRaw,Nat.choose_eq_descFactorial_div_factorial]

private def rowVerified (r : CutRow) : Prop :=
  1 ≤ r.j ∧ 2 ≤ r.N ∧
  positiveCert r.j (pointTest r.j r.N r.pass resolution) ∧
  Certificate.allGood (Certificate.testWindow r.j r.pass resolution resolution true) = true ∧
  (if r.j ≤ 5 then positiveCert r.j (fastDelta r.j (r.N-1)) else
    positiveCert r.j (pointTest r.j (r.N-1) r.fail resolution) ∧
    positiveCert r.j (-pointTest r.j (r.N-1) (r.fail+1) resolution) ∧
    Certificate.allGood (Certificate.testWindow r.j r.fail (r.fail+1) resolution false) = true)

private instance (r : CutRow) : Decidable (rowVerified r) := by unfold rowVerified; infer_instance

private theorem row_cutoff (r : CutRow) (hr : rowVerified r) : IsCutoff r.j r.N := by
  obtain ⟨hj,hN,pass,hp,hfail⟩ := hr
  have hs {n l : ℕ} (hn : 1 ≤ n) (h : positiveCert r.j (pointTest r.j n l resolution)) :
      0 < realTest r.j n l resolution := by
    have hp := eval_pos h
    rw [point_formula _ _ _ _ hn] at hp
    exact pos_of_mul_pos_right hp (sq_nonneg _)
  have hn' : 1 ≤ r.N-1 := by omega
  have hB : 0 < resolution := by decide
  refine ⟨by omega, ?_, ?_⟩
  · intro n hn
    let F := makeFrame r.j n hj (by omega)
    have ha := (hs (by omega) pass).trans_le (test_mono r.j r.N n r.pass resolution hj (by omega) hn)
    have hl := (frame_test F hB).1.mp ha
    have hu : F.r*(resolution:ℝ) < resolution := by
      simpa only [one_mul] using mul_lt_mul_of_pos_right F.hr' (show (0:ℝ) < resolution by exact_mod_cast hB)
    exact in_window r.j n r.pass resolution resolution true F hB hl hu hp
  · intro k _ hk
    refine ⟨r.N-1,by omega,?_⟩
    split at hfail
    · rw [fastDelta_eq] at hfail
      exact last_failure hn' hfail
    obtain ⟨fail,fail',hf⟩ := hfail
    have hneg : realTest r.j (r.N-1) (r.fail+1) resolution < 0 := by
      have hw := eval_pos fail'
      rw [map_neg,point_formula _ _ _ _ hn'] at hw
      by_contra! hh
      linarith [mul_nonneg (sq_nonneg (den r.j (r.N-1):ℝ)) hh]
    let F := makeFrame r.j (r.N-1) hj hn'
    have hl := (frame_test F hB).1.mp (hs hn' fail)
    have hu := (frame_test F hB).2.mp hneg
    exact in_window r.j (r.N-1) r.fail (r.fail+1) resolution false F hB hl hu hf



namespace Packed
open Certificate
private abbrev Q (j : ℕ) := Zsqrtd (rad j)
private def halfBase : ℤ := 2^4095
private def base : ℤ := 2*halfBase
private theorem half_pos : 0 < halfBase := by unfold halfBase; positivity
private theorem base_pos : 0 < base := by unfold base; linarith [half_pos]
private def mag {j : ℕ} (a : Q j) : ℤ := |a.re|+((j:ℤ)+1)*|a.im|
private lemma mag_nonneg {j : ℕ} (a : Q j) : 0 ≤ mag a := by unfold mag; positivity
private lemma mag_add {j : ℕ} (a b : Q j) : mag (a+b) ≤ mag a+mag b := by
  simp only [mag,Zsqrtd.re_add,Zsqrtd.im_add]
  linarith [abs_add_le a.re b.re, mul_le_mul_of_nonneg_left (abs_add_le a.im b.im)
    (show (0:ℤ) ≤ j+1 by positivity)]
private lemma mag_mul {j : ℕ} (a b : Q j) : mag (a*b) ≤ mag a*mag b := by
  have hr : |rad j| = (j:ℤ)*(j+1) := abs_of_nonneg (by unfold rad; positivity)
  have hRe := abs_add_le (a.re*b.re) (rad j*a.im*b.im)
  have hIm := mul_le_mul_of_nonneg_left (abs_add_le (a.re*b.im) (a.im*b.re))
    (show (0:ℤ) ≤ j+1 by positivity)
  simp only [abs_mul,hr] at hRe hIm
  simp only [mag,Zsqrtd.re_mul,Zsqrtd.im_mul]
  nlinarith only [hRe,hIm,mul_nonneg (show 0 ≤ (j:ℤ)+1 by positivity) (mul_nonneg (abs_nonneg a.im) (abs_nonneg b.im))]

private def pack {j : ℕ} : List (Q j) → Q j
  | [] => 0
  | a::p => a+(base:Q j)*pack p
private def budget {j : ℕ} : List (Q j) → ℤ
  | [] => 0
  | a::p => mag a+budget p
private lemma bd_nonneg {j : ℕ} (P : List (Q j)) : 0 ≤ budget P := by
  induction P with
  | nil => exact le_rfl
  | cons a p ih => exact add_nonneg (mag_nonneg a) ih

private structure Packet (j : ℕ) where
  v : Q j
  b : ℤ
private def dataP {j : ℕ} (P : List (Q j)) : Packet j := ⟨pack P,budget P⟩
private def plusP {j} (p q : Packet j) : Packet j := ⟨p.v+q.v,p.b+q.b⟩
private def mulP {j} (p q : Packet j) : Packet j := ⟨p.v*q.v,p.b*q.b⟩
private def scaleP {j} (s : Q j) (p : Packet j) : Packet j := ⟨s*p.v,mag s*p.b⟩
private def agrees {j : ℕ} (P : List (Q j)) (a : Packet j) := pack P=a.v ∧ budget P≤a.b

private lemma plus_exact {j : ℕ} (P Q' : List (Q j)) :
    pack (plus P Q') = pack P+pack Q' ∧ budget (plus P Q') ≤ budget P+budget Q' := by
  induction P generalizing Q' with
  | nil => simp [plus,pack,budget]
  | cons p ps ih =>
    cases Q' with
    | nil => simp [plus,pack,budget]
    | cons q qs =>
      obtain ⟨he,hh⟩ := ih qs
      simp only [plus,pack,budget,he]
      constructor
      · ring
      · linarith [mag_add p q]

private lemma scale_exact {j : ℕ} (s : Q j) (P : List (Q j)) :
    pack (P.map (s*·))=s*pack P ∧ budget (P.map (s*·)) ≤ mag s*budget P := by
  induction P with
  | nil => simp [pack,budget]
  | cons p ps ih =>
    simp only [List.map_cons,pack,budget,ih.1]
    constructor
    · ring
    · nlinarith only [mag_mul s p,ih.2]

private lemma mul_exact {j : ℕ} (P Q' : List (Q j)) :
    pack (times P Q') = pack P*pack Q' ∧ budget (times P Q') ≤ budget P*budget Q' := by
  induction P with
  | nil => simp [times,pack,budget]
  | cons p ps ih =>
    have ha := plus_exact (Q'.map (p*·)) (0::times ps Q')
    have hb := scale_exact p Q'
    simp only [pack,budget,mag,Zsqrtd.re_zero,Zsqrtd.im_zero,abs_zero,mul_zero,zero_add] at ha
    change _ ∧ budget (plus (Q'.map (p*·)) (0::times ps Q')) ≤ budget (p::ps)*budget Q'
    constructor
    · simp only [times,pack,ha.1,hb.1,ih.1]; ring
    · change _ ≤ (mag p+budget ps)*budget Q'
      nlinarith only [ha.2,hb.2,ih.2]

private lemma plus_match {j : ℕ} {P Q' : List (Q j)} {p q : Packet j}
    (hp : agrees P p) (hq : agrees Q' q) : agrees (plus P Q') (plusP p q) :=
  ⟨by rw [(plus_exact _ _).1,hp.1,hq.1]; rfl, (plus_exact _ _).2.trans (add_le_add hp.2 hq.2)⟩
private lemma scale_match {j : ℕ} {P : List (Q j)} {p : Packet j} (s : Q j)
    (hp : agrees P p) : agrees (P.map (s*·)) (scaleP s p) :=
  ⟨by rw [(scale_exact _ _).1,hp.1]; rfl, (scale_exact _ _).2.trans (mul_le_mul_of_nonneg_left hp.2 (mag_nonneg _))⟩
private lemma mul_match {j : ℕ} {P Q' : List (Q j)} {p q : Packet j}
    (hp : agrees P p) (hq : agrees Q' q) : agrees (times P Q') (mulP p q) :=
  ⟨by rw [(mul_exact _ _).1,hp.1,hq.1]; rfl, (mul_exact _ _).2.trans
    (mul_le_mul hp.2 hq.2 (bd_nonneg _) ((bd_nonneg _).trans hp.2))⟩
private lemma data_match {j : ℕ} (P : List (Q j)) : agrees P (dataP P) := ⟨rfl,le_rfl⟩

/-- Recover a signed digit on each coordinate using its certified balanced-radix bound. -/
private def digit (x : ℤ) := (x+halfBase)%base-halfBase
private def low {j} (p : Q j) : Q j := ⟨digit p.re,digit p.im⟩
private def high {j} (p : Q j) : Q j := ⟨(p.re-digit p.re)/base,(p.im-digit p.im)/base⟩
private lemma digit_rec (a t : ℤ) (ha : |a| < halfBase) :
    digit (a+base*t)=a ∧ (a+base*t-digit (a+base*t))/base=t := by
  have h := abs_lt.mp ha
  have hf : a+base*t+halfBase = a+halfBase+t*base := by ring
  have hm : (a+halfBase)%base = a+halfBase :=
    Int.emod_eq_of_lt (by linarith) (by unfold base; linarith)
  have hl : digit (a+base*t)=a := by
    unfold digit
    rw [hf,Int.add_mul_emod_self_right,hm]
    ring
  refine ⟨hl,?_⟩
  rw [hl,show a+base*t-a=t*base by ring,Int.mul_ediv_cancel _ base_pos.ne']

private lemma split_rec {j : ℕ} (a : Q j) (P : List (Q j)) (hb : budget (a::P)<halfBase) :
    low (pack (a::P)) = a ∧ high (pack (a::P))=pack P ∧ budget P<halfBase := by
  change mag a+budget P < _ at hb
  have hm : mag a < halfBase := by linarith [bd_nonneg P]
  have ha : |a.re|<halfBase ∧ |a.im|<halfBase := by
    unfold mag at hm
    constructor <;> nlinarith only [hm,abs_nonneg a.re,abs_nonneg a.im,
      mul_nonneg (Int.natCast_nonneg j) (abs_nonneg a.im)]
  have hre := digit_rec a.re (pack P).re ha.1
  have him := digit_rec a.im (pack P).im ha.2
  refine ⟨?_,?_,by linarith only [hb,mag_nonneg a]⟩
  · ext <;> simpa [pack,low] using (by first | exact hre.1 | exact him.1)
  · ext <;> simpa [pack,high] using (by first | exact hre.2 | exact him.2)

private lemma zero_all {j : ℕ} (P : List (Q j)) (hp : pack P=0) (hb : budget P<halfBase) :
    ∀ a∈P, a=0 := by
  have hzero : digit 0=0 := by
    unfold digit
    rw [zero_add,Int.emod_eq_of_lt half_pos.le (by unfold base; linarith [half_pos]),sub_self]
  induction P with
  | nil => simp
  | cons a P ih =>
    have ⟨h₁,h₂,h₃⟩ := split_rec a P hb
    rw [hp] at h₁ h₂
    have ha : a=0 := by
      rw [←h₁]; ext <;> simp [low,hzero]
    have hp' : pack P=0 := by
      rw [←h₂]; ext <;> simp [high,hzero]
    intro b hmem
    rcases List.mem_cons.mp hmem with rfl | hmem
    · exact ha
    · exact ih hp' h₃ _ hmem

private def scan {j : ℕ} : ℕ → Q j → Bool
  | 0,p => decide (p=0)
  | k+1,p => decide (low p=0 ∨ positiveCert j (low p)) && scan k (high p)

private lemma sound_scan {j : ℕ} (k : ℕ) (P : List (Q j)) (hb : budget P<halfBase)
    (h : scan k (pack P)=true) : ∀ a∈P, a=0 ∨ positiveCert j a := by
  induction k generalizing P with
  | zero =>
    have hp : pack P=0 := of_decide_eq_true h
    exact fun a ha => Or.inl (zero_all P hp hb a ha)
  | succ k ih =>
    cases P with
    | nil => simp
    | cons a ps =>
      have ⟨hl,hh,ht⟩ := split_rec a ps hb
      obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
      rw [hl] at h₁
      rw [hh] at h₂
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact of_decide_eq_true h₁
      · exact ih ps ht h₂ _ hc

private def packedGood {j : ℕ} (p : Packet j) : Bool :=
  decide (p.b<halfBase ∧ p.v≠0) && scan 110 p.v
private theorem good_of_packet {j : ℕ} {P : List (Q j)} {p : Packet j}
    (hm : agrees P p) (hc : packedGood p=true) : allGood P = true := by
  obtain ⟨hh,hs⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨hb,hv⟩ := of_decide_eq_true hh
  rw [← hm.1] at hs hv
  have h := sound_scan _ P (hm.2.trans_lt hb) hs
  apply Bool.and_eq_true_iff.mpr
  refine ⟨List.all_eq_true.mpr (fun a ha => decide_eq_true (h a ha)), List.any_eq_true.mpr ?_⟩
  by_contra! hbad
  have hall : ∀ a∈P, a=0 := by
    intro a ha
    exact (h a ha).resolve_right fun hpo => (hbad a ha) (decide_eq_true hpo)
  apply hv
  clear hv hs hm h hbad
  induction P with
  | nil => rfl
  | cons a ps ih =>
    rw [pack,hall a (by simp),ih (by grind)]
    simp

private def pairP {j : ℕ} (V B C : Packet j) (e : Q j) : ℕ → ℕ → Packet j × Packet j
  | 0, _ => (dataP [e],dataP [1])
  | d+1, i =>
    let (p,q) := pairP V B C e d (i+1)
    let l := plusP (scaleP ((i+1:ℕ):Q j) V) (plusP (scaleP 2 C) (scaleP ((2*i+3:ℕ):Q j) B))
    let r := plusP C (scaleP ((i+2:ℕ):Q j) B)
    (scaleP ((2*i+1:ℕ):Q j) (mulP V q), plusP (mulP l q) (scaleP (-1) (mulP r p)))

private theorem pair_matches {j : ℕ} {V B C : List (Q j)} {v b c : Packet j}
    (hv : agrees V v) (hb : agrees B b) (hc : agrees C c) (e : Q j) (d i : ℕ) :
    agrees (pq V B C e d i).1 (pairP v b c e d i).1 ∧
    agrees (pq V B C e d i).2 (pairP v b c e d i).2 := by
  induction d generalizing i with
  | zero => exact ⟨data_match _,data_match _⟩
  | succ d ih =>
    obtain ⟨hp,hq⟩ := ih (i+1)
    exact ⟨scale_match _ (mul_match hv hq),
      plus_match (mul_match (plus_match (scale_match _ hv)
        (plus_match (scale_match _ hc) (scale_match _ hb))) hq)
        (scale_match _ (mul_match (plus_match hc (scale_match _ hb)) hp))⟩

private def windowPacket (j l u b : ℕ) (upper : Bool) : Packet j :=
  let N := linePoly j l u
  let H := linePoly j b b
  let Y := odds j
  let pair := pairP (dataP (winV N H Y)) (dataP (winB N H Y)) (dataP (winC N H Y j))
    (if upper then 2 else 0) 24 0
  let S := plusP (mulP (dataP (diff H N)) pair.2) (scaleP (-1) (mulP (dataP H) pair.1))
  if upper then S else scaleP (-1) S

private lemma sign_match {j : ℕ} {P : List (Q j)} {p : Packet j} (s : Bool)
    (h : agrees P p) :
    agrees (if s then P else P.map ((-1)*·)) (if s then p else scaleP (-1) p) := by
  cases s
  · exact scale_match (-1) h
  · exact h

private lemma window_matches (j l u b : ℕ) (upper : Bool) :
    agrees (testWindow j l u b upper) (windowPacket j l u b upper) := by
  unfold testWindow windowPacket
  dsimp only
  apply sign_match upper
  obtain ⟨hp,hq⟩ := pair_matches
    (data_match (winV (linePoly j l u) (linePoly j b b) (odds j)))
    (data_match (winB (linePoly j l u) (linePoly j b b) (odds j)))
    (data_match (winC (linePoly j l u) (linePoly j b b) (odds j) j))
    (if upper then 2 else 0) 24 0
  exact plus_match (mul_match (data_match (diff (linePoly j b b) (linePoly j l u))) hq)
    (scale_match (-1) (mul_match (data_match (linePoly j b b)) hp))

private def checkedRow (r : CutRow) : Prop :=
  1 ≤ r.j ∧ 2 ≤ r.N ∧
  positiveCert r.j (pointTest r.j r.N r.pass resolution) ∧
  packedGood (windowPacket r.j r.pass resolution resolution true) = true ∧
  (if r.j ≤ 5 then positiveCert r.j (fastDelta r.j (r.N-1)) else
    positiveCert r.j (pointTest r.j (r.N-1) r.fail resolution) ∧
    positiveCert r.j (-pointTest r.j (r.N-1) (r.fail+1) resolution) ∧
    packedGood (windowPacket r.j r.fail (r.fail+1) resolution false) = true)

private instance (r : CutRow) : Decidable (checkedRow r) := by unfold checkedRow; infer_instance

private theorem checked_cutoff (r : CutRow) (hc : checkedRow r) : IsCutoff r.j r.N := by
  apply row_cutoff r
  obtain ⟨hj,hN,pt,hp,hfail⟩ := hc
  refine ⟨hj,hN,pt,good_of_packet (window_matches _ _ _ _ _) hp,?_⟩
  by_cases h : r.j ≤ 5 <;> simp only [h,if_true,if_false] at hfail ⊢
  · exact hfail
  · exact ⟨hfail.1,hfail.2.1,good_of_packet (window_matches _ _ _ _ _) hfail.2.2⟩

end Packed


namespace Grid
open Certificate
private abbrev Bi := List (List ℤ)

private def add : Bi → Bi → Bi
  | [], q => q
  | p::ps, [] => p::ps
  | p::ps,q::qs => plus p q :: add ps qs
private def scale (c : ℤ) (p : Bi) : Bi := p.map fun l => l.map (c*·)
private def sub (p q : Bi) : Bi := add p (scale (-1) q)
private def mul : Bi → Bi → Bi
  | [], _ => []
  | p::ps, q => add (q.map (times p)) ([] :: mul ps q)

private def specialize (z : ℝ) (p : Bi) : List ℝ := p.map (value (Int.castRingHom ℝ) z)
private def ev (z w : ℝ) (p : Bi) : ℝ := value (RingHom.id ℝ) w (specialize z p)
private lemma sp_add (z : ℝ) (p q : Bi) : specialize z (add p q) = plus (specialize z p) (specialize z q) := by
  induction p generalizing q with
  | nil => rfl
  | cons p ps ih =>
    cases q with
    | nil => rfl
    | cons x xs =>
      change value (Int.castRingHom ℝ) z (plus p x) :: specialize z (add ps xs) = _
      rw [value_plus,ih]
      rfl
private lemma sp_scale (z : ℝ) (c : ℤ) (p : Bi) :
    specialize z (scale c p) = (specialize z p).map ((c:ℝ)*·) := by
  simp [specialize,scale,List.map_map,Function.comp_def,value_scale]
private lemma sp_mul (z : ℝ) (p q : Bi) : specialize z (mul p q) = times (specialize z p) (specialize z q) := by
  induction p with
  | nil => rfl
  | cons p ps ih =>
    change specialize z (add (q.map (times p)) ([]::mul ps q)) =
      plus ((specialize z q).map (value (Int.castRingHom ℝ) z p*·)) (0::times (specialize z ps) (specialize z q))
    rw [sp_add,←ih]
    congr 1
    simp [specialize,List.map_map,Function.comp_def,value_times]

private lemma ev_add (z w : ℝ) (p q : Bi) : ev z w (add p q) = ev z w p+ev z w q := by
  simp only [ev,sp_add,value_plus]
private lemma ev_scale (z w : ℝ) (c : ℤ) (p : Bi) : ev z w (scale c p) = c*ev z w p := by
  simp [ev,sp_scale,value_scale]
private lemma ev_sub (z w : ℝ) (p q : Bi) : ev z w (sub p q) = ev z w p-ev z w q := by
  simp [sub,ev_add,ev_scale,sub_eq_add_neg]
private lemma ev_mul (z w : ℝ) (p q : Bi) : ev z w (mul p q) = ev z w p*ev z w q := by
  simp only [ev,sp_mul,value_times]

private def pair (V B C : Bi) (e : ℕ) : ℕ → ℕ → Bi × Bi
  | 0, _ => ([e]::[],[1]::[])
  | d+1,i =>
    let tail := pair V B C e d (i+1)
    let L := add (scale (i+1) V) (add (scale 2 C) (scale (2*i+3) B))
    let R := add C (scale (i+2) B)
    (scale (2*i+1) (mul V tail.2), sub (mul L tail.2) (mul R tail.1))

private lemma sp_pair (z : ℝ) (V B C : Bi) (e d i : ℕ) :
    (specialize z (pair V B C e d i).1,specialize z (pair V B C e d i).2) =
      pq (specialize z V) (specialize z B) (specialize z C) (e:ℝ) d i := by
  induction d generalizing i with
  | zero => simp [pair,pq,specialize,value]
  | succ d ih =>
    have h := ih (i+1)
    have hp := congrArg Prod.fst h
    have hq := congrArg Prod.snd h
    simp only [pair,pq,sp_scale,sp_mul,sp_add,sub,Int.cast_add,Int.cast_natCast,Int.cast_one,
      Int.cast_mul,Int.cast_ofNat,Int.cast_neg,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at hp hq ⊢
    rw [←hp,←hq]

private def good (p : Bi) : Bool :=
  p.all (fun q => q.all (fun c => decide (0 ≤ c))) &&
    p.any (fun q => q.any (fun c => decide (0 < c)))

private lemma ev_good (z w : ℝ) (hz : 0 < z) (hw : 0 < w) (p : Bi) (hp : good p = true) :
    0 < ev z w p := by
  have dense_nonneg {B : Type} [CommRing B] (f : B →+* ℝ) (t : ℝ) (ht : 0 < t)
      (q : List B) (hq : ∀ c ∈ q, 0 ≤ f c) : 0 ≤ value f t q := by
    induction q with
    | nil => simp [value]
    | cons a q ih => exact add_nonneg (hq a (by simp)) (mul_nonneg ht.le (ih (by grind)))
  have dense_pos {B : Type} [CommRing B] (f : B →+* ℝ) (t : ℝ) (ht : 0 < t)
      (q : List B) (hq : ∀ c ∈ q, 0 ≤ f c) (hex : ∃ c ∈ q, 0 < f c) : 0 < value f t q := by
    induction q with
    | nil => simp at hex
    | cons a q ih =>
      obtain ⟨c,hc,hc'⟩ := hex
      rcases List.mem_cons.mp hc with rfl | hc
      · exact add_pos_of_pos_of_nonneg hc' (mul_nonneg ht.le (dense_nonneg f t ht q
          (fun x hx => hq x (List.mem_cons_of_mem _ hx))))
      · exact add_pos_of_nonneg_of_pos (hq a (by simp)) (mul_pos ht (ih (by grind) ⟨c,hc,hc'⟩))
  obtain ⟨hn,he⟩ := Bool.and_eq_true_iff.mp hp
  have hn' (q : List ℤ) (hq : q ∈ p) (c : ℤ) (hc : c ∈ q) : 0 ≤ (Int.castRingHom ℝ) c := by
    have := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hn q hq) c hc)
    change (0:ℝ) ≤ (c:ℝ)
    exact_mod_cast this
  unfold ev
  apply dense_pos (RingHom.id ℝ) w hw
  · intro c hc
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hc
    exact dense_nonneg _ z hz q (hn' _ hq)
  · obtain ⟨q,hq,hc⟩ := List.any_eq_true.mp he
    obtain ⟨c,hc,hc'⟩ := List.any_eq_true.mp hc
    refine ⟨_,List.mem_map_of_mem hq,dense_pos _ z hz q (hn' _ hq) ⟨c,hc,?_⟩⟩
    change (0:ℝ)<(c:ℝ)
    exact_mod_cast of_decide_eq_true hc'

private def Y : Bi := [0,1]::[]
private def H : Bi := [125,125]::[]
private def W : Bi := []::[1]::[]
private def H2 := mul H H
private def Y2 := mul Y Y
private def H3 := mul H H2
private def Y3 := mul Y Y2
private def T := add H3 (mul W H3)
private def R0 := sub H3 (scale 2 (mul Y H2))
private def Rt (k : ℤ) := sub (add R0 (scale 8 (mul Y2 H))) (scale k Y3)
private def R (s : Bool) := if s then add (Rt 3) (mul W H3) else add R0 (mul W (Rt 7))
private def deltaG (s : Bool) := sub (mul T T) (mul (R s) (R s))
private def VG (s : Bool) :=
  let k := add (mul H (R s)) (mul Y T)
  scale 2 (mul (mul k k) (deltaG s))
private def BG (s : Bool) := scale 4 (mul (mul Y H) (mul (mul (R s) T) (deltaG s)))
private def CG (s : Bool) :=
  let A := sub (add H2 (scale 6 (mul Y H))) Y2
  let B := add (sub H2 (scale 2 (mul Y H))) (scale 3 Y2)
  mul (mul (R s) T) (add (mul A (mul (R s) (R s))) (mul B (mul T T)))
private def test (s : Bool) :=
  let v := pair (VG s) (BG s) (CG s) (if s then 2 else 0) 12 0
  let result := sub (mul (sub T (R s)) v.2) (mul T v.1)
  if s then result else scale (-1) result

private lemma signed_ev (z w : ℝ) (s : Bool) (S : Bi)
    (h : 0 < ev z w (if s then S else scale (-1) S)) :
    if s then 0 < ev z w S else ev z w S < 0 := by
  cases s <;> simpa [ev_scale] using h

private lemma scalar_choice (s : Bool) (c L U x t : ℝ) (hc : 0 < c) (hl : L < x ∧ x < U)
    (h : if s then 0 < c*(t-(if s then U else L)) else c*(t-(if s then U else L)) < 0) :
    if s then x<t else t<x := by
  cases s
  · change c*(t-L)<0 at h
    have hh := neg_of_mul_neg_right h hc.le
    exact lt_trans (by linarith) hl.1
  · change 0<c*(t-U) at h
    have hh := pos_of_mul_pos_right h hc.le
    exact hl.2.trans (by linarith)

private theorem extracted_bound (s : Bool) (m : ℕ) (z w r K y : ℝ)
    (hz : 0 < z) (hw : 0 < w) (hr : 0 < r) (hr' : r < 1) (hy : 0 < y)
    (hK : 0 < K) (hh : K < 1/2) (hg : good (test s)=true)
    (ht : 0 < ev z w T) (hn : 0 < ev z w H) (hR : ev z w (R s) = r*ev z w T)
    (hY : ev z w Y = y*ev z w H)
    (hk : K*(r+y)^2 = 2*y*r)
    (hc : 2*(m:ℝ)*K*(r+y)^2*(1-r^2) =
      r*((1+6*y-y^2)*r^2+1-2*y+3*y^2)) :
    if s then momentRatio K m 0 < 1-r else 1-r < momentRatio K m 0 := by
  let G := (ev z w H)^2 * (ev z w T)^4
  have hv : ev z w (VG s) = G*(2*(r+y)^2*(1-r^2)) := by
    simp only [VG,deltaG,ev_scale,ev_mul,ev_add,ev_sub,hY,hR,G,Int.cast_ofNat]; ring
  have hb : ev z w (BG s) = K*ev z w (VG s) := by
    simp only [BG,deltaG,ev_scale,ev_mul,ev_sub,hY,hR,hv,G,Int.cast_ofNat]
    linear_combination (norm:=ring) -2*(1-r^2)*(ev z w H)^2*(ev z w T)^4*hk
  have hc' : ev z w (CG s) = (m:ℝ)*K*ev z w (VG s) := by
    simp only [CG,H2,Y2,ev_scale,ev_mul,ev_add,ev_sub,hY,hR,hv,G,Int.cast_ofNat]
    linear_combination (norm:=ring) -(ev z w H)^2*(ev z w T)^4*hc
  have hvpos : 0 < ev z w (VG s) := by
    have : 0 < 1-r^2 := by nlinarith [mul_pos (sub_pos.mpr hr') (show 0 < 1+r by linarith)]
    rw [hv]; dsimp [G]; positivity
  let e : ℕ := if s then 2 else 0
  let P := pair (VG s) (BG s) (CG s) e 12 0
  let S := sub (mul (sub T (R s)) P.2) (mul T P.1)
  have he : (RingHom.id ℝ) (e:ℝ) ≤ 2 := by dsimp [e]; split <;> norm_num
  let pp := pq (specialize z (VG s)) (specialize z (BG s)) (specialize z (CG s)) (e:ℝ) 12 0
  have hsp : (specialize z P.1, specialize z P.2) = pp := sp_pair .. 
  have h₁ := congrArg Prod.fst hsp
  have h₂ := congrArg Prod.snd hsp
  change specialize z P.1 = pp.1 at h₁
  change specialize z P.2 = pp.2 at h₂
  have hvv := pq_evaluates (RingHom.id ℝ) w K m (specialize z (VG s)) (specialize z (BG s))
    (specialize z (CG s)) (e:ℝ) he hK hh hvpos hb hc' 12 0
  change 0 < value (RingHom.id ℝ) w pp.2 ∧ value (RingHom.id ℝ) w pp.1 =
    value (RingHom.id ℝ) w pp.2 * approximant K m (e:ℝ) 12 0 at hvv
  rw [←h₁,←h₂] at hvv
  change 0 < ev z w P.2 ∧ ev z w P.1 = ev z w P.2 * approximant K m (e:ℝ) 12 0 at hvv
  have hchoose : approximant K m (e:ℝ) 12 0 = if s then approximant K m 2 12 0 else approximant K m 0 12 0 := by
    dsimp only [e]; split <;> norm_num
  have hs : ev z w S = ev z w T * ev z w P.2 * (1-r-(if s then approximant K m 2 12 0 else approximant K m 0 12 0)) := by
    simp only [S,ev_sub,ev_mul,hR,hvv.2,hchoose]; ring
  have hnum := ev_good z w hz hw _ hg
  change 0 < ev z w (if s then S else scale (-1) S) at hnum
  have hnum' := signed_ev z w s S hnum
  rw [hs] at hnum'
  exact scalar_choice s _ _ _ _ _ (mul_pos ht hvv.1) (continued_fraction_bounds hK hh m 12 0) hnum'

private def param (y : ℝ) (k : ℤ) := 2-8*y+k*y^2
private def leftR (y : ℝ) (s : Bool) := if s then 1-y*param y 3 else 1-2*y
private def rightR (y : ℝ) (s : Bool) := if s then 1 else 1-y*param y 7

private theorem in_region (s : Bool) (m : ℕ) (y r K : ℝ)
    (hy : 0 < y) (hy' : y < 1/125) (hr : 0 < r) (hr' : r < 1)
    (hK : 0 < K) (hh : K < 1/2) (hg : good (test s)=true)
    (hL : leftR y s < r) (hU : r < rightR y s)
    (hk : K*(r+y)^2 = 2*y*r)
    (hc : 2*(m:ℝ)*K*(r+y)^2*(1-r^2) = r*((1+6*y-y^2)*r^2+1-2*y+3*y^2)) :
    if s then momentRatio K m 0 < 1-r else 1-r < momentRatio K m 0 := by
  let z := 125*y/(1-125*y)
  let w := (r-leftR y s)/(rightR y s-r)
  have hz : 0 < z := div_pos (by positivity) (by linarith)
  have hw : 0 < w := div_pos (sub_pos.mpr hL) (sub_pos.mpr hU)
  have hwrel : leftR y s+w*rightR y s = r*(1+w) := by
    dsimp [w]; field_simp [(sub_pos.mpr hU).ne']; ring
  let P := ev z w H
  have hvH : ev z w H = 125+z*125 := by simp [H,ev,specialize,value]
  have hvY : ev z w Y = y*P := by
    dsimp only [P]
    rw [hvH]
    simp [Y,ev,specialize,value]
    dsimp [z]
    field_simp [show 1-125*y ≠ 0 by linarith]
    ring
  have hvW : ev z w W = w := by simp [W,ev,specialize,value]
  have hvT : ev z w T = P^3*(1+w) := by simp only [T,H3,H2,ev_add,ev_mul,hvW,P]; ring
  have hP : 0 < P := by dsimp only [P]; rw [hvH]; positivity
  have hvR : ev z w (R s) = P^3*(leftR y s+w*rightR y s) := by
    cases s <;> simp only [R,Rt,R0,Y3,Y2,H3,H2,ev_add,ev_mul,ev_scale,ev_sub,hvY,hvW,
      ← show P = ev z w H from rfl,Bool.false_eq_true,↓reduceIte,
      leftR,rightR,param,Int.cast_ofNat] <;> ring
  rw [hwrel] at hvR
  apply extracted_bound s m z w r K y hz hw hr hr' hy hK hh hg
  · rw [hvT]; positivity
  · exact hP
  · rw [hvR,hvT]; ring
  · exact hvY
  · exact hk
  · exact hc

private noncomputable def onset (j : ℕ) (y r : ℝ) :=
  (1+y)*(r^2+y)/(2*y*(1-r^2)) - j + 1/2
private noncomputable def quadratic (j : ℕ) : ℝ := 2*(j:ℝ)^2+5*j/2
private def crossing (y t v : ℝ) :=
  let r := 1-y*t
  let a := (1-y)^2
  8*(1+y)*(r^2+y)-2*t*(1+r)*(a^2+7*a*y+(8*v-4)*y^2)

private lemma onset_increasing (j : ℕ) (y r s : ℝ) (hy : 0 < y)
    (hr : 0 ≤ r) (hs : s < 1) (hrs : r < s) : onset j y r < onset j y s := by
  have hsq : r^2 < s^2 := (sq_lt_sq₀ hr (hr.trans hrs.le)).mpr hrs
  have hs' : s^2 < 1 := by nlinarith [mul_pos (sub_pos.mpr hs) (show 0 < 1+s by linarith)]
  have hd : 0 < 2*y*(1-s^2) := mul_pos (by positivity) (by linarith)
  have hd' : 0 < 2*y*(1-r^2) := mul_pos (by positivity) (by linarith)
  unfold onset
  gcongr 2
  apply (div_lt_div_iff₀ hd' hd).2
  nlinarith only [mul_pos (show 0 < 2*y*(1+y)^2 by positivity) (sub_pos.mpr hsq)]

private lemma compare_onset (j : ℕ) (y t v : ℝ) (hy : 0 < y) (ht : 0 < t)
    (hr : 0 < 1-y*t) (hey : 4*(j:ℝ)*y = (1-y)^2) :
    crossing y t v = 16*y^2*t*(1+(1-y*t)) * (onset j y (1-y*t) - (quadratic j + v)) := by
  have hfac : 1-(1-y*t)^2 = y*t*(1+(1-y*t)) := by ring
  unfold crossing onset quadratic
  dsimp only
  rw [←hey,hfac]
  field_simp [hy.ne',ht.ne',show 1+(1-y*t) ≠ 0 by linarith]
  ring

private def X : List ℤ := [0,1]
private def D : List ℤ := [125,125]
private def quadPoly (k : ℤ) (constant : Bool) : List ℤ :=
  let h2 := times D D
  if constant then h2.map (2*·)
  else plus (diff (h2.map (2*·)) ((times X D).map (8*·))) ((times X X).map (k*·))
private def crossPoly (k b : ℤ) (constant : Bool) : List ℤ :=
  let h2 := times D D
  let h3 := times D h2
  let h5 := times h2 h3
  let t := quadPoly k constant
  let r := diff h3 (times X t)
  let a := times (diff D X) (diff D X)
  let s := plus (times a a) (plus ((times a (times X D)).map (7*·))
    ((times (times X X) h2).map ((4*b-4)*·)))
  diff ((times h2 (times (plus D X) (plus (times r r) (times X h5)))).map (8*·))
    ((times t (times (plus h3 r) s)).map (2*·))

private lemma interval_polys (y : ℝ) (hy : 0 < y) (hmax : y < 1/125) :
    crossing y (param y 3) (9/2) < 0 ∧ 0 < crossing y (param y 7) 4 ∧
    crossing y 2 (7/2) < 0 := by
  let z := 125*y/(1-125*y)
  have hz : 0 < z := div_pos (by positivity) (by linarith)
  let f := Int.castRingHom ℝ
  let h := value f z D
  have hh : h = 125+125*z := by simp [h,D,value,f]; ring
  have hh' : 0 < h := by rw [hh]; positivity
  have hX : value f z X = y*h := by
    rw [hh]; simp [X,value,f]
    dsimp only [z]; field_simp [show 1-125*y ≠ 0 by linarith]; ring
  have hnum (k b : ℤ) (c : Bool) :
      value f z (crossPoly k b c) = h^9 * crossing y (if c then 2 else param y k) ((b:ℝ)/2) := by
    cases c <;> simp only [crossPoly,quadPoly,diff,value_times,value_plus,value_scale,map_sub,map_mul,
      map_ofNat,map_neg,map_one,hX,← show h=value f z D from rfl,
      Bool.false_eq_true,↓reduceIte,crossing,param,show f k=(k:ℝ) from rfl,
      show f b=(b:ℝ) from rfl] <;> ring
  have hs (q : List ℤ) (hgood : good (q::[]) = true) : 0 < value f z q := by
    have := ev_good z 1 hz zero_lt_one (q::[]) hgood
    simpa [ev,specialize,value,f] using this
  have ha := hs ((crossPoly 3 9 false).map ((-1)*·)) (by decide +kernel)
  have hb := hs (crossPoly 7 8 false) (by decide +kernel)
  have hc := hs ((crossPoly 0 7 true).map ((-1)*·)) (by decide +kernel)
  rw [value_scale,hnum] at ha hc
  rw [hnum] at hb
  simp only [Bool.false_eq_true,↓reduceIte,map_neg,map_one,neg_one_mul,
    neg_pos] at ha hc hb
  norm_num at ha hb hc
  exact ⟨neg_of_mul_neg_right ha (pow_pos hh' _).le,
    pos_of_mul_pos_right hb (pow_pos hh' _).le,neg_of_mul_neg_right hc (pow_pos hh' _).le⟩

end Grid

namespace PackedGrid
open Grid Certificate Packed
private abbrev BV := List (Packet 0)
private def castRow (p : List ℤ) : List (Q 0) := List.map (fun z : ℤ => (z : Q 0)) p
private abbrev Rel (p : List ℤ) (v : Packet 0) := agrees (castRow p) v
private abbrev Ag (p : Bi) (v : BV) := List.Forall₂ Rel p v

private lemma cast_scale (a : ℤ) (p : List ℤ) : castRow (p.map (a*·)) = (castRow p).map ((a:Q 0)*·) := by
  induction p with
  | nil => rfl
  | cons x p ih =>
    change ((a*x:ℤ):Q 0)::castRow (p.map (a*·)) = (a:Q 0)*x::(castRow p).map ((a:Q 0)*·)
    rw [Int.cast_mul,ih]
private lemma cast_add (p q : List ℤ) : castRow (plus p q) = plus (castRow p) (castRow q) := by
  induction p generalizing q with
  | nil => rfl
  | cons x p ih =>
    cases q with
    | nil => rfl
    | cons y q => simpa [castRow,plus] using congrArg (fun l => ((x:Q 0)+(y:Q 0))::l) (ih q)
private lemma cast_mul (p q : List ℤ) : castRow (times p q) = times (castRow p) (castRow q) := by
  induction p with
  | nil => rfl
  | cons x p ih =>
    change castRow (plus (q.map (x*·)) (0::times p q)) = _
    rw [cast_add,cast_scale]
    have h0 : castRow (0::times p q) = 0::castRow (times p q) := by
      simp only [castRow,List.map_cons,Int.cast_zero]
    rw [h0,ih]
    rfl

private lemma rplus {a b : List ℤ} {x y : Packet 0} (ha : Rel a x) (hb : Rel b y) :
    Rel (plus a b) (plusP x y) := by unfold Rel; rw [cast_add]; exact plus_match ha hb
private lemma rtimes {a b : List ℤ} {x y : Packet 0} (ha : Rel a x) (hb : Rel b y) :
    Rel (times a b) (mulP x y) := by unfold Rel; rw [cast_mul]; exact mul_match ha hb
private lemma rscale {a : List ℤ} {x : Packet 0} (k : ℤ) (ha : Rel a x) :
    Rel (a.map (k*·)) (scaleP k x) := by unfold Rel; rw [cast_scale]; exact scale_match _ ha

private def liftB (p : Bi) : BV := p.map fun x => dataP (castRow x)
private lemma lift_ag (p : Bi) : Ag p (liftB p) := by
  induction p with
  | nil => exact .nil
  | cons a p ih => exact .cons (data_match _) ih
private def addB : BV → BV → BV
  | [],q => q
  | p::ps,[] => p::ps
  | p::ps,q::qs => plusP p q :: addB ps qs
private def scaleB (k : ℤ) (p : BV) : BV := p.map (scaleP k)
private def subB (p q : BV) := addB p (scaleB (-1) q)
private def mulB : BV → BV → BV
  | [], _ => []
  | p::ps,q => addB (q.map (mulP p)) (dataP [] :: mulB ps q)

private lemma aplus {a b : Bi} {x y : BV} (ha : Ag a x) (hb : Ag b y) :
    Ag (add a b) (addB x y) := by
  induction ha generalizing b y with
  | nil => exact hb
  | cons h₁ h₂ ih =>
    cases hb with
    | nil => exact .cons h₁ h₂
    | cons k₁ k₂ => exact .cons (rplus h₁ k₁) (ih k₂)

private lemma ascale {a : Bi} {x : BV} (k : ℤ) (ha : Ag a x) : Ag (scale k a) (scaleB k x) := by
  induction ha with
  | nil => exact .nil
  | cons h _ ih => exact .cons (rscale k h) ih
private lemma asub {a b : Bi} {x y : BV} (ha : Ag a x) (hb : Ag b y) :
    Ag (sub a b) (subB x y) := aplus ha (ascale (-1) hb)
private lemma rowmul {a : List ℤ} {x : Packet 0} {b : Bi} {y : BV} (ha : Rel a x) (hb : Ag b y) :
    Ag (b.map (times a)) (y.map (mulP x)) := by
  induction hb with
  | nil => exact .nil
  | cons h _ ih => exact .cons (rtimes ha h) ih
private lemma amul {a b : Bi} {x y : BV} (ha : Ag a x) (hb : Ag b y) :
    Ag (mul a b) (mulB x y) := by
  induction ha with
  | nil => exact .nil
  | cons h _ ih => exact aplus (rowmul h hb) (.cons (data_match []) ih)

private def pairB (V B C : BV) (e : ℕ) : ℕ → ℕ → BV × BV
  | 0, _ => (liftB ([e]::[]),liftB ([1]::[]))
  | d+1,i =>
    let v := pairB V B C e d (i+1)
    let h := addB (scaleB (i+1) V) (addB (scaleB 2 C) (scaleB (2*i+3) B))
    let k := addB C (scaleB (i+2) B)
    (scaleB (2*i+1) (mulB V v.2),subB (mulB h v.2) (mulB k v.1))
private lemma pair_ag {V B C : Bi} {v b c : BV} (hv : Ag V v) (hb : Ag B b) (hc : Ag C c)
    (e d i : ℕ) : Ag (pair V B C e d i).1 (pairB v b c e d i).1 ∧
    Ag (pair V B C e d i).2 (pairB v b c e d i).2 := by
  induction d generalizing i with
  | zero => exact ⟨lift_ag _,lift_ag _⟩
  | succ d ih =>
    obtain ⟨hp,hq⟩ := ih (i+1)
    exact ⟨ascale _ (amul hv hq),
      asub (amul (aplus (ascale _ hv) (aplus (ascale _ hc) (ascale _ hb))) hq)
        (amul (aplus hc (ascale _ hb)) hp)⟩

private def testB (s : Bool) : BV :=
  let v := pairB (liftB (VG s)) (liftB (BG s)) (liftB (CG s)) (if s then 2 else 0) 12 0
  let r := subB (mulB (liftB (sub T (R s))) v.2) (mulB (liftB T) v.1)
  if s then r else scaleB (-1) r
private lemma sign_ag {p : Bi} {q : BV} (s : Bool) (h : Ag p q) :
    Ag (if s then p else scale (-1) p) (if s then q else scaleB (-1) q) := by
  cases s
  · exact ascale _ h
  · exact h
private lemma test_ag (s : Bool) : Ag (test s) (testB s) := by
  unfold test testB
  dsimp only
  apply sign_ag s
  obtain ⟨hp,hq⟩ := pair_ag (lift_ag (VG s)) (lift_ag (BG s)) (lift_ag (CG s)) (if s then 2 else 0) 12 0
  exact asub (amul (lift_ag _) hq) (amul (lift_ag _) hp)

private def rowCheck (p : Packet 0) : Bool := decide (p.b<halfBase) && scan 200 p.v
private def checks (v : BV) : Bool := v.all rowCheck && v.any (fun p => decide (p.v≠0))

private lemma pos_cast {n : ℤ} (h : positiveCert 0 (n:Q 0)) : 0 < n := by
  have hp : 0 < (eval 0) (n:Q 0) := eval_pos h
  rw [map_intCast] at hp
  exact_mod_cast hp

private lemma row_nonneg {a : List ℤ} {p : Packet 0} (ha : Rel a p) (hc : rowCheck p=true) :
    ∀ c∈a, 0 ≤ c := by
  obtain ⟨hb,hg⟩ := Bool.and_eq_true_iff.mp hc
  have hb' := ha.2.trans_lt (of_decide_eq_true hb)
  rw [←ha.1] at hg
  have hi := sound_scan _ (castRow a) hb' hg
  intro c hc'
  have hm : (c:Q 0) ∈ castRow a := by
    change _ ∈ a.map (fun z : ℤ => (z:Q 0))
    exact List.mem_map.mpr ⟨c,hc',rfl⟩
  rcases hi _ hm with hz | hpos
  · have h := congrArg Zsqrtd.re hz
    simpa using le_of_eq h.symm
  · exact (pos_cast hpos).le

private lemma row_has_pos {a : List ℤ} {p : Packet 0} (ha : Rel a p) (hp : p.v≠0)
    (hn : ∀ c∈a, 0 ≤ c) : ∃ c∈a, 0<c := by
  by_contra! hz
  apply hp
  rw [←ha.1]
  clear hp ha
  induction a with
  | nil => rfl
  | cons a p ih =>
    have h : a=0 := (hz a (by simp)).antisymm (hn a (by simp))
    have h' := ih (fun x hx => hn x (List.mem_cons_of_mem _ hx))
      (fun x hx => hz x (List.mem_cons_of_mem _ hx))
    change (a:Q 0)+(base:Q 0)*pack (castRow p)=0
    rw [h,h']
    simp

private lemma checked_good {b : Bi} {v : BV} (ha : Ag b v) (hc : checks v = true) : good b = true := by
  obtain ⟨hall,hany⟩ := Bool.and_eq_true_iff.mp hc
  clear hc
  have hrows {b : Bi} {v : BV} (h : Ag b v) (hr : v.all rowCheck=true) :
      b.all (fun q => q.all (fun c => decide (0 ≤ c))) = true := by
    induction h with
    | nil => rfl
    | cons h _ ih =>
      obtain ⟨hp,hq⟩ := Bool.and_eq_true_iff.mp hr
      refine Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr ?_,ih hq⟩
      exact fun c hc => decide_eq_true (row_nonneg h hp c hc)
  refine Bool.and_eq_true_iff.mpr ⟨hrows ha hall,?_⟩
  induction ha with
  | nil => contradiction
  | cons h _ ih =>
    obtain ⟨hp,hq⟩ := Bool.and_eq_true_iff.mp hall
    rcases Bool.or_eq_true_iff.mp hany with hv|ht
    · obtain ⟨c,hc,hpos⟩ := row_has_pos h (of_decide_eq_true hv) (row_nonneg h hp)
      exact Bool.or_eq_true_iff.mpr (.inl (List.any_eq_true.mpr ⟨c,hc,decide_eq_true hpos⟩))
    · exact Bool.or_eq_true_iff.mpr (.inr (ih hq ht))

end PackedGrid

namespace PackedGrid
set_option maxRecDepth 500000 in
set_option maxHeartbeats 50000000 in
private theorem positive_check : checks (testB true) = true := by decide +kernel
set_option maxRecDepth 500000 in
set_option maxHeartbeats 50000000 in
private theorem negative_check : checks (testB false) = true := by decide +kernel

private theorem positive_grid : Grid.good (Grid.test true) = true :=
  checked_good (test_ag true) positive_check
private theorem negative_grid : Grid.good (Grid.test false) = true :=
  checked_good (test_ag false) negative_check

end PackedGrid


def predictedCutoff (j : ℕ) := 2*j^2 + 5*j/2 + 5

private lemma quadratic_rounding (j : ℕ) :
    Grid.quadratic j + 9/2 ≤ (predictedCutoff j : ℝ) ∧
    (predictedCutoff j : ℝ) ≤ Grid.quadratic j + 5 := by
  have h : 2*(5*j/2)+(5*j%2)=5*j := by omega
  have h' : (2:ℝ)*(5*j/2:ℕ)+(5*j%2:ℕ)=5*(j:ℝ) := by exact_mod_cast h
  have hr : ((5*j%2:ℕ):ℝ) ≤ 1 := by exact_mod_cast (show (5*j%2:ℕ) ≤ 1 by omega)
  unfold Grid.quadratic predictedCutoff
  push_cast
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) (5*j%2)]

private lemma small_odds {j n : ℕ} (hj : 31 ≤ j) (F : Frame j n) :
    4*(j:ℝ)*F.y = (1-F.y)^2 ∧ F.y < 1/125 := by
  have hw := F.hY
  rw [eval_eq] at hw
  dsimp [Certificate.odds,rad] at hw
  push_cast at hw
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ j*((j:ℝ)+1) by positivity)
  have he : 4*(j:ℝ)*F.y = (1-F.y)^2 := by rw [←hw]; nlinarith only [hs]
  have hsmall : F.y ≤ 1 := by
    have hjr : (0:ℝ) ≤ j := by positivity
    have hsq : (j:ℝ)^2 ≤ j*((j:ℝ)+1) := by nlinarith
    have hh := (sq_le_sq₀ hjr (sqrt_nonneg ((j:ℝ)*((j:ℝ)+1)))).mp (by rw [hs]; exact hsq)
    linarith
  refine ⟨he,?_⟩
  by_contra! hh
  have hjr : (31:ℝ) ≤ j := by exact_mod_cast hj
  have hm : (1-F.y)^2 ≤ (124/125:ℝ)^2 :=
    (sq_le_sq₀ (by linarith) (by norm_num)).2 (by linarith)
  nlinarith [mul_nonneg (sub_nonneg.mpr hjr) F.hy.le]

private lemma on_line {j n : ℕ} (hj : 1 ≤ j) (F : Frame j n) :
    Grid.onset j F.y F.r = n := by
  have hmn : ((rounds j n : ℕ):ℝ) = n+2*(j:ℝ)-1 := by
    unfold rounds; rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hh := F.hm
  rw [hmn] at hh
  have hd : 0 < 1-F.r^2 := by nlinarith [mul_pos (sub_pos.mpr F.hr') (show 0 < 1+F.r by linarith [F.hr])]
  unfold Grid.onset
  field_simp [F.hy.ne',hd.ne']
  linarith only [hh]

theorem tail_cutoff_from_grids (j : ℕ) (hj : 31 ≤ j)
    (hpos : Grid.good (Grid.test true)=true) (hneg : Grid.good (Grid.test false)=true) :
    IsCutoff j (predictedCutoff j) := by
  let M := predictedCutoff j
  have hM : 2 ≤ M := by dsimp [M,predictedCutoff]; omega
  have hj1 : 1 ≤ j := by omega
  obtain ⟨hl,hu⟩ := quadratic_rounding j
  change Grid.quadratic j+9/2 ≤ (M:ℝ) at hl
  change (M:ℝ) ≤ Grid.quadratic j+5 at hu
  have go (n : ℕ) (hn : 1 ≤ n) (s : Bool) (hc : Grid.good (Grid.test s)=true)
      (hwindow : s=true → (M:ℝ)≤n) (hpoint : s=false → n=M-1) :
      if s then success j n else ¬success j n := by
    obtain ⟨F⟩ : Nonempty (Frame j n) := ⟨makeFrame j n hj1 hn⟩
    obtain ⟨hrel,hylt⟩ := small_odds hj F
    have hd : 2*(rounds j n:ℝ)*F.K*(F.r+F.y)^2*(1-F.r^2) =
        F.r*((1+6*F.y-F.y^2)*F.r^2+1-2*F.y+3*F.y^2) := by
      linear_combination (norm:=ring) 2*(rounds j n:ℝ)*(1-F.r^2)*F.hk +
        2*F.r*F.hm + F.r*(1-F.r^2)*hrel
    obtain ⟨h₃,h₇,h₂⟩ := Grid.interval_polys F.y F.hy hylt
    have hOn := on_line hj1 F
    have pr (k : ℤ) (hk : k=3 ∨ k=7) :
        0 < Grid.param F.y k ∧ 0 < 1-F.y*Grid.param F.y k ∧ 1-F.y*Grid.param F.y k < 1 := by
      have yy : F.y^2 < (1/125:ℝ)^2 := (sq_lt_sq₀ F.hy.le (by norm_num)).2 hylt
      have hs : 0 < Grid.param F.y k ∧ Grid.param F.y k < 3 := by
        rcases hk with rfl | rfl <;> unfold Grid.param <;> push_cast <;> constructor <;>
          nlinarith only [F.hy,hylt,yy,sq_nonneg F.y]
      refine ⟨hs.1,?_,?_⟩
      · nlinarith only [hylt,mul_pos F.hy (sub_pos.mpr hs.2)]
      · linarith only [mul_pos F.hy hs.1]
    have h₃r := pr 3 (Or.inl rfl)
    have h₇r := pr 7 (Or.inr rfl)
    have hc₂ : 0 < 1-F.y*2 := by linarith only [hylt]
    have lower (t b : ℝ) (ht : 0 < t) (hr : 0 < 1-F.y*t)
        (hc : Grid.crossing F.y t b < 0) : Grid.onset j F.y (1-F.y*t) < Grid.quadratic j+b := by
      rw [Grid.compare_onset j F.y t b F.hy ht hr hrel] at hc
      exact sub_neg.mp (neg_of_mul_neg_right hc (by positivity))
    have upper (t b : ℝ) (ht : 0 < t) (hr : 0 < 1-F.y*t)
        (hc : 0 < Grid.crossing F.y t b) : Grid.quadratic j+b < Grid.onset j F.y (1-F.y*t) := by
      rw [Grid.compare_onset j F.y t b F.hy ht hr hrel] at hc
      exact sub_pos.mp (pos_of_mul_pos_right hc (by positivity))
    have lt_r (v : ℝ) (hv : 0 ≤ v) (hv' : v < 1) (h : Grid.onset j F.y v < n) : v < F.r := by
      by_contra! hh
      rcases hh.eq_or_lt with he | hlt
      · rw [← he,hOn] at h; exact (lt_irrefl _ h)
      · linarith only [Grid.onset_increasing j F.y F.r v F.hy F.hr.le hv' hlt,h,hOn]
    have r_lt (v : ℝ) (hv : 0 ≤ v) (h : (n:ℝ) < Grid.onset j F.y v) : F.r < v := by
      by_contra! hh
      rcases hh.eq_or_lt with he | hlt
      · rw [he,hOn] at h; exact (lt_irrefl _ h)
      · linarith only [Grid.onset_increasing j F.y v F.r F.hy hv F.hr' hlt,h,hOn]
    have hlo : Grid.leftR F.y s < F.r ∧ F.r < Grid.rightR F.y s := by
      cases s with
      | true =>
        change 1-F.y*Grid.param F.y 3 < F.r ∧ F.r < 1
        have hh := hwindow rfl
        exact ⟨lt_r _ h₃r.2.1.le h₃r.2.2 (by linarith only [lower _ _ h₃r.1 h₃r.2.1 h₃,hh,hl]), F.hr'⟩
      | false =>
        change 1-2*F.y < F.r ∧ F.r < 1-F.y*Grid.param F.y 7
        rw [mul_comm (2:ℝ) F.y]
        have ehe := hpoint rfl
        have hh : (n:ℝ) = (M:ℝ)-1 := by rw [ehe,Nat.cast_sub (by omega),Nat.cast_one]
        refine ⟨lt_r _ hc₂.le (by linarith only [F.hy]) (by linarith only [lower _ _ (by norm_num) hc₂ h₂,hl,hh]),
          r_lt _ h₇r.2.1.le (by linarith only [upper _ _ h₇r.1 h₇r.2.1 h₇,hu,hh])⟩
    have hh := Grid.in_region s (rounds j n) F.y F.r F.K F.hy hylt F.hr F.hr' F.hK F.hhalf hc
      hlo.1 hlo.2 F.hk hd
    cases s with
    | true => exact F.win_iff.mpr hh
    | false => exact F.win_reverse hh
  refine ⟨by omega,?_,?_⟩
  · intro n hn
    exact go n (by omega) true hpos (fun _ => by exact_mod_cast hn) (by simp)
  · intro k _ hk
    exact ⟨M-1,by omega,go _ (by omega) false hneg (by simp) (fun _ => rfl)⟩


namespace Table

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem valid_2 : Packed.checkedRow ⟨2,16,859392971,852434822⟩ := by decide +kernel
theorem index_2 : IsCutoff 2 16 := Packed.checked_cutoff _ valid_2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem valid_3 : Packed.checkedRow ⟨3,31,897054656,894326756⟩ := by decide +kernel
theorem index_3 : IsCutoff 3 31 := Packed.checked_cutoff _ valid_3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem valid_4 : Packed.checkedRow ⟨4,48,914325246,912828514⟩ := by decide +kernel
theorem index_4 : IsCutoff 4 48 := Packed.checked_cutoff _ valid_4

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem valid_5 : Packed.checkedRow ⟨5,69,926706907,925799176⟩ := by decide +kernel
theorem index_5 : IsCutoff 5 69 := Packed.checked_cutoff _ valid_5

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem valid_6 : Packed.checkedRow ⟨6,93,935402855,934800506⟩ := by decide +kernel
theorem index_6 : IsCutoff 6 93 := Packed.checked_cutoff _ valid_6

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem valid_7 : Packed.checkedRow ⟨7,121,942389957,941971710⟩ := by decide +kernel
theorem index_7 : IsCutoff 7 121 := Packed.checked_cutoff _ valid_7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem valid_8 : Packed.checkedRow ⟨8,153,948086516,947785116⟩ := by decide +kernel
theorem index_8 : IsCutoff 8 153 := Packed.checked_cutoff _ valid_8

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem valid_9 : Packed.checkedRow ⟨9,190,953022213,952800350⟩ := by decide +kernel
theorem index_9 : IsCutoff 9 190 := Packed.checked_cutoff _ valid_9

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem valid_10 : Packed.checkedRow ⟨10,230,956924743,956755318⟩ := by decide +kernel
theorem index_10 : IsCutoff 10 230 := Packed.checked_cutoff _ valid_10

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem valid_11 : Packed.checkedRow ⟨11,275,960378760,960247452⟩ := by decide +kernel
theorem index_11 : IsCutoff 11 275 := Packed.checked_cutoff _ valid_11

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem valid_12 : Packed.checkedRow ⟨12,323,963211176,963106735⟩ := by decide +kernel
theorem index_12 : IsCutoff 12 323 := Packed.checked_cutoff _ valid_12

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem valid_13 : Packed.checkedRow ⟨13,375,965675211,965590822⟩ := by decide +kernel
theorem index_13 : IsCutoff 13 375 := Packed.checked_cutoff _ valid_13

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem valid_14 : Packed.checkedRow ⟨14,432,967905449,967836612⟩ := by decide +kernel
theorem index_14 : IsCutoff 14 432 := Packed.checked_cutoff _ valid_14

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem valid_15 : Packed.checkedRow ⟨15,492,969803874,969746765⟩ := by decide +kernel
theorem index_15 : IsCutoff 15 492 := Packed.checked_cutoff _ valid_15

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem valid_16 : Packed.checkedRow ⟨16,557,971541912,971494183⟩ := by decide +kernel
theorem index_16 : IsCutoff 16 557 := Packed.checked_cutoff _ valid_16

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem valid_17 : Packed.checkedRow ⟨17,625,973048643,973008221⟩ := by decide +kernel
theorem index_17 : IsCutoff 17 625 := Packed.checked_cutoff _ valid_17

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem valid_18 : Packed.checkedRow ⟨18,698,974440731,974406296⟩ := by decide +kernel
theorem index_18 : IsCutoff 18 698 := Packed.checked_cutoff _ valid_18

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem valid_19 : Packed.checkedRow ⟨19,774,975665263,975635613⟩ := by decide +kernel
theorem index_19 : IsCutoff 19 774 := Packed.checked_cutoff _ valid_19

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem valid_20 : Packed.checkedRow ⟨20,855,976805081,976779429⟩ := by decide +kernel
theorem index_20 : IsCutoff 20 855 := Packed.checked_cutoff _ valid_20

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem valid_21 : Packed.checkedRow ⟨21,939,977819692,977797304⟩ := by decide +kernel
theorem index_21 : IsCutoff 21 939 := Packed.checked_cutoff _ valid_21

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem valid_22 : Packed.checkedRow ⟨22,1028,978769970,978750353⟩ := by decide +kernel
theorem index_22 : IsCutoff 22 1028 := Packed.checked_cutoff _ valid_22

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem valid_23 : Packed.checkedRow ⟨23,1120,979624257,979606941⟩ := by decide +kernel
theorem index_23 : IsCutoff 23 1120 := Packed.checked_cutoff _ valid_23

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem valid_24 : Packed.checkedRow ⟨24,1217,980428557,980413222⟩ := by decide +kernel
theorem index_24 : IsCutoff 24 1217 := Packed.checked_cutoff _ valid_24

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem valid_25 : Packed.checkedRow ⟨25,1317,981157665,981143998⟩ := by decide +kernel
theorem index_25 : IsCutoff 25 1317 := Packed.checked_cutoff _ valid_25

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem valid_26 : Packed.checkedRow ⟨26,1422,981847172,981834959⟩ := by decide +kernel
theorem index_26 : IsCutoff 26 1422 := Packed.checked_cutoff _ valid_26

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem valid_27 : Packed.checkedRow ⟨27,1530,982476690,982465716⟩ := by decide +kernel
theorem index_27 : IsCutoff 27 1530 := Packed.checked_cutoff _ valid_27

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem valid_28 : Packed.checkedRow ⟨28,1643,983074310,983064425⟩ := by decide +kernel
theorem index_28 : IsCutoff 28 1643 := Packed.checked_cutoff _ valid_28

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem valid_29 : Packed.checkedRow ⟨29,1759,983623309,983614363⟩ := by decide +kernel
theorem index_29 : IsCutoff 29 1759 := Packed.checked_cutoff _ valid_29

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem valid_30 : Packed.checkedRow ⟨30,1880,984146239,984138127⟩ := by decide +kernel
theorem index_30 : IsCutoff 30 1880 := Packed.checked_cutoff _ valid_30

end Table

/-- The first eleven cutoffs, followed by the closed form from index twelve. -/
def exactCutoff : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 16
  | 3 => 31
  | 4 => 48
  | 5 => 69
  | 6 => 93
  | 7 => 121
  | 8 => 153
  | 9 => 190
  | 10 => 230
  | 11 => 275
  | j => predictedCutoff j

theorem all_cutoffs (j : ℕ) (hj : 0 < j) : IsCutoff j (exactCutoff j) := by
  by_cases h : 31 ≤ j
  · have he : exactCutoff j = predictedCutoff j := by unfold exactCutoff; split <;> omega
    rw [he]
    exact tail_cutoff_from_grids _ h PackedGrid.positive_grid PackedGrid.negative_grid
  · have h' : j ≤ 30 := by omega
    interval_cases j
    · exact first_cutoff
    · exact Table.index_2
    · exact Table.index_3
    · exact Table.index_4
    · exact Table.index_5
    · exact Table.index_6
    · exact Table.index_7
    · exact Table.index_8
    · exact Table.index_9
    · exact Table.index_10
    · exact Table.index_11
    · exact Table.index_12
    · exact Table.index_13
    · exact Table.index_14
    · exact Table.index_15
    · exact Table.index_16
    · exact Table.index_17
    · exact Table.index_18
    · exact Table.index_19
    · exact Table.index_20
    · exact Table.index_21
    · exact Table.index_22
    · exact Table.index_23
    · exact Table.index_24
    · exact Table.index_25
    · exact Table.index_26
    · exact Table.index_27
    · exact Table.index_28
    · exact Table.index_29
    · exact Table.index_30

/-- Closed form of the least permanent-decrease index, valid from twelve. -/
theorem exact_from_twelve (j : ℕ) (hj : 12 ≤ j) : IsCutoff j (2*j^2+5*j/2+5) := by
  have he : exactCutoff j = predictedCutoff j := by unfold exactCutoff; split <;> omega
  simpa only [he,predictedCutoff] using all_cutoffs j (by omega)


end BinomialComparisonCutoff

theorem OMA.solution : type_of% @OMA.S_addona_wagon_wilf_last_intersection_cutoff.main := by
  refine ⟨?_, ?_, ?_⟩
  · exact BinomialComparisonCutoff.all_cutoffs 1 (by decide)
  · intro j hj
    exact ⟨_, BinomialComparisonCutoff.all_cutoffs j hj⟩
  · exact BinomialComparisonCutoff.exact_from_twelve
