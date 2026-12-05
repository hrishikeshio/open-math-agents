import OMAStatements.S_cowan_separable_derangements_logarithmic_law

/-! Cowan, Conjectures 11 and 12. Formalization by Hrishikesh Huilgolkar with AI assistance. -/

open Real (sqrt_pos sq_sqrt rpow_nonneg log exp_pos log_mul log_nonneg rpow_natCast sqrt_le_sqrt
  sqrt_mul sqrt_eq_rpow div_rpow rpow_neg rpow_add rpow_one rpow_pos_of_pos dist_eq log_pos
  hasDerivAt_log log_le_log norm_eq_abs sqrt_nonneg pi_pos rpow_le_rpow sqrt_sq)
open ENNReal (ofReal_mul ofReal_pow tsum_prod' tsum_sigma' ofReal ofReal_inv_of_pos one_ne_top
  summable_toReal toReal_pow toReal_ofReal ofReal_ne_top tsum_le_tsum ofReal_le_ofReal
  ofReal_add tsum_add toReal toReal_add toReal_sum toReal_one summable mul_ne_top toReal_mul
  toReal_natCast toReal_nonneg tsum_comm toReal_mono tsum_toReal_eq add_ne_top ofReal_toReal
  pow_ne_top)
open Complex (exp sq_norm normSq_apply sub_re mul_re sub_im mul_im re_le_norm abs_re_le_norm
  add_re one_re norm_real norm_exp_I_mul_ofReal exp_add ofReal_tsum conj_ofReal exp_conj
  ofReal_sub ofReal_one reCLM exp_re)
open Nat (cast_succ cast_nonneg floor cast_add cast_one cast_ofNat largeSchroder smallSchroder
  card card_congr cast_pow)
open Finset (mem_Icc sum_div mem_Ico mem_Ioc sum_map mem_filter sum_const)
open Equiv (Perm ofBijective sigmaFiberEquiv)
open Subtype (val val_injective)
open Function (Injective comp_def comp_apply)

section Item38_SchroederConvolutionBounds

noncomputable section
open Set MeasureTheory
open scoped BigOperators

namespace SchroederConvolution

theorem sum_inv_sqrt_le (n : ℕ) :
    (∑ k ∈ Finset.range n, (Real.sqrt ((k : ℝ) + 1))⁻¹) ≤ 2 * Real.sqrt (n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, cast_succ]
    let a := Real.sqrt (n : ℝ)
    let b := Real.sqrt ((n : ℝ) + 1)
    have hb : 0 < b := sqrt_pos.2 (by positivity)
    have ha2 : a ^ 2 = (n : ℝ) := sq_sqrt (by positivity)
    have hb2 : b ^ 2 = (n : ℝ) + 1 := sq_sqrt (by positivity)
    have hstep : b⁻¹ ≤ 2 * (b - a) := by
      rw [← one_div]
      apply (div_le_iff₀ hb).2
      nlinarith only [ha2, hb2, sq_nonneg (b - a)]
    change (∑ k ∈ Finset.range n, (Real.sqrt ((k : ℝ) + 1))⁻¹) + b⁻¹ ≤ 2 * b
    linarith [ih]

theorem power_tail_le {a : ℝ} (ha : a < -1) {N : ℕ} (hN : 0 < N) :
    (∑' j : ℕ, ((j + N + 1 : ℕ) : ℝ) ^ a) ≤ (N : ℝ) ^ (a + 1) / (-a - 1) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hanti : AntitoneOn (fun t : ℝ => t ^ a) (Ici (N : ℝ)) := by
    intro x hx y _ hxy
    exact Real.rpow_le_rpow_of_nonpos (hN'.trans_le hx) hxy (by linarith)
  have hInt := integrableOn_Ioi_rpow_of_lt ha hN'
  have hpos : ∀ t ∈ Ioi (N : ℝ), 0 ≤ t ^ a := fun t ht =>
    rpow_nonneg (hN'.le.trans ht.out.le) _
  have h := AntitoneOn.tsum_comp_add_le_integral N hanti hInt hpos
  rw [integral_Ioi_rpow_of_lt ha hN'] at h
  rw [show -a - 1 = -(a + 1) by ring, div_neg, ← neg_div]
  exact h

def farPower (N : ℕ) (a : ℝ) (e : ℤ) : ℝ :=
  if N < e.natAbs then (e.natAbs : ℝ) ^ a else 0

theorem summable_farPower (N : ℕ) {a : ℝ} (ha : a < -1) : Summable (farPower N a) := by
  have hs : Summable (fun n : ℕ => farPower N a (n : ℤ)) := by
    apply (Real.summable_nat_rpow.mpr ha).of_nonneg_of_le
    · intro n
      unfold farPower
      split <;> positivity
    · intro n
      simp only [farPower, Int.natAbs_natCast]
      split
      · rfl
      · positivity
  exact summable_int_iff_summable_nat_and_neg.2 ⟨hs, by simpa only [farPower, Int.natAbs_neg] using hs⟩

theorem farPower_tsum_le {N : ℕ} (hN : 0 < N) {a : ℝ} (ha : a < -1) :
    (∑' e : ℤ, farPower N a e) ≤ 2 * ((N : ℝ) ^ (a + 1) / (-a - 1)) := by
  have hS := summable_farPower N ha
  have hEven : (farPower N a).Even := fun e => by simp [farPower]
  have hSN : Summable (fun n : ℕ => farPower N a ((n + 1 : ℕ) : ℤ)) :=
    ((summable_int_iff_summable_nat_and_neg.mp hS).1).comp_injective (add_left_injective 1)
  have hsum := hSN.sum_add_tsum_nat_add N
  have hzero : (∑ j ∈ Finset.range N, farPower N a ((j + 1 : ℕ) : ℤ)) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hle := Finset.mem_range.mp hj
    simp only [farPower, Int.natAbs_natCast, if_neg (show ¬ N < j + 1 by omega)]
  have ht : (∑' j : ℕ, farPower N a ((j + N + 1 : ℕ) : ℤ)) =
      ∑' j : ℕ, ((j + N + 1 : ℕ) : ℝ) ^ a := by
    apply tsum_congr
    intro j
    simp only [farPower, Int.natAbs_natCast, if_pos (show N < j + N + 1 by omega)]
  rw [hzero, zero_add, ht] at hsum
  rw [tsum_int_eq_zero_add_two_mul_tsum_pnat hEven hS,
    show farPower N a 0 = 0 by simp [farPower], zero_add,
    tsum_pnat_eq_tsum_succ (f := fun j : ℕ => farPower N a (j : ℤ)), ← hsum, two_nsmul, ← two_mul]
  exact mul_le_mul_of_nonneg_left (power_tail_le ha hN) (by norm_num)

theorem log_pow_ratio_le (p : ℕ) {x y : ℝ} (hx : Real.exp 1 ≤ x) (hxy : x ≤ y) :
    (log y) ^ p ≤ ((4 : ℝ) * (p + 1) + 1) ^ p * (log x) ^ p * (y / x) ^ (1 / 4 : ℝ) := by
  have hx0 : 0 < x := (exp_pos 1).trans_le hx
  have hlogx : 1 ≤ log x := (Real.le_log_iff_exp_le hx0).2 hx
  let u := y / x
  have hu : 1 ≤ u := (le_div_iff₀ hx0).2 (by simpa using hxy)
  have hu0 : 0 < u := zero_lt_one.trans_le hu
  let B := (4 : ℝ) * (p + 1)
  have hB : 0 < B := by dsimp [B]; positivity
  let v := u ^ B⁻¹
  have hv : 1 ≤ v := Real.one_le_rpow hu (inv_nonneg.mpr hB.le)
  have hv0 : 0 < v := zero_lt_one.trans_le hv
  have hvLog : log u = B * log v := by
    dsimp [v]
    rw [Real.log_rpow hu0, ← mul_assoc, mul_inv_cancel₀ hB.ne', one_mul]
  have hlogu : log u ≤ B * v := by
    rw [hvLog]
    exact mul_le_mul_of_nonneg_left ((Real.log_le_sub_one_of_pos hv0).trans (sub_le_self _ zero_le_one)) hB.le
  have hy : y = x * u := by dsimp [u]; field_simp [hx0.ne']
  have hly : log y ≤ log x * (1 + log u) := by
    rw [hy, log_mul hx0.ne' hu0.ne']
    nlinarith only [mul_nonneg (sub_nonneg.mpr hlogx) (log_nonneg hu)]
  have huv : 1 + log u ≤ (B + 1) * v := by linarith
  have hl : log y ≤ log x * ((B + 1) * v) :=
    hly.trans (mul_le_mul_of_nonneg_left huv (zero_le_one.trans hlogx))
  have hylog : 0 ≤ log y := by
    rw [hy, log_mul hx0.ne' hu0.ne']
    exact add_nonneg (zero_le_one.trans hlogx) (log_nonneg hu)
  have hp1 : v ^ p ≤ u ^ (1 / 4 : ℝ) := by
    dsimp [v]
    rw [← rpow_natCast, ← Real.rpow_mul hu0.le]
    apply Real.rpow_le_rpow_of_exponent_le hu
    dsimp [B]
    have h := (div_le_iff₀ (show (0 : ℝ) < 4 * (p + 1) by positivity)).2
      (show (p : ℝ) ≤ (1 / 4 : ℝ) * (4 * (p + 1)) by linarith)
    simpa only [div_eq_inv_mul] using h
  calc
    _ ≤ (log x * ((B + 1) * v)) ^ p := pow_le_pow_left₀ hylog hl _
    _ = (B + 1) ^ p * (log x) ^ p * v ^ p := by rw [mul_pow, mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hp1 (by positivity)

def greenEnvelope (z : ℤ) : ℝ := (Real.sqrt (2 + (z.natAbs : ℝ)))⁻¹

def sourceEnvelope (p : ℕ) (e : ℤ) : ℝ :=
  (log (2 + (e.natAbs : ℝ))) ^ p / (2 + (e.natAbs : ℝ))

def tailConstant (p : ℕ) : ℝ := ((4 : ℝ) * (p + 1) + 1) ^ p

theorem far_envelope_product_le (p n : ℕ) (e : ℤ) (hn : Real.exp 1 ≤ 2 + (n : ℝ))
    (he : 2 * n ≤ e.natAbs) :
    greenEnvelope ((n : ℤ) - e) * sourceEnvelope p e ≤
      2 * tailConstant p * (log (2 + (n : ℝ))) ^ p * (2 + (n : ℝ)) ^ (-(1 / 4 : ℝ)) *
        (2 + (e.natAbs : ℝ)) ^ (-(5 / 4 : ℝ)) := by
  let x := (2 : ℝ) + n
  let y := (2 : ℝ) + (e.natAbs : ℝ)
  let z := (2 : ℝ) + (((n : ℤ) - e).natAbs : ℝ)
  have hx : 0 < x := by dsimp [x]; positivity
  have hy : 0 < y := by dsimp [y]; positivity
  have hz : 0 < z := by dsimp [z]; positivity
  have hTwo : (2 : ℝ) * n ≤ e.natAbs := by exact_mod_cast he
  have hxy : x ≤ y := by dsimp [x, y]; linarith [cast_nonneg (α := ℝ) n]
  have htri : (e.natAbs : ℝ) ≤ n + (((n : ℤ) - e).natAbs : ℝ) := by
    have hh := Int.natAbs_sub_le (n : ℤ) ((n : ℤ) - e)
    rw [show (n : ℤ) - ((n : ℤ) - e) = e by omega, Int.natAbs_natCast] at hh
    exact_mod_cast hh
  have hyz : y ≤ 4 * z := by dsimp [y, z]; linarith [cast_nonneg (α := ℝ) ((n : ℤ) - e).natAbs]
  have hS : Real.sqrt y ≤ 2 * Real.sqrt z := by
    have h := sqrt_le_sqrt hyz
    rwa [sqrt_mul (show (0 : ℝ) ≤ 4 by norm_num), show Real.sqrt 4 = 2 by norm_num] at h
  have hG : (Real.sqrt z)⁻¹ ≤ 2 / Real.sqrt y := by
    rw [← one_div]
    apply (div_le_div_iff₀ (sqrt_pos.2 hz) (sqrt_pos.2 hy)).2
    simpa only [one_mul] using hS
  have hF := log_pow_ratio_le p hn hxy
  have hNum : 0 ≤ (log y) ^ p / y := by
    apply div_nonneg _ hy.le
    apply pow_nonneg
    exact log_nonneg (by dsimp [y]; linarith [cast_nonneg (α := ℝ) e.natAbs])
  change (Real.sqrt z)⁻¹ * ((log y) ^ p / y) ≤ _
  calc
    _ ≤ (2 / Real.sqrt y) * ((tailConstant p * (log x) ^ p * (y / x) ^ (1 / 4 : ℝ)) / y) :=
      mul_le_mul hG (div_le_div_of_nonneg_right hF hy.le) hNum (by positivity)
    _ = _ := by
      change (2 / Real.sqrt y) * ((tailConstant p * (log x) ^ p * (y / x) ^ (1 / 4 : ℝ)) / y) =
        2 * tailConstant p * (log x) ^ p * x ^ (-(1 / 4 : ℝ)) * y ^ (-(5 / 4 : ℝ))
      rw [sqrt_eq_rpow, div_rpow hy.le hx.le, rpow_neg hx.le, rpow_neg hy.le]
      have he' : y ^ (5 / 4 : ℝ) * y ^ (1 / 4 : ℝ) = y ^ (1 / 2 : ℝ) * y := by
        calc
          _ = y ^ ((5 / 4 : ℝ) + 1 / 4) := (rpow_add hy _ _).symm
          _ = y ^ ((1 / 2 : ℝ) + 1) := by norm_num
          _ = _ := by rw [rpow_add hy, rpow_one]
      have hpow : y ^ (1 / 4 : ℝ) / (y ^ (1 / 2 : ℝ) * y) = (y ^ (5 / 4 : ℝ))⁻¹ := by
        rw [← one_div]
        apply (div_eq_div_iff (mul_ne_zero (rpow_pos_of_pos hy _).ne' hy.ne')
          (rpow_pos_of_pos hy _).ne').2
        simpa only [one_mul, mul_comm (y ^ (1 / 4 : ℝ))] using he'
      calc
        _ = 2 * tailConstant p * log x ^ p * (x ^ (1 / 4 : ℝ))⁻¹ *
            (y ^ (1 / 4 : ℝ) / (y ^ (1 / 2 : ℝ) * y)) := by
          field_simp [hx.ne', hy.ne', (rpow_pos_of_pos hx _).ne', (rpow_pos_of_pos hy _).ne']
        _ = _ := by rw [hpow]
end SchroederConvolution

end
end Item38_SchroederConvolutionBounds

section Item38_SchroederConvolution

noncomputable section
open Filter
open scoped BigOperators Topology

namespace SchroederConvolution

def central (η : ℝ) (n : ℕ) : Finset ℤ :=
  Finset.Icc (-(floor (η * n) : ℤ)) (floor (η * n) : ℤ)

private theorem central_abs {η : ℝ} (hη : 0 ≤ η) {n : ℕ} {e : ℤ}
    (he : e ∈ central η n) : |(e : ℝ)| ≤ η * n := by
  have hm := mem_Icc.mp he
  have hlo : -((floor (η * n) : ℕ) : ℝ) ≤ (e : ℝ) := by exact_mod_cast hm.1
  have hhi : (e : ℝ) ≤ ((floor (η * n) : ℕ) : ℝ) := by exact_mod_cast hm.2
  exact (abs_le.mpr ⟨hlo, hhi⟩).trans (Nat.floor_le (mul_nonneg hη (cast_nonneg n)))

private theorem sqrt_ratio_bound {η n z : ℝ} (hη : 0 ≤ η) (hhalf : η ≤ 1 / 2)
    (hn : 0 < n) (hclose : |n - z| ≤ η * n) :
    n / 2 ≤ z ∧ Real.sqrt n / Real.sqrt z ≤ 2 ∧
      |Real.sqrt n / Real.sqrt z - 1| ≤ 2 * η := by
  have hz : n / 2 ≤ z := by
    have hnz := (le_abs_self (n - z)).trans hclose
    nlinarith [mul_le_mul_of_nonneg_right hhalf hn.le]
  have hz0 : 0 < z := lt_of_lt_of_le (by positivity) hz
  let a := Real.sqrt n
  let b := Real.sqrt z
  have ha : 0 < a := sqrt_pos.2 hn
  have hb : 0 < b := sqrt_pos.2 hz0
  have hsqA : a ^ 2 = n := sq_sqrt hn.le
  have hsqB : b ^ 2 = z := sq_sqrt hz0.le
  have htwo : a / b ≤ 2 := by
    apply (div_le_iff₀ hb).2
    by_contra! h
    nlinarith [mul_pos (sub_pos.mpr h) (show 0 < a + 2 * b by positivity)]
  have hd : 0 < b * (a + b) := by positivity
  have hnz : |a - b| * (a + b) = |n - z| := by
    rw [← abs_of_nonneg (show 0 ≤ a + b by positivity), ← abs_mul]
    congr 1
    nlinarith
  have hr : |a / b - 1| = |n - z| / (b * (a + b)) := by
    have he : a / b - 1 = (a - b) / b := by field_simp [hb.ne']
    rw [he, abs_div, abs_of_pos hb, ← hnz]
    field_simp [hb.ne', show a + b ≠ 0 by positivity]
  refine ⟨hz, htwo, ?_⟩
  change |a / b - 1| ≤ 2 * η
  rw [hr]
  apply (div_le_iff₀ hd).2
  have hden : n / 2 ≤ b * (a + b) := by nlinarith [mul_nonneg ha.le hb.le]
  exact hclose.trans (by nlinarith [mul_le_mul_of_nonneg_left hden (show 0 ≤ 2 * η by positivity)])

theorem eventually_uniform_central (G : ℤ → ℝ) (γ : ℝ)
    (hG : Tendsto (fun n : ℕ => Real.sqrt n * G n) atTop (𝓝 γ)) :
    ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧ η < 1 / 2 ∧
      ∀ᶠ n : ℕ in atTop, ∀ e ∈ central η n,
        |Real.sqrt n * G ((n : ℤ) - e) - γ| ≤ δ := by
  intro δ hδ
  let η := min (1 / 4 : ℝ) (δ / (8 * (|γ| + 1)))
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hη' : η < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
  refine ⟨η, hη, hη', ?_⟩
  have hδ' : 0 < δ / 4 := by positivity
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hG (δ / 4) hδ'
  filter_upwards [eventually_ge_atTop (2 * (N + 1))] with n hn
  intro e he
  have hAbs := central_abs hη.le he
  let z := (n : ℤ) - e
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hclose : |(n : ℝ) - (z : ℝ)| ≤ η * n := by
    change |(n : ℝ) - (((n : ℤ) - e : ℤ) : ℝ)| ≤ _
    push_cast
    convert hAbs using 1
    ring_nf
  obtain ⟨hlo, hratio, hdiff⟩ := sqrt_ratio_bound hη.le hη'.le hn0 hclose
  have hz0 : 0 < (z : ℝ) := lt_of_lt_of_le (by positivity) hlo
  have hzi : 0 ≤ z := by exact_mod_cast hz0.le
  have hzc : ((z.toNat : ℕ) : ℝ) = (z : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hzi
  have hNz : N ≤ z.toNat := by
    have hnR : (2 : ℝ) * ((N : ℝ) + 1) ≤ n := by exact_mod_cast hn
    have hNR : (N : ℝ) ≤ z.toNat := by rw [hzc]; linarith
    exact_mod_cast hNR
  have hg := hN z.toNat hNz
  rw [dist_eq, hzc, Int.toNat_of_nonneg hzi] at hg
  have hηgamma : 2 * η * |γ| ≤ δ / 2 := by
    have hmin := min_le_right (1 / 4 : ℝ) (δ / (8 * (|γ| + 1)))
    have hm := (le_div_iff₀ (show 0 < 8 * (|γ| + 1) by positivity)).1 hmin
    nlinarith [mul_nonneg hη.le (abs_nonneg γ)]
  let ratio := Real.sqrt (n : ℝ) / Real.sqrt (z : ℝ)
  have hratio_pos : 0 ≤ ratio := by dsimp [ratio]; positivity
  have hrew : Real.sqrt (n : ℝ) * G z - γ =
      ratio * (Real.sqrt (z : ℝ) * G z - γ) + (ratio - 1) * γ := by
    dsimp [ratio]
    field_simp [ne_of_gt (sqrt_pos.2 hz0)]
    ring
  change |Real.sqrt (n : ℝ) * G z - γ| ≤ δ
  rw [hrew]
  calc
    _ ≤ |ratio * (Real.sqrt (z : ℝ) * G z - γ)| + |(ratio - 1) * γ| := abs_add_le _ _
    _ = ratio * |Real.sqrt (z : ℝ) * G z - γ| + |ratio - 1| * |γ| := by
      rw [abs_mul, abs_mul, abs_of_nonneg hratio_pos]
    _ ≤ 2 * (δ / 4) + 2 * η * |γ| := add_le_add
      (mul_le_mul hratio hg.le (abs_nonneg _) (by norm_num))
      (mul_le_mul_of_nonneg_right hdiff (abs_nonneg _))
    _ ≤ δ := by linarith

theorem normalized_convolution_of_localization (G F : ℤ → ℝ) (p : ℕ) (γ M : ℝ)
    (hG : Tendsto (fun n : ℕ => Real.sqrt n * G n) atTop (𝓝 γ))
    (hF : ∀ e, 0 ≤ F e)
    (hmass : ∀ η : ℝ, 0 < η → η < 1 / 2 → Tendsto (fun n : ℕ =>
      (∑ e ∈ central η n, F e) / (log n) ^ (p + 1)) atTop (𝓝 M))
    (hTail : ∀ η : ℝ, 0 < η → η < 1 / 2 → Tendsto (fun n : ℕ =>
      Real.sqrt n / (log n) ^ (p + 1) *
        ((∑' e : ℤ, G ((n : ℤ) - e) * F e) - ∑ e ∈ central η n, G ((n : ℤ) - e) * F e))
        atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => Real.sqrt n / (log n) ^ (p + 1) *
      ∑' e : ℤ, G ((n : ℤ) - e) * F e) atTop (𝓝 (γ * M)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ := ε / (4 * (|M| + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨η, hη, hηHalf, hUniform⟩ := eventually_uniform_central G γ hG δ hδ
  let mass (n : ℕ) := (∑ e ∈ central η n, F e) / (log n) ^ (p + 1)
  have hMass := hmass η hη hηHalf
  have hOne : ∀ᶠ n : ℕ in atTop, dist (mass n) M < 1 :=
    (Metric.tendsto_nhds.mp hMass) 1 (by norm_num)
  have hSmall : ∀ᶠ n : ℕ in atTop, dist (mass n) M < ε / (4 * (|γ| + 1)) :=
    (Metric.tendsto_nhds.mp hMass) _ (by positivity)
  have hSmallTail := (Metric.tendsto_nhds.mp (hTail η hη hηHalf)) (ε / 4) (by positivity)
  rw [← eventually_atTop]
  filter_upwards [hUniform, hOne, hSmall, hSmallTail, eventually_ge_atTop (2 : ℕ)]
    with n hUniform hOne hSmall hSmallTail hn
  let scale := (log (n : ℝ)) ^ (p + 1)
  have hscale : 0 < scale := by
    exact pow_pos (log_pos (by exact_mod_cast (show 1 < n by omega))) _
  have hone : mass n ≤ |M| + 1 := by
    rw [dist_eq] at hOne
    linarith [le_abs_self (mass n - M), le_abs_self M]
  let near := ∑ e ∈ central η n, G ((n : ℤ) - e) * F e
  let full := ∑' e : ℤ, G ((n : ℤ) - e) * F e
  let b := Real.sqrt (n : ℝ) / scale
  have hExpand : b * near - γ * mass n =
      ∑ e ∈ central η n, (Real.sqrt n * G ((n : ℤ) - e) - γ) * (F e / scale) := by
    simp only [b, near, mass, scale, Finset.mul_sum, sum_div, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro e _
    ring
  have hCentral : |b * near - γ * mass n| ≤ ε / 4 := by
    rw [hExpand]
    calc
      _ ≤ ∑ e ∈ central η n, |(Real.sqrt n * G ((n : ℤ) - e) - γ) * (F e / scale)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ e ∈ central η n, δ * (F e / scale) := by
        refine Finset.sum_le_sum fun e he => ?_
        have hterm : 0 ≤ F e / scale := div_nonneg (hF e) hscale.le
        rw [abs_mul, abs_of_nonneg hterm]
        exact mul_le_mul_of_nonneg_right (hUniform e he) hterm
      _ = δ * mass n := by rw [← Finset.mul_sum, ← sum_div]
      _ ≤ δ * (|M| + 1) := mul_le_mul_of_nonneg_left hone hδ.le
      _ = ε / 4 := by
        dsimp [δ]
        field_simp [show |M| + 1 ≠ 0 by positivity]
  have hMassError : |γ * mass n - γ * M| ≤ ε / 4 := by
    rw [dist_eq] at hSmall
    rw [← mul_sub, abs_mul]
    refine (mul_le_mul_of_nonneg_left hSmall.le (abs_nonneg γ)).trans ?_
    apply (le_div_iff₀ (show 0 < (4 : ℝ) by norm_num)).2
    calc
      _ = ε * |γ| / (|γ| + 1) := by field_simp [show |γ| + 1 ≠ 0 by positivity]
      _ ≤ ε := by
        apply (div_le_iff₀ (show 0 < |γ| + 1 by positivity)).2
        nlinarith
      _ = _ := by ring
  have hTailError : |b * full - b * near| ≤ ε / 4 := by
    rw [← mul_sub]
    change |b * (full - near)| ≤ ε / 4
    simpa only [dist_eq, sub_zero] using hSmallTail.le
  change dist (b * full) (γ * M) < ε
  rw [dist_eq]
  have hsplit : b * full - γ * M = (b * full - b * near) + (b * near - γ * mass n) +
      (γ * mass n - γ * M) := by ring
  rw [hsplit]
  calc
    _ ≤ |(b * full - b * near) + (b * near - γ * mass n)| + |γ * mass n - γ * M| := abs_add_le _ _
    _ ≤ (|b * full - b * near| + |b * near - γ * mass n|) + |γ * mass n - γ * M| :=
      add_le_add (abs_add_le _ _) le_rfl
    _ < ε := by linarith

end SchroederConvolution

end
end Item38_SchroederConvolution

section Item38_SchroederLogSums

noncomputable section
open Filter Set MeasureTheory
open scoped BigOperators Topology

namespace SchroederLogSums

def term (p : ℕ) (x : ℝ) : ℝ := (log x) ^ p / x

def primitive (p : ℕ) (x : ℝ) : ℝ := (log x) ^ (p + 1) / (p + 1 : ℝ)

private theorem primitive_derivative (p : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (primitive p) (term p x) x := by
  have h := (((hasDerivAt_log hx.ne').pow (p + 1)).div_const (p + 1 : ℝ))
  have he : ((p + 1 : ℕ) : ℝ) * log x ^ (p + 1 - 1) * x⁻¹ / (p + 1 : ℝ) = term p x := by
    simp only [term, cast_add, cast_one, Nat.add_sub_cancel]
    have hp : (p : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hp, hx.ne']
  rw [he] at h
  convert h using 1 <;> rfl

private theorem term_antitone (p : ℕ) :
    AntitoneOn (term p) (Ici (Real.exp p)) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici _)
  · intro x hx
    have hp : 0 < x := (exp_pos _).trans_le hx
    exact ((((hasDerivAt_log hp.ne').pow p).div (hasDerivAt_id x) hp.ne').continuousAt).continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hx' : 0 < x := (exp_pos _).trans hx
    exact ((((hasDerivAt_log hx'.ne').pow p).div (hasDerivAt_id x) hx'.ne').differentiableAt).differentiableWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hx' : 0 < x := (exp_pos _).trans hx
    have hlog : (p : ℝ) ≤ log x := (Real.le_log_iff_exp_le hx').2 hx.le
    have hd := (((hasDerivAt_log hx'.ne').pow p).div (hasDerivAt_id x) hx'.ne').deriv
    change deriv (term p) x = _ at hd
    rw [hd]
    simp only [id, Pi.pow_apply]
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg x)
    rw [mul_assoc, inv_mul_cancel₀ hx'.ne', mul_one]
    cases p with
    | zero => norm_num
    | succ p =>
      simp only [cast_succ, Nat.succ_sub_one, pow_succ, mul_one]
      have hp : 0 ≤ log x := (cast_nonneg p.succ).trans hlog
      have hlog' : (p : ℝ) + 1 ≤ log x := by simpa only [cast_succ] using hlog
      nlinarith only [mul_le_mul_of_nonneg_right hlog' (pow_nonneg hp p)]

private theorem term_integral (p : ℕ) {k n : ℝ} (hk : 0 < k) (hkn : k ≤ n) :
    (∫ x in k..n, term p x) = primitive p n - primitive p k := by
  have hc : ContinuousOn (term p) (uIcc k n) := by
    intro x hx
    have hx0 : 0 < x := hk.trans_le ((uIcc_of_le hkn ▸ hx).1)
    exact ((((hasDerivAt_log hx0.ne').pow p).div (hasDerivAt_id x) hx0.ne').continuousAt).continuousWithinAt
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro x hx
    exact primitive_derivative p (hk.trans_le ((uIcc_of_le hkn ▸ hx).1))
  · exact hc.intervalIntegrable

private theorem term_telescope (p : ℕ) (k : ℝ) (length : ℕ) :
    (∑ i ∈ Finset.range length, term p (k + i)) -
      (∑ i ∈ Finset.range length, term p (k + ↑(i + 1))) = term p k - term p (k + length) := by
  induction length with
  | zero => simp
  | succ l ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    linarith

theorem partial_sum_bounds (p k length : ℕ) (hk : Real.exp p ≤ k) :
    primitive p (k + length : ℝ) - primitive p k ≤
      (∑ i ∈ Finset.range length, term p ((k : ℝ) + i)) ∧
    (∑ i ∈ Finset.range length, term p ((k : ℝ) + i)) ≤
      primitive p (k + length : ℝ) - primitive p k + term p k := by
  have hk0 := (exp_pos (p : ℝ)).trans_le hk
  have ha : AntitoneOn (term p) (Icc (k : ℝ) ((k : ℝ) + length)) :=
    (term_antitone p).mono (fun x hx => hk.trans hx.1)
  have hI := term_integral p hk0 (le_add_of_nonneg_right (cast_nonneg (α := ℝ) length))
  constructor
  · exact hI ▸ ha.integral_le_sum
  · have hs := ha.sum_le_integral
    have hd := term_telescope p (k : ℝ) length
    have hLast : 0 ≤ term p ((k : ℝ) + length) := by
      unfold term
      apply div_nonneg _ (by positivity)
      apply pow_nonneg
      have hOne : 1 ≤ (k : ℝ) := (Real.one_le_exp (cast_nonneg p)).trans hk
      exact log_nonneg (by linarith [cast_nonneg (α := ℝ) length])
    linarith

theorem partial_sum_normalized (p k : ℕ) (hk : Real.exp p ≤ k) :
    Tendsto (fun length : ℕ => (∑ i ∈ Finset.range length, term p ((k : ℝ) + i)) /
      (log ((k : ℝ) + length)) ^ (p + 1)) atTop (𝓝 (1 / (p + 1 : ℝ))) := by
  let D (length : ℕ) := (log ((k : ℝ) + length)) ^ (p + 1)
  have hbase : Tendsto (fun length : ℕ => (k : ℝ) + length) atTop atTop := by
    have h := (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).comp
      (tendsto_add_atTop_nat k)
    refine h.congr (fun n => ?_)
    change ((n + k : ℕ) : ℝ) = (k : ℝ) + n
    push_cast
    ring
  have hlog := Real.tendsto_log_atTop.comp hbase
  have hD : Tendsto D atTop atTop := by
    have h := (tendsto_rpow_atTop (show (0 : ℝ) < ((p + 1 : ℕ) : ℝ) by positivity)).comp hlog
    refine h.congr (fun n => ?_)
    change (log ((k : ℝ) + n)) ^ ((p + 1 : ℕ) : ℝ) = D n
    rw [rpow_natCast]
  have hInv : Tendsto (fun n => (D n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hD
  have hLow : Tendsto (fun n => 1 / (p + 1 : ℝ) - primitive p k * (D n)⁻¹) atTop
      (𝓝 (1 / (p + 1 : ℝ))) := by
    simpa only [mul_zero, sub_zero] using tendsto_const_nhds.sub (hInv.const_mul (primitive p k))
  have hHigh : Tendsto (fun n => 1 / (p + 1 : ℝ) - primitive p k * (D n)⁻¹ +
      term p k * (D n)⁻¹) atTop (𝓝 (1 / (p + 1 : ℝ))) := by
    simpa only [mul_zero, add_zero] using hLow.add (hInv.const_mul (term p k))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hLow hHigh ?_ ?_
  · filter_upwards [hD.eventually_gt_atTop 0] with n hn
    have h := div_le_div_of_nonneg_right (partial_sum_bounds p k n hk).1 hn.le
    change 1 / (p + 1 : ℝ) - primitive p k * (D n)⁻¹ ≤
      (∑ i ∈ Finset.range n, term p ((k : ℝ) + i)) / D n
    have e : (primitive p ((k : ℝ) + n) - primitive p k) / D n =
        1 / (p + 1 : ℝ) - primitive p k * (D n)⁻¹ := by
      change (D n / (p + 1 : ℝ) - primitive p k) / D n = _
      field_simp [hn.ne', show (p + 1 : ℝ) ≠ 0 by positivity]
    rw [e] at h
    exact h
  · filter_upwards [hD.eventually_gt_atTop 0] with n hn
    have h := div_le_div_of_nonneg_right (partial_sum_bounds p k n hk).2 hn.le
    change (∑ i ∈ Finset.range n, term p ((k : ℝ) + i)) / D n ≤
      1 / (p + 1 : ℝ) - primitive p k * (D n)⁻¹ + term p k * (D n)⁻¹
    have e : (primitive p ((k : ℝ) + n) - primitive p k + term p k) / D n =
        1 / (p + 1 : ℝ) - primitive p k * (D n)⁻¹ + term p k * (D n)⁻¹ := by
      change (D n / (p + 1 : ℝ) - primitive p k + term p k) / D n = _
      field_simp [hn.ne', show (p + 1 : ℝ) ≠ 0 by positivity]
    rw [e] at h
    exact h

theorem partial_sum_of_equivalent (p : ℕ) (F : ℕ → ℝ) (c : ℝ)
    (hF : Tendsto (fun n : ℕ => F n / term p n) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, F i) / (log n) ^ (p + 1))
      atTop (𝓝 (c / (p + 1 : ℝ))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hF (ε / 8) (by positivity)
  obtain ⟨k₀, hk₀⟩ := exists_nat_ge (Real.exp (p : ℝ))
  let k := max K (max k₀ 2)
  have hKk : K ≤ k := le_max_left _ _
  have hk₂ : 2 ≤ k := (le_max_right k₀ 2).trans (le_max_right K _)
  have hk : Real.exp p ≤ k := hk₀.trans (by exact_mod_cast (le_max_left k₀ 2).trans (le_max_right K _))
  let D (length : ℕ) := (log ((k : ℝ) + length)) ^ (p + 1)
  let harmonic (length : ℕ) := (∑ i ∈ Finset.range length, term p ((k : ℝ) + i)) / D length
  have hh : Tendsto harmonic atTop (𝓝 (1 / (p + 1 : ℝ))) := partial_sum_normalized p k hk
  let head := ∑ i ∈ Finset.range k, F i
  have hD : Tendsto D atTop atTop := by
    have hb : Tendsto (fun length : ℕ => (k : ℝ) + length) atTop atTop := by
      have h := (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).comp
        (tendsto_add_atTop_nat k)
      refine h.congr (fun n => ?_)
      change ((n + k : ℕ) : ℝ) = (k : ℝ) + n
      push_cast
      ring
    have h := (tendsto_rpow_atTop (show (0 : ℝ) < ((p + 1 : ℕ) : ℝ) by positivity)).comp
      (Real.tendsto_log_atTop.comp hb)
    refine h.congr (fun n => ?_)
    change (log ((k : ℝ) + n)) ^ ((p + 1 : ℕ) : ℝ) = D n
    rw [rpow_natCast]
  have hInv : Tendsto (fun n => (D n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hD
  have hhead : Tendsto (fun length => head / D length) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using hInv.const_mul head
  have hc : Tendsto (fun length => c * harmonic length) atTop (𝓝 (c / (p + 1 : ℝ))) := by
    simpa only [div_eq_mul_inv, one_mul] using hh.const_mul c
  have h₁ := (Metric.tendsto_nhds.mp hhead) (ε / 4) (by positivity)
  have h₂ := (Metric.tendsto_nhds.mp hc) (ε / 4) (by positivity)
  have h₃ : ∀ᶠ length : ℕ in atTop, harmonic length < 2 := by
    refine hh.eventually_lt_const ?_
    apply (div_lt_iff₀ (by positivity)).2
    nlinarith [cast_nonneg (α := ℝ) p]
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h₁.and (h₂.and (h₃.and (hD.eventually_gt_atTop 0))))
  refine ⟨k + N, fun n hn => ?_⟩
  let length := n - k
  have hlength : N ≤ length := by dsimp [length]; omega
  obtain ⟨hhead', hc', hhar, hden⟩ := hN length hlength
  have hn' : k + length = n := by dsimp [length]; omega
  have hCast : (k : ℝ) + length = (n : ℝ) := by exact_mod_cast hn'
  have hTail : |(∑ i ∈ Finset.range length, F (k + i)) -
      c * (∑ i ∈ Finset.range length, term p ((k : ℝ) + i))| ≤
        (ε / 8) * (∑ i ∈ Finset.range length, term p ((k : ℝ) + i)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    have hi : K ≤ k + i := by omega
    have h := hK (k + i) hi
    rw [dist_eq] at h
    have hki : (1 : ℝ) < (k : ℝ) + i := by exact_mod_cast (show 1 < k + i by omega)
    have hterm : 0 < term p ((k : ℝ) + i) :=
      div_pos (pow_pos (log_pos hki) _) (zero_lt_one.trans hki)
    rw [cast_add] at h
    have he : F (k + i) / term p ((k : ℝ) + i) - c =
        (F (k + i) - c * term p ((k : ℝ) + i)) / term p ((k : ℝ) + i) := by
      field_simp [hterm.ne']
    rw [he, abs_div, abs_of_pos hterm] at h
    exact ((div_lt_iff₀ hterm).1 h).le
  have herror : |(∑ i ∈ Finset.range length, F (k + i)) / D length - c * harmonic length| < ε / 4 := by
    change |(∑ i ∈ Finset.range length, F (k + i)) / D length -
      c * ((∑ i ∈ Finset.range length, term p ((k : ℝ) + i)) / D length)| < ε / 4
    rw [← mul_div_assoc, ← sub_div, abs_div, abs_of_pos hden]
    refine (div_le_div_of_nonneg_right hTail hden.le).trans_lt ?_
    rw [mul_div_assoc]
    change ε / 8 * harmonic length < ε / 4
    nlinarith [mul_lt_mul_of_pos_left hhar (show (0 : ℝ) < ε / 8 by positivity)]
  rw [dist_eq, ← hCast]
  rw [← hn', Finset.sum_range_add]
  change |(head + ∑ i ∈ Finset.range length, F (k + i)) / D length - c / (p + 1 : ℝ)| < ε
  rw [add_div, add_sub_assoc]
  have he : (∑ i ∈ Finset.range length, F (k + i)) / D length - c / (p + 1 : ℝ) =
      ((∑ i ∈ Finset.range length, F (k + i)) / D length - c * harmonic length) +
        (c * harmonic length - c / (p + 1 : ℝ)) := by ring
  rw [he]
  rw [dist_eq, sub_zero] at hhead'
  rw [dist_eq] at hc'
  calc
    _ ≤ |head / D length| + |((∑ i ∈ Finset.range length, F (k + i)) / D length -
          c * harmonic length) + (c * harmonic length - c / (p + 1 : ℝ))| := abs_add_le _ _
    _ ≤ |head / D length| + (|((∑ i ∈ Finset.range length, F (k + i)) / D length -
          c * harmonic length)| + |c * harmonic length - c / (p + 1 : ℝ)|) :=
        add_le_add le_rfl (abs_add_le _ _)
    _ < ε := by linarith

end SchroederLogSums

end
end Item38_SchroederLogSums

section Item38_SchroederConvolutionMass

noncomputable section
open Filter
open scoped BigOperators Topology

namespace SchroederConvolution

theorem symmetric_sum (F : ℤ → ℝ) (hF : ∀ x, F (-x) = F x) (m : ℕ) :
    (∑ e ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), F e) = 2 * (∑ i ∈ Finset.range (m + 1), F i) - F 0 := by
  let L := Finset.Ico (-(m : ℤ)) 0
  let R := Finset.Ioc (0 : ℤ) m
  let P := Finset.Icc (0 : ℤ) m
  have hNeg : (∑ e ∈ L, F e) = ∑ e ∈ R, F e := by
    refine Finset.sum_bij (fun e _ => -e) ?_ ?_ ?_ ?_
    · intro e he
      have hl := mem_Ico.mp he
      exact mem_Ioc.mpr ⟨by omega, by omega⟩
    · intro e₁ _ e₂ _ h
      omega
    · intro e he
      have hr := mem_Ioc.mp he
      exact ⟨-e, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro e _
      exact (hF e).symm
  have hUnion : Finset.Icc (-(m : ℤ)) (m : ℤ) = L ∪ P := by
    ext e
    simp only [mem_Icc, Finset.mem_union, L, P, mem_Ico]
    omega
  have hdisj : Disjoint L P := Finset.disjoint_left.mpr fun e hL hP =>
    ((mem_Ico.mp hL).2.not_ge (mem_Icc.mp hP).1)
  have hP : P = insert 0 R := by
    ext e
    simp only [P, R, mem_Icc, Finset.mem_insert, mem_Ioc]
    omega
  have hz : (0 : ℤ) ∉ R := by simp [R]
  have hSumP : (∑ e ∈ P, F e) = ∑ i ∈ Finset.range (m + 1), F i := by
    unfold P
    rw [Int.Icc_eq_finset_map, sum_map]
    simp [Function.Embedding.trans_apply]
  rw [hUnion, Finset.sum_union hdisj, hNeg, ← hSumP, hP, Finset.sum_insert hz]
  ring

private theorem log_cutoff_ratio (η : ℝ) (hη : 0 < η) :
    Tendsto (fun n : ℕ => log ((floor (η * n) + 1 : ℕ) : ℝ) / log n)
      atTop (𝓝 1) := by
  have hLog : Tendsto (fun n : ℕ => log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun n : ℕ => (log n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hLog
  have hl : Tendsto (fun n : ℕ => 1 + log η * (log n)⁻¹) atTop (𝓝 1) := by
    simpa only [mul_zero, add_zero] using tendsto_const_nhds.add (hinv.const_mul (log η))
  have hu : Tendsto (fun n : ℕ => 1 + log (η + 1) * (log n)⁻¹) atTop (𝓝 1) := by
    simpa only [mul_zero, add_zero] using tendsto_const_nhds.add (hinv.const_mul (log (η + 1)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    have hnR : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    have hf : η * n ≤ ((floor (η * n) + 1 : ℕ) : ℝ) := by
      exact (Nat.lt_floor_add_one _).le.trans_eq (cast_succ _).symm
    have hh := log_le_log (mul_pos hη (zero_lt_one.trans hnR)) hf
    rw [log_mul hη.ne' (zero_lt_one.trans hnR).ne'] at hh
    have hln := log_pos hnR
    have hdiv := div_le_div_of_nonneg_right hh hln.le
    rw [add_div, div_self hln.ne', div_eq_mul_inv] at hdiv
    exact add_comm (log η * (log n)⁻¹) 1 ▸ hdiv
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    have hnR : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    have hf : ((floor (η * n) + 1 : ℕ) : ℝ) ≤ (η + 1) * n := by
      rw [cast_succ]
      linarith [Nat.floor_le (mul_nonneg hη.le (cast_nonneg (α := ℝ) n))]
    have hh := log_le_log (show (0 : ℝ) < ((floor (η * n) + 1 : ℕ) : ℝ) by positivity) hf
    rw [log_mul (show (η + 1) ≠ 0 by positivity) (zero_lt_one.trans hnR).ne'] at hh
    have hln := log_pos hnR
    have hdiv := div_le_div_of_nonneg_right hh hln.le
    rw [add_div, div_self hln.ne', div_eq_mul_inv] at hdiv
    exact add_comm (log (η + 1) * (log n)⁻¹) 1 ▸ hdiv

theorem central_mass_limit (F : ℤ → ℝ) (p : ℕ) (c η : ℝ) (hη : 0 < η)
    (hEven : ∀ x, F (-x) = F x)
    (hF : Tendsto (fun n : ℕ => F n / SchroederLogSums.term p n) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => (∑ e ∈ central η n, F e) / (log n) ^ (p + 1)) atTop
      (𝓝 (2 * c / (p + 1 : ℝ))) := by
  let cutoff (n : ℕ) := floor (η * n) + 1
  have hfloor : Tendsto (fun n : ℕ => floor (η * n)) atTop atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_natCast_atTop_atTop :
      Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).const_mul_atTop hη)
  have hcut : Tendsto cutoff atTop atTop := (tendsto_add_atTop_nat 1).comp hfloor
  have hmass := (SchroederLogSums.partial_sum_of_equivalent p (fun n => F n) c hF).comp hcut
  have hratio := (log_cutoff_ratio η hη).pow (p + 1)
  rw [one_pow] at hratio
  let positiveSum (n : ℕ) := ∑ i ∈ Finset.range (cutoff n), F i
  have hpos : Tendsto (fun n : ℕ => positiveSum n / (log n) ^ (p + 1)) atTop
      (𝓝 (c / (p + 1 : ℝ))) := by
    have h := hmass.mul hratio
    rw [mul_one] at h
    refine h.congr' ?_
    filter_upwards [hcut.eventually_ge_atTop 2, eventually_ge_atTop (2 : ℕ)] with n hc hn
    have hcutLog := log_pos (show (1 : ℝ) < cutoff n by exact_mod_cast (show 1 < cutoff n by omega))
    have hnLog := log_pos (show (1 : ℝ) < n by exact_mod_cast (show 1 < n by omega))
    change positiveSum n / log (cutoff n) ^ (p + 1) *
      (log (cutoff n) / log n) ^ (p + 1) = _
    rw [div_pow]
    field_simp [hcutLog.ne', hnLog.ne']
  have hlog : Tendsto (fun n : ℕ => log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hp : Tendsto (fun n : ℕ => (log n) ^ (p + 1)) atTop atTop := by
    have h := (tendsto_rpow_atTop (show (0 : ℝ) < ((p + 1 : ℕ) : ℝ) by positivity)).comp hlog
    refine h.congr (fun n => ?_)
    change (log n) ^ ((p + 1 : ℕ) : ℝ) = (log n) ^ (p + 1)
    rw [rpow_natCast]
  have hzero : Tendsto (fun n : ℕ => F 0 / (log n) ^ (p + 1)) atTop (𝓝 0) := by
    have hInv : Tendsto (fun n : ℕ => ((log n) ^ (p + 1))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hp
    simpa only [div_eq_mul_inv, mul_zero] using hInv.const_mul (F 0)
  have hfinal := (hpos.const_mul 2).sub hzero
  rw [sub_zero, ← mul_div_assoc] at hfinal
  refine hfinal.congr (fun n => ?_)
  rw [central, symmetric_sum F hEven, sub_div, mul_div_assoc]

end SchroederConvolution

end
end Item38_SchroederConvolutionMass

section Item38_SchroederConvolutionExterior

noncomputable section
open Filter
open scoped BigOperators Topology

namespace SchroederConvolution

theorem greenEnvelope_nonneg (e : ℤ) : 0 ≤ greenEnvelope e := by
  unfold greenEnvelope
  positivity

theorem sourceEnvelope_nonneg (p : ℕ) (e : ℤ) : 0 ≤ sourceEnvelope p e := by
  unfold sourceEnvelope
  apply div_nonneg _ (by positivity)
  apply pow_nonneg
  exact log_nonneg (by linarith [cast_nonneg (α := ℝ) e.natAbs])

private theorem green_interval_le (N : ℕ) :
    (∑ e ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), greenEnvelope e) ≤
      4 * Real.sqrt ((N : ℝ) + 1) := by
  rw [symmetric_sum greenEnvelope (fun e => by simp [greenEnvelope]) N]
  have hs : (∑ i ∈ Finset.range (N + 1), greenEnvelope (i : ℤ)) ≤
      ∑ i ∈ Finset.range (N + 1), (Real.sqrt ((i : ℝ) + 1))⁻¹ := by
    apply Finset.sum_le_sum
    intro i _
    simp only [greenEnvelope, Int.natAbs_natCast]
    have hp : 0 < Real.sqrt ((i : ℝ) + 1) := sqrt_pos.2 (by positivity)
    exact inv_le_inv₀ (sqrt_pos.2 (by positivity)) hp |>.2
      (sqrt_le_sqrt (by ring_nf; norm_num))
  have he := hs.trans (sum_inv_sqrt_le (N + 1))
  rw [cast_succ] at he
  linarith [greenEnvelope_nonneg 0]

def middle (η : ℝ) (n : ℕ) : Finset ℤ :=
  (Finset.Icc (-(2 * (n : ℤ))) (2 * (n : ℤ))).filter (fun e => e ∉ central η n)

theorem middle_envelope_sum_le (p n : ℕ) {η : ℝ} (hη : 0 < η) (hn : 0 < n) :
    (∑ e ∈ middle η n, greenEnvelope ((n : ℤ) - e) * sourceEnvelope p e) ≤
      (8 * (2 : ℝ) ^ p / η) * (log (2 + (n : ℝ))) ^ p / Real.sqrt n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  let B := (2 : ℝ) ^ p * (log (2 + (n : ℝ))) ^ p
  have hlog : 0 ≤ log (2 + (n : ℝ)) := by
    exact log_nonneg (by linarith [cast_nonneg (α := ℝ) n])
  have hB : 0 ≤ B := mul_nonneg (by positivity) (pow_nonneg hlog _)
  have hSrc (e : ℤ) (he : e ∈ middle η n) : sourceEnvelope p e ≤ B / (η * n) := by
    obtain ⟨hnear, hfar⟩ := mem_filter.mp he
    have habs : e.natAbs ≤ 2 * n := by
      have hm := mem_Icc.mp hnear
      have hh := abs_le.mpr hm
      rw [← Int.natCast_natAbs] at hh
      exact_mod_cast hh
    have hLower : η * n < (e.natAbs : ℝ) := by
      have hN : floor (η * n) < e.natAbs := by
        by_contra! h
        apply hfar
        have hi : (e.natAbs : ℤ) ≤ (floor (η * n) : ℤ) := by exact_mod_cast h
        rw [Int.natCast_natAbs] at hi
        exact mem_Icc.mpr (abs_le.mp hi)
      exact (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hN)
    have hUpper : 2 + (e.natAbs : ℝ) ≤ (2 + (n : ℝ)) ^ 2 := by
      have hi : (e.natAbs : ℝ) ≤ 2 * n := by exact_mod_cast habs
      nlinarith
    have hlog' := log_le_log (show (0 : ℝ) < 2 + (e.natAbs : ℝ) by positivity) hUpper
    rw [Real.log_pow] at hlog'
    have hPow := pow_le_pow_left₀ (log_nonneg (by
      linarith [cast_nonneg (α := ℝ) e.natAbs])) hlog' p
    simp only [cast_ofNat, mul_pow] at hPow
    unfold sourceEnvelope
    exact (div_le_div_of_nonneg_right hPow (by positivity)).trans
      (div_le_div_of_nonneg_left hB (mul_pos hη hn0) (by linarith))
  have hGreen : (∑ e ∈ middle η n, greenEnvelope ((n : ℤ) - e)) ≤ 8 * Real.sqrt n := by
    let g (e : ℤ) := (n : ℤ) - e
    have hinj : Injective g := fun x y e => by dsimp [g] at e; omega
    have hSubset : (middle η n).image g ⊆ Finset.Icc (-(3 * (n : ℤ))) (3 * (n : ℤ)) := by
      intro z hz
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hz
      have hh := mem_Icc.mp (mem_filter.mp he).1
      exact mem_Icc.mpr ⟨by dsimp [g]; omega, by dsimp [g]; omega⟩
    have hS : Real.sqrt ((3 : ℝ) * n + 1) ≤ 2 * Real.sqrt (n : ℝ) := by
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hh := sqrt_le_sqrt (show (3 : ℝ) * n + 1 ≤ 4 * n by linarith)
      rwa [sqrt_mul (show (0 : ℝ) ≤ 4 by norm_num), show Real.sqrt 4 = 2 by norm_num] at hh
    calc
      _ = ∑ z ∈ (middle η n).image g, greenEnvelope z :=
        (Finset.sum_image (fun _ _ _ _ h => hinj h)).symm
      _ ≤ ∑ z ∈ Finset.Icc (-(3 * (n : ℤ))) (3 * (n : ℤ)), greenEnvelope z :=
        Finset.sum_le_sum_of_subset_of_nonneg hSubset fun z _ _ => greenEnvelope_nonneg z
      _ ≤ 4 * Real.sqrt ((3 : ℝ) * n + 1) := by exact_mod_cast green_interval_le (3 * n)
      _ ≤ _ := by linarith
  calc
    _ ≤ ∑ e ∈ middle η n, greenEnvelope ((n : ℤ) - e) * (B / (η * n)) :=
      Finset.sum_le_sum fun e he => mul_le_mul_of_nonneg_left (hSrc e he) (greenEnvelope_nonneg _)
    _ ≤ (8 * Real.sqrt (n : ℝ)) * (B / (η * n)) := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right hGreen (div_nonneg hB (by positivity))
    _ = _ := by
      have hSqrt : Real.sqrt (n : ℝ) / (n : ℝ) = (Real.sqrt (n : ℝ))⁻¹ := by
        field_simp [hn0.ne', (sqrt_pos.2 hn0).ne']
        simpa only [pow_two] using sq_sqrt hn0.le
      calc
        _ = (8 * B / η) * (Real.sqrt (n : ℝ) / (n : ℝ)) := by
          field_simp [hη.ne', hn0.ne']
        _ = _ := by rw [hSqrt]; dsimp [B]; ring

def farEnvelope (p n : ℕ) (e : ℤ) : ℝ :=
  if 2 * n < e.natAbs then greenEnvelope ((n : ℤ) - e) * sourceEnvelope p e else 0

theorem far_envelope_sum_le (p n : ℕ) (hn : 0 < n) (hexp : Real.exp 1 ≤ 2 + (n : ℝ)) :
    Summable (farEnvelope p n) ∧
      (∑' e : ℤ, farEnvelope p n e) ≤
        16 * tailConstant p * (log (2 + (n : ℝ))) ^ p / Real.sqrt n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  let B := 2 * tailConstant p * (log (2 + (n : ℝ))) ^ p
  let K := B * (2 + (n : ℝ)) ^ (-(1 / 4 : ℝ))
  have hlog : 0 ≤ log (2 + (n : ℝ)) := by
    exact log_nonneg (by linarith)
  have hB : 0 ≤ B := by
    unfold B tailConstant
    exact mul_nonneg (by positivity) (pow_nonneg hlog _)
  have hK : 0 ≤ K := mul_nonneg hB (rpow_nonneg (by positivity) _)
  have hpoint (e : ℤ) : farEnvelope p n e ≤ K * farPower (2 * n) (-(5 / 4 : ℝ)) e := by
    by_cases he : 2 * n < e.natAbs
    · unfold farEnvelope farPower
      rw [if_pos he, if_pos he]
      refine (far_envelope_product_le p n e hexp he.le).trans ?_
      apply mul_le_mul_of_nonneg_left _ hK
      exact Real.rpow_le_rpow_of_nonpos (by exact_mod_cast (show 0 < e.natAbs by omega))
        (by linarith) (by norm_num)
    · simp [farEnvelope, farPower, he]
  have hdom := (summable_farPower (2 * n) (by norm_num : (-(5 / 4) : ℝ) < -1)).mul_left K
  have hSummable := hdom.of_nonneg_of_le (fun e => by
    unfold farEnvelope
    split
    · exact mul_nonneg (greenEnvelope_nonneg _) (sourceEnvelope_nonneg p _)
    · exact le_rfl) hpoint
  refine ⟨hSummable, ?_⟩
  have hN : 0 < 2 * n := Nat.mul_pos (by decide) hn
  have hpow := farPower_tsum_le hN (by norm_num : (-(5 / 4) : ℝ) < -1)
  have hpow' : (∑' e : ℤ, farPower (2 * n) (-(5 / 4 : ℝ)) e) ≤
      8 * ((2 : ℝ) * n) ^ (-(1 / 4 : ℝ)) := by
    refine hpow.trans_eq ?_
    push_cast
    norm_num [div_eq_mul_inv]
    ring
  have hpowX : (2 + (n : ℝ)) ^ (-(1 / 4 : ℝ)) ≤ (n : ℝ) ^ (-(1 / 4 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hn0 (by linarith) (by norm_num)
  have hpowN : ((2 : ℝ) * n) ^ (-(1 / 4 : ℝ)) ≤ (n : ℝ) ^ (-(1 / 4 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hn0 (by linarith) (by norm_num)
  calc
    _ ≤ ∑' e : ℤ, K * farPower (2 * n) (-(5 / 4 : ℝ)) e := hSummable.tsum_le_tsum hpoint hdom
    _ ≤ K * (8 * ((2 : ℝ) * n) ^ (-(1 / 4 : ℝ))) := by
      rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left hpow' hK
    _ ≤ (B * (n : ℝ) ^ (-(1 / 4 : ℝ))) * (8 * (n : ℝ) ^ (-(1 / 4 : ℝ))) := by
      dsimp [K]
      gcongr
    _ = _ := by
      have he : (n : ℝ) ^ (-(1 / 4 : ℝ)) * (n : ℝ) ^ (-(1 / 4 : ℝ)) = (Real.sqrt n)⁻¹ := by
        rw [← rpow_add hn0, sqrt_eq_rpow, ← rpow_neg hn0.le]
        norm_num
      rw [show (B * (n : ℝ) ^ (-(1 / 4 : ℝ))) * (8 * (n : ℝ) ^ (-(1 / 4 : ℝ))) =
        8 * B * ((n : ℝ) ^ (-(1 / 4 : ℝ)) * (n : ℝ) ^ (-(1 / 4 : ℝ))) by ring,
        he, div_eq_mul_inv]
      dsimp only [B]
      ring

private theorem central_subset_middle_interval {η : ℝ} (hη : 0 < η) (hη' : η < 1 / 2) (n : ℕ) :
    central η n ⊆ Finset.Icc (-(2 * (n : ℤ))) (2 * (n : ℤ)) := by
  intro e he
  have hcut : floor (η * n) ≤ 2 * n := by
    have h := Nat.floor_le (mul_nonneg hη.le (cast_nonneg (α := ℝ) n))
    have h' := mul_le_mul_of_nonneg_right (show η ≤ (2 : ℝ) by linarith) (cast_nonneg (α := ℝ) n)
    exact_mod_cast h.trans h'
  have hh := mem_Icc.mp he
  have hcut' : (floor (η * n) : ℤ) ≤ 2 * n := by exact_mod_cast hcut
  exact mem_Icc.mpr ⟨(neg_le_neg hcut').trans hh.1, hh.2.trans hcut'⟩

theorem convolution_exterior_bound (G F : ℤ → ℝ) (p n : ℕ) {Cg Cf η : ℝ}
    (hCg : 0 ≤ Cg) (hCf : 0 ≤ Cf) (hη : 0 < η) (hη' : η < 1 / 2)
    (hn : 0 < n) (hexp : Real.exp 1 ≤ 2 + (n : ℝ))
    (hG : ∀ z, |G z| ≤ Cg * greenEnvelope z) (hF : ∀ e, |F e| ≤ Cf * sourceEnvelope p e) :
    Summable (fun e : ℤ => |G ((n : ℤ) - e) * F e|) ∧
    |(∑' e : ℤ, G ((n : ℤ) - e) * F e) - ∑ e ∈ central η n, G ((n : ℤ) - e) * F e| ≤
      (Cg * Cf * (8 * (2 : ℝ) ^ p / η + 16 * tailConstant p)) *
        (log (2 + (n : ℝ))) ^ p / Real.sqrt n := by
  classical
  let w (e : ℤ) := G ((n : ℤ) - e) * F e
  let u (e : ℤ) := if e ∈ central η n then w e else 0
  let v (e : ℤ) := if e ∈ middle η n then w e else 0
  let t (e : ℤ) := if 2 * n < e.natAbs then w e else 0
  have hUZero (e : ℤ) (h : e ∉ central η n) : u e = 0 := if_neg h
  have hVZero (e : ℤ) (h : e ∉ middle η n) : v e = 0 := if_neg h
  have hu : Summable u := summable_of_ne_finset_zero hUZero
  have hv : Summable v := summable_of_ne_finset_zero hVZero
  have hDom (e : ℤ) : |w e| ≤ Cg * Cf * (greenEnvelope ((n : ℤ) - e) * sourceEnvelope p e) := by
    change |G ((n : ℤ) - e) * F e| ≤ _
    rw [abs_mul]
    exact (mul_le_mul (hG _) (hF e) (abs_nonneg _) (mul_nonneg hCg (greenEnvelope_nonneg _))).trans_eq (by ring)
  obtain ⟨hFarS, hFar⟩ := far_envelope_sum_le p n hn hexp
  have htPoint (e : ℤ) : |t e| ≤ Cg * Cf * farEnvelope p n e := by
    by_cases h : 2 * n < e.natAbs
    · simpa [t, farEnvelope, h] using hDom e
    · simp [t, farEnvelope, h]
  have htNorm : Summable (fun e => |t e|) :=
    (hFarS.mul_left (Cg * Cf)).of_nonneg_of_le (fun _ => abs_nonneg _) htPoint
  have ht : Summable t := by
    have he : Summable (fun e => ‖t e‖) := by simpa only [norm_eq_abs] using htNorm
    exact he.of_norm
  have hsum (e : ℤ) : w e = u e + v e + t e := by
    have hIn : e ∈ Finset.Icc (-(2 * (n : ℤ))) (2 * (n : ℤ)) ↔ ¬ 2 * n < e.natAbs := by
      rw [not_lt]
      constructor
      · intro h
        have he := abs_le.mpr (mem_Icc.mp h)
        rw [← Int.natCast_natAbs] at he
        exact_mod_cast he
      · intro h
        have he : (e.natAbs : ℤ) ≤ 2 * (n : ℤ) := by exact_mod_cast h
        rw [Int.natCast_natAbs] at he
        exact mem_Icc.mpr (abs_le.mp he)
    by_cases hc : e ∈ central η n
    · have hno := hIn.1 (central_subset_middle_interval hη hη' n hc)
      have hm : e ∉ middle η n := fun hm => (mem_filter.mp hm).2 hc
      simp only [u, v, t, if_pos hc, if_neg hm, if_neg hno, add_zero]
    · by_cases h : 2 * n < e.natAbs
      · have hno : e ∉ Finset.Icc (-(2 * (n : ℤ))) (2 * (n : ℤ)) := fun he => hIn.1 he h
        have hm : e ∉ middle η n := fun hm => hno (mem_filter.mp hm).1
        simp only [u, v, t, if_neg hc, if_neg hm, if_pos h, zero_add]
      · have hin := hIn.2 h
        have hm : e ∈ middle η n := mem_filter.mpr ⟨hin, hc⟩
        simp only [u, v, t, if_neg hc, if_pos hm, if_neg h, zero_add, add_zero]
  have hAbsU : Summable (fun e => |u e|) :=
    summable_of_ne_finset_zero (s := central η n) fun e h => by rw [hUZero e h, abs_zero]
  have hAbsV : Summable (fun e => |v e|) :=
    summable_of_ne_finset_zero (s := middle η n) fun e h => by rw [hVZero e h, abs_zero]
  have hAbsW : Summable (fun e => |w e|) :=
    ((hAbsU.add hAbsV).add htNorm).of_nonneg_of_le (fun _ => abs_nonneg _) fun e => by
      rw [hsum e]
      exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  refine ⟨hAbsW, ?_⟩
  have hUSum : (∑' e, u e) = ∑ e ∈ central η n, w e := by
    rw [tsum_eq_sum hUZero]
    exact Finset.sum_congr rfl fun e he => by simp [u, he]
  have hVSum : (∑' e, v e) = ∑ e ∈ middle η n, w e := by
    rw [tsum_eq_sum hVZero]
    exact Finset.sum_congr rfl fun e he => by simp [v, he]
  have hsplit : (∑' e, w e) - ∑ e ∈ central η n, w e =
      (∑ e ∈ middle η n, w e) + ∑' e, t e := by
    rw [tsum_congr hsum, (hu.add hv).tsum_add ht, hu.tsum_add hv, hUSum, hVSum]
    ring
  have hMid : |∑ e ∈ middle η n, w e| ≤
      Cg * Cf * ((8 * (2 : ℝ) ^ p / η) * log (2 + (n : ℝ)) ^ p / Real.sqrt n) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hsum := Finset.sum_le_sum fun e (_ : e ∈ middle η n) => hDom e
    rw [← Finset.mul_sum] at hsum
    exact hsum.trans (mul_le_mul_of_nonneg_left (middle_envelope_sum_le p n hη hn) (mul_nonneg hCg hCf))
  have hFar' : |∑' e, t e| ≤
      Cg * Cf * (16 * tailConstant p * log (2 + (n : ℝ)) ^ p / Real.sqrt n) := by
    have hNorm : Summable (fun e => ‖t e‖) := by simpa only [norm_eq_abs] using htNorm
    have hs := htNorm.tsum_le_tsum htPoint (hFarS.mul_left (Cg * Cf))
    rw [tsum_mul_left] at hs
    have hAbs : |∑' e, t e| ≤ ∑' e, |t e| := by
      simpa only [norm_eq_abs] using norm_tsum_le_tsum_norm hNorm
    exact hAbs.trans (hs.trans (mul_le_mul_of_nonneg_left hFar (mul_nonneg hCg hCf)))
  change |(∑' e, w e) - ∑ e ∈ central η n, w e| ≤ _
  rw [hsplit]
  exact ((abs_add_le _ _).trans (add_le_add hMid hFar')).trans_eq (by ring)

end SchroederConvolution

end
end Item38_SchroederConvolutionExterior

section Item38_SchroederCriticalConvolution

noncomputable section
open Filter
open scoped BigOperators Topology

namespace SchroederConvolution

private theorem exterior_negligible (G F : ℤ → ℝ) (p : ℕ) {Cg Cf η : ℝ}
    (hCg : 0 ≤ Cg) (hCf : 0 ≤ Cf) (hη : 0 < η) (hη' : η < 1 / 2)
    (hG : ∀ z, |G z| ≤ Cg * greenEnvelope z) (hF : ∀ e, |F e| ≤ Cf * sourceEnvelope p e) :
    Tendsto (fun n : ℕ => Real.sqrt n / (log n) ^ (p + 1) *
      ((∑' e : ℤ, G ((n : ℤ) - e) * F e) - ∑ e ∈ central η n, G ((n : ℤ) - e) * F e))
      atTop (𝓝 0) := by
  let C := Cg * Cf * (8 * (2 : ℝ) ^ p / η + 16 * tailConstant p)
  let K := C * (2 : ℝ) ^ p
  have hC : 0 ≤ C := by
    unfold C tailConstant
    positivity
  have hLog : Tendsto (fun n : ℕ => log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hInv : Tendsto (fun n : ℕ => (log n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hLog
  have hLim : Tendsto (fun n : ℕ => K / log n) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using hInv.const_mul K
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_ge (Real.exp 1)
  filter_upwards [(Metric.tendsto_nhds.mp hLim) ε hε, eventually_ge_atTop (max N 2)] with n hSmall hn
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (le_max_right N 2).trans hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hN' : (N : ℝ) ≤ n := by exact_mod_cast (le_max_left N 2).trans hn
  have hExp : Real.exp 1 ≤ 2 + (n : ℝ) := by linarith
  have hlog : 0 < log (n : ℝ) := log_pos (by linarith)
  have hs : 0 < Real.sqrt (n : ℝ) := sqrt_pos.2 hn0
  have hd : 0 < log (n : ℝ) ^ (p + 1) := pow_pos hlog _
  have hge : (2 : ℝ) + n ≤ (n : ℝ) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hn2) (show (0 : ℝ) ≤ n + 1 by positivity)]
  have hu := log_le_log (show (0 : ℝ) < 2 + n by positivity) hge
  rw [Real.log_pow, cast_ofNat] at hu
  have hpow := pow_le_pow_left₀ (log_nonneg (show (1 : ℝ) ≤ 2 + n by linarith)) hu p
  rw [mul_pow] at hpow
  let err := (∑' e : ℤ, G ((n : ℤ) - e) * F e) - ∑ e ∈ central η n, G ((n : ℤ) - e) * F e
  have hErr : |err| ≤ C * (log (2 + (n : ℝ))) ^ p / Real.sqrt n :=
    (convolution_exterior_bound G F p n hCg hCf hη hη' (by exact_mod_cast hn0) hExp hG hF).2
  rw [dist_eq, sub_zero] at hSmall ⊢
  change |Real.sqrt n / log (n : ℝ) ^ (p + 1) * err| < ε
  rw [abs_mul, abs_of_pos (div_pos hs hd)]
  calc
    _ ≤ Real.sqrt n / log (n : ℝ) ^ (p + 1) *
        (C * (log (2 + (n : ℝ))) ^ p / Real.sqrt n) :=
      mul_le_mul_of_nonneg_left hErr (div_nonneg hs.le hd.le)
    _ = C * (log (2 + (n : ℝ))) ^ p / log (n : ℝ) ^ (p + 1) := by field_simp
    _ ≤ C * ((2 : ℝ) ^ p * log (n : ℝ) ^ p) / log (n : ℝ) ^ (p + 1) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hC) hd.le
    _ = K / log n := by
      dsimp [K]
      rw [pow_succ]
      field_simp [hlog.ne']
    _ ≤ |K / log n| := le_abs_self _
    _ < ε := hSmall

private theorem even_envelope_of_eventual (H E : ℤ → ℝ) (hH : ∀ e, H (-e) = H e)
    (hE : ∀ e, E (-e) = E e) (hpos : ∀ e, 0 < E e) {K : ℝ} (hK : 0 ≤ K)
    (he : ∀ᶠ n : ℕ in atTop, |H n| ≤ K * E n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ e, |H e| ≤ C * E e := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp he
  let uptake (n : ℕ) := |H n| / E n
  have hU (n : ℕ) : 0 ≤ uptake n := div_nonneg (abs_nonneg _) (hpos n).le
  let C := K + ∑ n ∈ Finset.range N, uptake n
  have hC : 0 ≤ C := add_nonneg hK (Finset.sum_nonneg fun n _ => hU n)
  have ht (n : ℕ) : |H n| ≤ C * E n := by
    by_cases hn : N ≤ n
    · exact (hN n hn).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => hU j)) (hpos n).le)
    · have hs := Finset.single_le_sum (fun j _ => hU j) (Finset.mem_range.mpr (lt_of_not_ge hn))
      exact (div_le_iff₀ (hpos n)).1 (hs.trans (le_add_of_nonneg_left hK))
  refine ⟨C, hC, fun e => ?_⟩
  cases e with
  | ofNat n => exact ht n
  | negSucc n =>
    have hcast : Int.negSucc n = -((n + 1 : ℕ) : ℤ) := by
      simp only [Int.negSucc_eq, Int.natCast_succ]
    rw [hcast, hH, hE]
    exact ht (n + 1)

theorem green_global_envelope (G : ℤ → ℝ) (γ : ℝ) (hEven : ∀ e, G (-e) = G e)
    (hG : Tendsto (fun n : ℕ => Real.sqrt n * G n) atTop (𝓝 γ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ e, |G e| ≤ C * greenEnvelope e := by
  refine even_envelope_of_eventual G greenEnvelope hEven (fun e => by simp [greenEnvelope])
    (fun e => by unfold greenEnvelope; positivity) (K := 2 * (|γ| + 1)) (by positivity) ?_
  have hBound := (Metric.tendsto_nhds.mp hG) 1 (by norm_num)
  filter_upwards [hBound, eventually_ge_atTop (1 : ℕ)] with n hE hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := zero_lt_one.trans_le hn1
  have hs : Real.sqrt (2 + (n : ℝ)) ≤ 2 * Real.sqrt n := by
    have h := sqrt_le_sqrt (show (2 : ℝ) + n ≤ 4 * n by linarith)
    rwa [sqrt_mul (show (0 : ℝ) ≤ 4 by norm_num), show Real.sqrt 4 = 2 by norm_num] at h
  rw [dist_eq] at hE
  have hAbs := abs_add_le (Real.sqrt n * G n - γ) γ
  rw [sub_add_cancel, abs_mul, abs_of_nonneg (sqrt_nonneg _)] at hAbs
  simp only [greenEnvelope, Int.natAbs_natCast, ← div_eq_mul_inv]
  apply (le_div_iff₀ (sqrt_pos.2 (by positivity))).2
  have hp := mul_le_mul_of_nonneg_left hs (abs_nonneg (G n))
  nlinarith only [hp, hAbs, hE]

theorem source_global_envelope (F : ℤ → ℝ) (p : ℕ) (c : ℝ) (hEven : ∀ e, F (-e) = F e)
    (hF : Tendsto (fun n : ℕ => F n / SchroederLogSums.term p n) atTop (𝓝 c)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ e, |F e| ≤ C * sourceEnvelope p e := by
  refine even_envelope_of_eventual F (sourceEnvelope p) hEven (fun e => by simp [sourceEnvelope])
    (fun e => by
      unfold sourceEnvelope
      exact div_pos (pow_pos (log_pos (by linarith [cast_nonneg (α := ℝ) e.natAbs])) _) (by positivity))
    (K := 3 * (|c| + 1)) (by positivity) ?_
  have hBound := (Metric.tendsto_nhds.mp hF) 1 (by norm_num)
  filter_upwards [hBound, eventually_ge_atTop (2 : ℕ)] with n hE hn
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hl : 0 < log (n : ℝ) := log_pos (by linarith)
  have ht : 0 < SchroederLogSums.term p n := div_pos (pow_pos hl _) hn0
  rw [dist_eq] at hE
  have hAbs := abs_add_le (F n / SchroederLogSums.term p n - c) c
  rw [sub_add_cancel, abs_div, abs_of_pos ht] at hAbs
  have hh : |F n| ≤ (|c| + 1) * SchroederLogSums.term p n := by
    apply (div_le_iff₀ ht).1
    linarith
  have hlog := pow_le_pow_left₀ hl.le (log_le_log hn0 (by linarith : (n : ℝ) ≤ 2 + n)) p
  have hterm : SchroederLogSums.term p n ≤ 3 * sourceEnvelope p n := by
    simp only [SchroederLogSums.term, sourceEnvelope, Int.natAbs_natCast]
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ hn0 (by positivity)).2
    have hthree : (2 : ℝ) + n ≤ 3 * n := by linarith
    nlinarith only [mul_le_mul_of_nonneg_right hlog (show 0 ≤ (2 : ℝ) + n by positivity),
      mul_le_mul_of_nonneg_left hthree (pow_nonneg
        (log_nonneg (by linarith : (1 : ℝ) ≤ 2 + n)) p)]
  exact hh.trans ((mul_le_mul_of_nonneg_left hterm (by positivity)).trans_eq (by ring))

theorem greenEnvelope_translate (x y e : ℤ) :
    greenEnvelope (x - e) ≤ Real.sqrt (1 + ((y - x).natAbs : ℝ)) * greenEnvelope (y - e) := by
  have hz : y - e = (y - x) + (x - e) := by ring
  have hsum : ((y - e).natAbs : ℝ) ≤ (y - x).natAbs + (x - e).natAbs := by
    rw [hz]
    exact_mod_cast (Int.natAbs_add_le (y - x) (x - e))
  have hp : (2 : ℝ) + ((y - e).natAbs : ℝ) ≤
      (1 + ((y - x).natAbs : ℝ)) * (2 + ((x - e).natAbs : ℝ)) := by
    nlinarith [mul_nonneg (cast_nonneg (α := ℝ) (y - x).natAbs)
      (cast_nonneg (α := ℝ) (x - e).natAbs)]
  have hh := sqrt_le_sqrt hp
  rw [sqrt_mul (by positivity : (0 : ℝ) ≤ 1 + ((y - x).natAbs : ℝ))] at hh
  unfold greenEnvelope
  rw [← one_div, ← div_eq_mul_inv]
  exact (div_le_div_iff₀ (sqrt_pos.2 (by positivity)) (sqrt_pos.2 (by positivity))).2
    (by simpa only [one_mul] using hh)

theorem summable_critical_convolution (G F : ℤ → ℝ) (p : ℕ) (γ c : ℝ)
    (hGEven : ∀ e, G (-e) = G e) (hFEven : ∀ e, F (-e) = F e)
    (hG : Tendsto (fun n : ℕ => Real.sqrt n * G n) atTop (𝓝 γ))
    (hF : Tendsto (fun n : ℕ => F n / SchroederLogSums.term p n) atTop (𝓝 c)) (x : ℤ) :
    Summable (fun e : ℤ => G (x - e) * F e) := by
  obtain ⟨Cg, hCg, hGen⟩ := green_global_envelope G γ hGEven hG
  obtain ⟨Cf, hCf, hFen⟩ := source_global_envelope F p c hFEven hF
  obtain ⟨m, hm⟩ := exists_nat_ge (Real.exp 1)
  let n := m + 1
  have hn : 0 < n := Nat.succ_pos m
  have hhexp : Real.exp 1 ≤ 2 + (n : ℝ) := by
    have hmn : (m : ℝ) ≤ n := by exact_mod_cast (Nat.le_succ m)
    linarith
  have hS := (convolution_exterior_bound greenEnvelope (sourceEnvelope p) p n
    (Cg := 1) (Cf := 1) (η := 1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hn hhexp (fun e => by simp [abs_of_nonneg (greenEnvelope_nonneg e)])
    (fun e => by simp [abs_of_nonneg (sourceEnvelope_nonneg p e)])).1
  let K := Cg * Cf * Real.sqrt (1 + (((n : ℤ) - x).natAbs : ℝ))
  have hDom (e : ℤ) : |G (x - e) * F e| ≤
      K * |greenEnvelope ((n : ℤ) - e) * sourceEnvelope p e| := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg (greenEnvelope_nonneg _) (sourceEnvelope_nonneg p _))]
    calc
      _ ≤ (Cg * greenEnvelope (x - e)) * (Cf * sourceEnvelope p e) :=
        mul_le_mul (hGen _) (hFen _) (abs_nonneg _) (mul_nonneg hCg (greenEnvelope_nonneg _))
      _ ≤ (Cg * (Real.sqrt (1 + (((n : ℤ) - x).natAbs : ℝ)) * greenEnvelope ((n : ℤ) - e))) *
          (Cf * sourceEnvelope p e) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (greenEnvelope_translate x n e) hCg)
          (mul_nonneg hCf (sourceEnvelope_nonneg p e))
      _ = _ := by dsimp [K]; ring
  have hAbs := (hS.mul_left K).of_nonneg_of_le (fun e => abs_nonneg (G (x - e) * F e)) hDom
  have hNorm : Summable (fun e : ℤ => ‖G (x - e) * F e‖) :=
    by simpa only [norm_eq_abs] using hAbs
  exact hNorm.of_norm

theorem normalized_critical_convolution (G F : ℤ → ℝ) (p : ℕ) (γ c : ℝ)
    (hGEven : ∀ e, G (-e) = G e) (hFEven : ∀ e, F (-e) = F e) (hFNonneg : ∀ e, 0 ≤ F e)
    (hG : Tendsto (fun n : ℕ => Real.sqrt n * G n) atTop (𝓝 γ))
    (hF : Tendsto (fun n : ℕ => F n / SchroederLogSums.term p n) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => Real.sqrt n / (log n) ^ (p + 1) *
      ∑' e : ℤ, G ((n : ℤ) - e) * F e) atTop (𝓝 (2 * γ * c / (p + 1 : ℝ))) := by
  obtain ⟨Cg, hCg, hGen⟩ := green_global_envelope G γ hGEven hG
  obtain ⟨Cf, hCf, hFen⟩ := source_global_envelope F p c hFEven hF
  have h := normalized_convolution_of_localization G F p γ (2 * c / (p + 1 : ℝ)) hG hFNonneg
    (fun η hη _ => central_mass_limit F p c η hη hFEven hF)
    (fun _ hη hη' => exterior_negligible G F p hCg hCf hη hη' hGen hFen)
  rwa [show γ * (2 * c / (p + 1 : ℝ)) = 2 * γ * c / (p + 1 : ℝ) by ring] at h

end SchroederConvolution

end
end Item38_SchroederCriticalConvolution

section Item38_SchroederAtoms

open Set MeasureTheory
open scoped Interval

noncomputable section

namespace SchroederAtoms

def radius : ℝ := 3 - 2 * Real.sqrt 2

def criticalMass : ℝ := 1 - Real.sqrt 2 / 2

def discriminant (z : ℂ) : ℂ := 1 - 6 * z + z ^ 2

def sideSeries (z : ℂ) : ℂ := (1 + z - discriminant z ^ (1 / 2 : ℂ)) / 4

private theorem sqrt_two_sq : (Real.sqrt 2) ^ 2 = 2 := sq_sqrt (by norm_num)

private theorem sqrt_two_bounds : 7 / 5 < Real.sqrt 2 ∧ Real.sqrt 2 < 10 / 7 := by
  have h := sqrt_two_sq
  have h₀ := sqrt_nonneg 2
  constructor
  · by_contra! hb
    nlinarith
  · by_contra! hb
    nlinarith

private theorem radius_bounds : 1 / 7 < radius ∧ radius < 1 / 5 := by
  obtain ⟨hl, hu⟩ := sqrt_two_bounds
  unfold radius
  constructor <;> linarith

private theorem critical_bounds : 1 / 4 < criticalMass ∧ criticalMass < 1 / 3 := by
  obtain ⟨hl, hu⟩ := sqrt_two_bounds
  unfold criticalMass
  constructor <;> linarith

private theorem critical_linear : 4 * criticalMass = 1 + radius := by
  unfold criticalMass radius
  ring

private theorem critical_quadratic : radius = 2 * criticalMass ^ 2 := by
  unfold criticalMass radius
  nlinarith [sqrt_two_sq]

private theorem sideSeries_zero : sideSeries 0 = 0 := by
  simp [sideSeries, discriminant]

private theorem sideSeries_equation (z : ℂ) :
    z * (1 - sideSeries z) = sideSeries z * (1 - 2 * sideSeries z) := by
  have hs : (discriminant z ^ (1 / 2 : ℂ)) ^ (2 : ℕ) = discriminant z := by
    rw [← Complex.cpow_nat_mul]
    norm_num
  unfold sideSeries discriminant
  unfold discriminant at hs
  linear_combination hs / 8

private theorem critical_factor (r : ℝ) :
    radius * (1 - r) - r * (1 - 2 * r) = 2 * (criticalMass - r) ^ 2 := by
  have hl := critical_linear
  have hq := critical_quadratic
  linear_combination hl * r + hq

private theorem critical_factor_complex (q z : ℂ)
    (h : z * (1 - q) = q * (1 - 2 * q)) :
    ((radius : ℂ) - z) * (1 - q) = 2 * ((criticalMass : ℂ) - q) ^ 2 := by
  have hl : 4 * (criticalMass : ℂ) = 1 + (radius : ℂ) := mod_cast critical_linear
  have hq : (radius : ℂ) = 2 * (criticalMass : ℂ) ^ 2 := mod_cast critical_quadratic
  linear_combination -h + q * hl + hq

private theorem norm_sub_mul_sq (a b : ℝ) (q : ℂ) :
    ‖(a : ℂ) - (b : ℂ) * q‖ ^ 2 =
      (a - b * ‖q‖) ^ 2 + 2 * a * b * (‖q‖ - q.re) := by
  rw [sq_norm, normSq_apply]
  simp only [sub_re, Complex.ofReal_re, mul_re, Complex.ofReal_im, zero_mul,
    sub_zero, sub_im, mul_im, add_zero]
  have h : ‖q‖ ^ 2 = q.re * q.re + q.im * q.im := by
    rw [sq_norm, normSq_apply]
  linear_combination -b ^ 2 * h

private theorem norm_relation (q z : ℂ) (r : ℝ) (hr : r = ‖q‖)
    (h : z * (1 - q) = q * (1 - 2 * q)) :
    ‖z‖ ^ 2 * ((1 - r) ^ 2 + 2 * (r - q.re)) =
      r ^ 2 * ((1 - 2 * r) ^ 2 + 4 * (r - q.re)) := by
  have hn := congrArg (fun x : ℂ => ‖x‖ ^ 2) h
  simp only [norm_mul, mul_pow] at hn
  have h₁ := norm_sub_mul_sq 1 1 q
  have h₂ := norm_sub_mul_sq 1 2 q
  norm_num at h₁ h₂
  rw [h₁, h₂] at hn
  rw [hr]
  exact hn

private theorem radius_le_of_critical_norm (q z : ℂ) (hr : ‖q‖ = criticalMass)
    (h : z * (1 - q) = q * (1 - 2 * q)) : radius ≤ ‖z‖ := by
  obtain ⟨hs₀, hs₁⟩ := critical_bounds
  obtain ⟨hR₀, hR₁⟩ := radius_bounds
  have d₀ : 0 ≤ criticalMass - q.re := sub_nonneg.mpr (hr ▸ re_le_norm q)
  have hn := norm_relation q z criticalMass hr.symm h
  have hfac := critical_factor criticalMass
  have hgap : 0 ≤ 4 * criticalMass ^ 2 - 2 * radius ^ 2 := by
    have hR : 0 ≤ radius := by linarith
    have hR₂ := (sq_le_sq₀ hR (show (0 : ℝ) ≤ 1 / 5 by norm_num)).mpr hR₁.le
    have hs₂ := (sq_le_sq₀ (show (0 : ℝ) ≤ 1 / 4 by norm_num) (by linarith)).mpr hs₀.le
    linarith
  have hp : radius * (1 - criticalMass) = criticalMass * (1 - 2 * criticalMass) := by
    nlinarith [hfac]
  have hps := congrArg (fun x : ℝ => x ^ 2) hp
  have hm : 0 < (1 - criticalMass) ^ 2 + 2 * (criticalMass - q.re) := by
    have hpos : 0 < 1 - criticalMass := by linarith
    positivity
  apply (sq_le_sq₀ (by linarith) (norm_nonneg _)).mp
  apply (le_of_mul_le_mul_right · hm)
  calc
    radius ^ 2 * ((1 - criticalMass) ^ 2 + 2 * (criticalMass - q.re)) ≤
        criticalMass ^ 2 * ((1 - 2 * criticalMass) ^ 2 + 4 * (criticalMass - q.re)) := by
      nlinarith [hps, mul_nonneg hgap d₀]
    _ = ‖z‖ ^ 2 * ((1 - criticalMass) ^ 2 + 2 * (criticalMass - q.re)) := hn.symm

private theorem discriminant_re_nonneg {z : ℂ} (hz : ‖z‖ ≤ radius) :
    0 ≤ (discriminant z).re := by
  have hR : radius ≤ 1 / 5 := radius_bounds.2.le
  have hr₀ := norm_nonneg z
  have hz₀ := re_le_norm z
  have hzn : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [sq_norm, normSq_apply]
    ring
  have hp : 1 - 6 * radius + radius ^ 2 = 0 := by
    unfold radius
    nlinarith [sqrt_two_sq]
  have him : z.im ^ 2 ≤ (‖z‖ - z.re) * (‖z‖ + z.re) := by
    nlinarith
  have hre : -‖z‖ ≤ z.re := (abs_le.mp (abs_re_le_norm z)).1
  unfold discriminant
  simp only [add_re, sub_re, one_re, pow_two, mul_re,
    Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
  nlinarith [mul_nonneg (sub_nonneg.mpr hz₀) (show 0 ≤ 6 - 2 * (‖z‖ + z.re) by linarith),
    mul_nonneg (sub_nonneg.mpr hz) (show 0 ≤ 6 - radius - ‖z‖ by linarith)]

private theorem sideSeries_continuousOn :
    ContinuousOn sideSeries {z : ℂ | ‖z‖ ≤ radius} := by
  intro z hz
  have hpoly : Continuous discriminant := by unfold discriminant; fun_prop
  have hsqrt := Complex.continuousAt_cpow_const_of_re_pos
    (Or.inl (discriminant_re_nonneg hz))
    (show 0 < ((1 / 2 : ℂ)).re by norm_num [Complex.div_re])
  unfold sideSeries
  exact (((continuousAt_const.add continuousAt_id).sub
    (hsqrt.comp hpoly.continuousAt)).div_const _).continuousWithinAt

theorem sideSeries_norm_le {z : ℂ} (hz : ‖z‖ ≤ radius) :
    ‖sideSeries z‖ ≤ criticalMass := by
  by_contra! h
  let f : ℝ → ℝ := fun t => ‖sideSeries ((t : ℂ) * z)‖
  have hrad {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ‖(t : ℂ) * z‖ ≤ radius := by
    rw [norm_mul, norm_real, norm_eq_abs, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hz
  have hc : ContinuousOn f (Icc 0 1) := by
    have hc₀ : Continuous (fun t : ℝ => (t : ℂ) * z) := by fun_prop
    exact (sideSeries_continuousOn.comp hc₀.continuousOn (fun _ ht => hrad ht)).norm
  have h₀ : f 0 = 0 := by simp [f, sideSeries_zero]
  have h₁ : f 1 = ‖sideSeries z‖ := by simp [f]
  obtain ⟨t, ht, htf⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 1 by norm_num) hc
    (show criticalMass ∈ Icc (f 0) (f 1) by rw [h₀, h₁]; exact ⟨by linarith [critical_bounds.1], h.le⟩)
  have ht₁ : t < 1 := lt_of_le_of_ne ht.2 (fun e => by rw [e, h₁] at htf; linarith)
  have hq := radius_le_of_critical_norm _ _ htf (sideSeries_equation _)
  rw [norm_mul, norm_real, norm_eq_abs, abs_of_nonneg ht.1] at hq
  have hRp : 0 < radius := by linarith [radius_bounds.1]
  have hlt : t * ‖z‖ < radius := calc
    t * ‖z‖ ≤ t * radius := mul_le_mul_of_nonneg_left hz ht.1
    _ < radius := mul_lt_of_lt_one_left hRp ht₁
  exact hlt.not_ge hq

theorem sideSeries_boundary_loss {z : ℂ} (hz : ‖z‖ = radius) :
    ‖(radius : ℂ) - z‖ ≤ 160 * (criticalMass - ‖sideSeries z‖) ^ 2 := by
  let q := sideSeries z
  let r := ‖q‖
  have hr₀ : 0 ≤ r := norm_nonneg _
  have hr₁ : r ≤ criticalMass := sideSeries_norm_le hz.le
  have hd : 0 ≤ r - q.re := sub_nonneg.mpr (re_le_norm _)
  obtain ⟨hs₀, hs₁⟩ := critical_bounds
  obtain ⟨hR₀, hR₁⟩ := radius_bounds
  have hsn : 0 ≤ criticalMass := by linarith
  have hRn : 0 ≤ radius := by linarith
  change ‖(radius : ℂ) - z‖ ≤ 160 * (criticalMass - r) ^ 2
  by_cases hr : r ≤ 1 / 5
  · have hgap : 1 / 20 ≤ criticalMass - r := by linarith
    have hnorm := norm_sub_le (radius : ℂ) z
    rw [hz, norm_real, norm_eq_abs, abs_of_nonneg hRn] at hnorm
    have hsq := (sq_le_sq₀ (show (0 : ℝ) ≤ 1 / 20 by norm_num) (by linarith)).mpr hgap
    nlinarith
  have hr' : 1 / 5 < r := lt_of_not_ge hr
  have hn := norm_relation q z r rfl (sideSeries_equation z)
  rw [hz] at hn
  have hbalance : (4 * r ^ 2 - 2 * radius ^ 2) * (r - q.re) =
      (2 * (criticalMass - r) ^ 2) * (radius * (1 - r) + r * (1 - 2 * r)) := by
    rw [← critical_factor r]
    linear_combination -hn
  have hf₀ : 2 / 25 ≤ 4 * r ^ 2 - 2 * radius ^ 2 := by
    have hr₂ := (sq_le_sq₀ (show (0 : ℝ) ≤ 1 / 5 by norm_num) hr₀).mpr hr'.le
    have hR₂ := (sq_le_sq₀ hRn (show (0 : ℝ) ≤ 1 / 5 by norm_num)).mpr hR₁.le
    linarith
  have hf₁ : radius * (1 - r) + r * (1 - 2 * r) ≤ 1 := by
    nlinarith [mul_nonneg hRn hr₀, sq_nonneg r]
  have hd' : r - q.re ≤ 25 * (criticalMass - r) ^ 2 := by
    have h₁ := mul_le_mul_of_nonneg_right hf₀ hd
    have h₂ := mul_le_mul_of_nonneg_left hf₁ (by positivity : 0 ≤ 2 * (criticalMass - r) ^ 2)
    rw [← hbalance] at h₂
    linarith
  have hsq : ‖(criticalMass : ℂ) - q‖ ^ 2 ≤ 18 * (criticalMass - r) ^ 2 := by
    have h₁ := mul_le_mul_of_nonneg_left hd' (by positivity : 0 ≤ 2 * criticalMass)
    have h₂ := mul_le_mul_of_nonneg_right (show 50 * criticalMass ≤ 17 by linarith)
      (sq_nonneg (criticalMass - r))
    have he := norm_sub_mul_sq criticalMass 1 q
    norm_num at he
    change ‖(criticalMass : ℂ) - q‖ ^ 2 = (criticalMass - r) ^ 2 +
        2 * criticalMass * (r - q.re) at he
    nlinarith only [he, h₁, h₂]
  have hprod := congrArg (fun x : ℂ => ‖x‖)
    (critical_factor_complex q z (sideSeries_equation z))
  have hprod' : ‖(radius : ℂ) - z‖ * ‖1 - q‖ = 2 * ‖(criticalMass : ℂ) - q‖ ^ 2 := by
    simpa only [norm_mul, norm_pow, Complex.norm_ofNat] using hprod
  have hlo : (2 : ℝ) / 3 ≤ ‖1 - q‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) q
    rw [norm_one] at htri
    change 1 - r ≤ ‖1 - q‖ at htri
    linarith
  have hleft := mul_le_mul_of_nonneg_left hlo (norm_nonneg ((radius : ℂ) - z))
  rw [hprod'] at hleft
  nlinarith [sq_nonneg (criticalMass - r)]

def characteristic (t : ℝ) : ℂ :=
  sideSeries ((radius : ℂ) * exp (Complex.I * t)) / (criticalMass : ℂ)

private theorem norm_radius_exp (t : ℝ) :
    ‖(radius : ℂ) * exp (Complex.I * t)‖ = radius := by
  rw [norm_mul, norm_exp_I_mul_ofReal, mul_one, norm_real, norm_eq_abs,
    abs_of_nonneg (by linarith [radius_bounds.1])]

private theorem chord_lower {t : ℝ} (ht : |t| ≤ Real.pi) :
    |t| / 14 ≤ ‖(radius : ℂ) - (radius : ℂ) * exp (Complex.I * t)‖ := by
  have hR : 0 ≤ radius := by linarith [radius_bounds.1]
  have he : (radius : ℂ) - (radius : ℂ) * exp (Complex.I * t) =
      (radius : ℂ) * -(exp (Complex.I * t) - 1) := by ring
  rw [he, norm_mul, norm_neg, Complex.norm_exp_I_mul_ofReal_sub_one, norm_real,
    norm_eq_abs, abs_of_nonneg hR, norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hJordan := Real.mul_abs_le_abs_sin (x := t / 2) (by
    rwa [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), div_le_div_iff_of_pos_right (by norm_num)])
  rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hJordan
  have hpi : 0 < Real.pi := pi_pos
  have hJordan' : |t| ≤ Real.pi * |Real.sin (t / 2)| := by
    field_simp at hJordan
    exact hJordan
  have h₁ := mul_le_mul_of_nonneg_right Real.pi_lt_four.le (abs_nonneg (Real.sin (t / 2)))
  have h₂ := mul_le_mul_of_nonneg_right radius_bounds.1.le (abs_nonneg (Real.sin (t / 2)))
  linarith

theorem characteristic_norm_le {t : ℝ} (ht : |t| ≤ Real.pi) :
    ‖characteristic t‖ ≤ 1 - Real.sqrt |t| / 64 := by
  let z := (radius : ℂ) * exp (Complex.I * t)
  let gap := criticalMass - ‖sideSeries z‖
  have hsz : 0 < criticalMass := by linarith [critical_bounds.1]
  have hg₀ : 0 ≤ gap := sub_nonneg.mpr (sideSeries_norm_le (norm_radius_exp t).le)
  have hnorm := sideSeries_boundary_loss (norm_radius_exp t)
  have hchord := chord_lower ht
  have hsq : (Real.sqrt |t| / 64) ^ 2 ≤ gap ^ 2 := by
    have ht₀ := sq_sqrt (abs_nonneg t)
    change ‖(radius : ℂ) - z‖ ≤ 160 * gap ^ 2 at hnorm
    nlinarith [sq_nonneg gap]
  have hgap := (sq_le_sq₀ (by positivity) hg₀).mp hsq
  have hscale := mul_le_mul_of_nonneg_right critical_bounds.2.le
    (by positivity : 0 ≤ Real.sqrt |t| / 64)
  unfold characteristic
  rw [norm_div, norm_real, norm_eq_abs, abs_of_pos hsz]
  change ‖sideSeries z‖ / criticalMass ≤ 1 - Real.sqrt |t| / 64
  apply (div_le_iff₀ hsz).mpr
  change ‖sideSeries z‖ ≤ (1 - Real.sqrt |t| / 64) * criticalMass
  dsimp [gap] at hgap
  nlinarith [sqrt_nonneg |t|]

theorem continuous_characteristic : Continuous characteristic := by
  have hc : Continuous (fun t : ℝ => (radius : ℂ) * exp (Complex.I * t)) := by
    fun_prop
  exact continuousOn_univ.mp
    ((sideSeries_continuousOn.comp hc.continuousOn (fun t _ => (norm_radius_exp t).le)).div_const _)

private theorem integral_exp_sqrt_le {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    (∫ t in 0..b, Real.exp (-a * Real.sqrt t)) ≤ 2 / a ^ 2 := by
  let F := fun t : ℝ => -2 / a ^ 2 * (1 + a * Real.sqrt t) * Real.exp (-a * Real.sqrt t)
  have hF : Continuous F := by dsimp [F]; fun_prop
  have hE : Continuous (fun t : ℝ => Real.exp (-a * Real.sqrt t)) := by fun_prop
  have hderiv (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) b) :
      HasDerivAt F (Real.exp (-a * Real.sqrt t)) t := by
    have hd := Real.hasDerivAt_sqrt ht.1.ne'
    have h₁ := ((hd.const_mul a).const_add 1).const_mul (-2 / a ^ 2)
    have h₂ := (hd.const_mul (-a)).exp
    refine (h₁.mul h₂).congr_deriv ?_
    have hs : Real.sqrt t ≠ 0 := (sqrt_pos.2 ht.1).ne'
    field_simp [ha.ne', hs]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb hF.continuousOn hderiv
    (hE.intervalIntegrable _ _)]
  have hFb : F b ≤ 0 := by
    dsimp [F]
    have h₁ : -2 / a ^ 2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg a)
    have h₂ : 0 ≤ 1 + a * Real.sqrt b := by positivity
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h₁ h₂) (exp_pos _).le
  have hF₀ : F 0 = -2 / a ^ 2 := by simp [F]
  simpa only [hF₀, neg_div, sub_neg_eq_add, zero_add] using add_le_add_left hFb (2 / a ^ 2)

private theorem integral_exp_sqrt_abs_le {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    (∫ t in -b..b, Real.exp (-a * Real.sqrt |t|)) ≤ 4 / a ^ 2 := by
  let G := fun t : ℝ => Real.exp (-a * Real.sqrt |t|)
  have hG : Continuous G := by dsimp [G]; fun_prop
  have hright : (∫ t in 0..b, G t) = ∫ t in 0..b, Real.exp (-a * Real.sqrt t) := by
    apply intervalIntegral.integral_congr_Ioo_of_le hb
    intro t ht
    simp [G, abs_of_nonneg ht.1.le]
  have hleft : (∫ t in -b..0, G t) = ∫ t in 0..b, G t := by
    simpa [G] using (intervalIntegral.integral_comp_neg (f := G) (a := 0) (b := b)).symm
  change (∫ t in -b..b, G t) ≤ 4 / a ^ 2
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hG.intervalIntegrable (-b) 0) (hG.intervalIntegrable 0 b), hleft, hright]
  have hi := integral_exp_sqrt_le ha hb
  exact (add_le_add hi hi).trans_eq (by ring)

private theorem fourier_pow_norm_le (K : ℝ) (φ : ℝ → ℂ)
    (hφ : ∀ t : ℝ, |t| ≤ Real.pi → ‖φ t‖ ≤ 1 - Real.sqrt |t| / K)
    (H : ℕ) {t : ℝ} (ht : |t| ≤ Real.pi) :
    ‖φ t ^ H‖ ≤ Real.exp (-(H : ℝ) / K * Real.sqrt |t|) := by
  have hexp := Real.add_one_le_exp (-(Real.sqrt |t| / K))
  have hb : ‖φ t‖ ≤ Real.exp (-(Real.sqrt |t| / K)) := by
    linarith [hφ t ht]
  calc
    ‖φ t ^ H‖ = ‖φ t‖ ^ H := norm_pow _ _
    _ ≤ Real.exp (-(Real.sqrt |t| / K)) ^ H := pow_le_pow_left₀ (norm_nonneg _) hb _
    _ = Real.exp (-(H : ℝ) / K * Real.sqrt |t|) := by rw [← Real.exp_nat_mul]; congr 1; ring

def fourierCoeff (φ : ℝ → ℂ) (k : ℤ) : ℂ :=
  (∫ t in -Real.pi..Real.pi, φ t * exp (Complex.I * (-(k : ℂ) * t))) /
    (2 * (Real.pi : ℂ))

theorem fourierCoeff_norm_le (K : ℝ) (hK : 0 < K) (φ : ℝ → ℂ) (hcont : Continuous φ)
    (hφ : ∀ t : ℝ, |t| ≤ Real.pi → ‖φ t‖ ≤ 1 - Real.sqrt |t| / K)
    (H : ℕ) (hH : 0 < H) (k : ℤ) :
    ‖fourierCoeff (fun t => φ t ^ H) k‖ ≤ (4*K^2) / (H : ℝ)^2 := by
  let f := fun t : ℝ => φ t ^ H * exp (Complex.I * (-(k : ℂ) * t))
  let g := fun t : ℝ => Real.exp (-(H : ℝ) / K * Real.sqrt |t|)
  have hf : Continuous f := by
    dsimp [f]
    exact (hcont.pow _).mul (by fun_prop)
  have hg : Continuous g := by dsimp [g]; fun_prop
  have ha : -Real.pi ≤ Real.pi := by linarith [pi_pos]
  have hnorm : ‖∫ t in -Real.pi..Real.pi, f t‖ ≤ ∫ t in -Real.pi..Real.pi, g t := by
    refine (intervalIntegral.norm_integral_le_integral_norm ha).trans
      (intervalIntegral.integral_mono_on ha (hf.norm.intervalIntegrable _ _)
        (hg.intervalIntegrable _ _) fun t ht => ?_)
    have he : Complex.I * (-(k : ℂ) * (t : ℂ)) = Complex.I * ((-(k : ℝ) * t : ℝ) : ℂ) := by
      push_cast
      ring
    dsimp [f, g]
    rw [norm_mul, he, norm_exp_I_mul_ofReal, mul_one]
    exact fourier_pow_norm_le K φ hφ H (abs_le.mpr ht)
  have hb : (∫ t in -Real.pi..Real.pi, g t) ≤ (4*K^2) / (H : ℝ) ^ 2 := by
    have hh : 0 < (H : ℝ) / K := by positivity
    have hG := integral_exp_sqrt_abs_le hh pi_pos.le
    have he : (4 : ℝ) / ((H : ℝ) / K) ^ 2 = (4*K^2) / (H : ℝ) ^ 2 := by
      have hn : (H : ℝ) ≠ 0 := by positivity
      field_simp
    simpa only [g, he, neg_div] using hG
  have hpi : 1 ≤ ‖2 * (Real.pi : ℂ)‖ := by
    rw [norm_mul, Complex.norm_ofNat, norm_real, norm_eq_abs, abs_of_pos pi_pos]
    linarith [Real.pi_gt_three]
  have hnorm₀ := norm_nonneg (∫ t in -Real.pi..Real.pi, f t)
  unfold fourierCoeff
  rw [norm_div]
  exact (div_le_self hnorm₀ hpi).trans (hnorm.trans hb)

def atom (H : ℕ) (k : ℤ) : ℂ := fourierCoeff (fun t => characteristic t ^ H) k

def mode (k : ℤ) (t : ℝ) : ℂ := exp (Complex.I * ((k : ℂ) * t))

theorem norm_mode (k : ℤ) (t : ℝ) : ‖mode k t‖ = 1 := by
  unfold mode
  simpa only [Complex.ofReal_mul, Complex.ofReal_intCast] using
    norm_exp_I_mul_ofReal ((k : ℝ) * t)

private theorem integral_mode (k : ℤ) :
    (∫ t in -Real.pi..Real.pi, mode k t) = if k = 0 then 2 * (Real.pi : ℂ) else 0 := by
  split_ifs with hk
  · subst k
    simp [mode, two_mul]
  unfold mode
  simp_rw [← mul_assoc]
  rw [integral_exp_mul_complex (mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hk))]
  have hn (x : ℝ) : Complex.I * (k : ℂ) * (x : ℂ) = (((k : ℝ) * x : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hn, hn, Complex.exp_mul_I, Complex.exp_mul_I]
  simp [Complex.sin_int_mul_pi]

theorem fourierCoeff_eq_of_hasSum (φ : ℝ → ℂ) (k : ℤ) (p : ℤ → ℂ)
    (hp : Summable (fun j => ‖p j‖))
    (hchar : ∀ t : ℝ, HasSum (fun j => p j * mode j t) (φ t)) :
    fourierCoeff φ k = p k := by
  let μ : Measure ℝ := volume.restrict (Ioc (-Real.pi) Real.pi)
  let F := fun (j : ℤ) (t : ℝ) => p j * mode (j - k) t
  have hle : -Real.pi ≤ Real.pi := by linarith [pi_pos]
  have hF (j : ℤ) : Continuous (F j) := by dsimp [F, mode]; fun_prop
  have hwrap (t : ℝ) :
      (∑' j, F j t) = φ t * mode (-k) t := by
    have hterm (j : ℤ) : p j * mode j t * mode (-k) t = F j t := by
      dsimp [F, mode]
      rw [mul_assoc, ← exp_add]
      congr 2
      push_cast
      ring
    simpa only [hterm] using ((hchar t).mul_right (mode (-k) t)).tsum_eq
  have hsum : Summable (fun j : ℤ => ∫ t, ‖F j t‖ ∂μ) := by
    simp_rw [F, norm_mul, norm_mode, mul_one, integral_const, smul_eq_mul]
    exact hp.mul_left _
  have hFi (j : ℤ) : Integrable (F j) μ := by
    exact (hF j).intervalIntegrable (-Real.pi) Real.pi |>.1
  have hi := integral_tsum_of_summable_integral_norm hFi hsum
  simp_rw [hwrap] at hi
  have hj (j : ℤ) : (∫ t, F j t ∂μ) = if j = k then p k * (2 * (Real.pi : ℂ)) else 0 := by
    change (∫ t in Ioc (-Real.pi) Real.pi, F j t) = _
    rw [← intervalIntegral.integral_of_le hle]
    dsimp [F]
    rw [intervalIntegral.integral_const_mul, integral_mode]
    by_cases h : j = k
    · subst j
      simp
    · simp [h, sub_ne_zero.mpr h]
  simp_rw [hj] at hi
  classical
  rw [tsum_eq_single k (fun j hj => if_neg hj), if_pos rfl] at hi
  change p k * (2 * (Real.pi : ℂ)) =
    ∫ t in Ioc (-Real.pi) Real.pi, φ t * mode (-k) t at hi
  rw [← intervalIntegral.integral_of_le hle] at hi
  unfold fourierCoeff
  have he (t : ℝ) : exp (Complex.I * (-(k : ℂ) * t)) = mode (-k) t := by
    simp [mode]
  simp_rw [he]
  rw [← hi, mul_div_cancel_right₀]
  exact mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr pi_pos.ne')

end SchroederAtoms

end
end Item38_SchroederAtoms

section Item38_SchroederCriticalMass

noncomputable section
namespace SeparableSize
open Finset

def radius : ℝ := 3-2*Real.sqrt 2

def atom : ℕ → ℝ
  | 0 => 0
  | n+1 => (catalan n : ℝ) / (2 * 4^n)

private def central (n : ℕ) : ℝ := (n.centralBinom : ℝ) / 4^n

private theorem central_step (n : ℕ) :
    2 * (n+1:ℝ) * central (n+1) = (2*n+1:ℝ) * central n := by
  have h : (n+1:ℝ) * ((n+1).centralBinom : ℝ) =
      2 * (2*n+1:ℝ) * (n.centralBinom : ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  simp only [central, pow_succ]
  have he : (4:ℝ)^n ≠ 0 := by positivity
  field_simp
  linear_combination 2 * h

private theorem central_sq_bounds (n : ℕ) :
    1 ≤ (4*n+1:ℝ) * (central n)^2 ∧ (n+1:ℝ) * (central n)^2 ≤ 1 := by
  induction n with
  | zero => norm_num [central, Nat.centralBinom]
  | succ n ih =>
    have hs := congrArg (fun x : ℝ => x^2) (central_step n)
    change (2 * (n+1:ℝ) * central (n+1))^2 =
      ((2*n+1:ℝ) * central n)^2 at hs
    have hn : (0:ℝ) ≤ n := cast_nonneg n
    have hpos : 0 < (2*(n+1:ℝ))^2 := by positivity
    push_cast
    constructor
    · apply le_of_mul_le_mul_left (a := (2*(n+1:ℝ))^2) _ hpos
      calc
        _ ≤ (2*(n+1:ℝ))^2 * ((4*n+1:ℝ) * (central n)^2) :=
          mul_le_mul_of_nonneg_left ih.1 hpos.le
        _ ≤ (4*((n:ℝ)+1)+1) * ((2*n+1:ℝ) * central n)^2 := by nlinarith [sq_nonneg (central n)]
        _ = _ := by rw [← hs]; ring
    · apply le_of_mul_le_mul_left (a := (2*(n+1:ℝ))^2) _ hpos
      calc
        _ = ((n:ℝ)+2) * ((2*n+1:ℝ) * central n)^2 := by rw [← hs]; ring
        _ ≤ (2*(n+1:ℝ))^2 * ((n+1:ℝ)*(central n)^2) := by
          nlinarith [mul_nonneg hn (sq_nonneg (central n)),sq_nonneg (central n)]
        _ ≤ _ := mul_le_mul_of_nonneg_left ih.2 hpos.le

private theorem atom_succ (n : ℕ) : atom (n+1) = central n / (2*(n+1:ℝ)) := by
  have h : (n+1:ℝ) * (catalan n:ℝ) = n.centralBinom := by
    exact_mod_cast succ_mul_catalan_eq_centralBinom n
  simp only [atom, central]
  field_simp
  linear_combination h

theorem atom_nonneg (n : ℕ) : 0 ≤ atom n := by
  cases n with
  | zero => exact le_rfl
  | succ n => dsimp [atom]; positivity

theorem atom_size_bounds {n : ℕ} (hn : 0 < n) :
    1/4 ≤ (n:ℝ)*Real.sqrt n*atom n ∧ (n:ℝ)*Real.sqrt n*atom n ≤ 1/2 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have h := central_sq_bounds n
  have hroot := sq_sqrt (show (0:ℝ) ≤ (n+1:ℝ) by positivity)
  have hnon : 0 ≤ Real.sqrt (n+1:ℝ)*central n := by unfold central; positivity
  have hs : (Real.sqrt (n+1:ℝ)*central n)^2 = (n+1:ℝ)*(central n)^2 := by rw [mul_pow,hroot]
  rw [atom_succ]
  push_cast
  have he : ((n:ℝ)+1)*Real.sqrt ((n:ℝ)+1)*(central n / (2*((n:ℝ)+1))) =
      (Real.sqrt ((n:ℝ)+1)*central n)/2 := by field_simp
  rw [he]
  constructor
  · have low : (1/2:ℝ)^2 ≤ (Real.sqrt (n+1:ℝ)*central n)^2 := by
      rw [hs]; nlinarith [h.1,sq_nonneg (central n)]
    nlinarith
  · have high : (Real.sqrt (n+1:ℝ)*central n)^2 ≤ 1 := hs.trans_le h.2
    nlinarith

private theorem catalan_monotone : Monotone catalan := by
  apply monotone_nat_of_le_succ
  intro k
  rw [catalan_succ]
  have h := Finset.single_le_sum
    (f := fun i : Fin (k+1) => catalan i * catalan (k-i))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ (0 : Fin (k+1)))
  simpa using h

theorem atom_shift_bound (a j : ℕ) : atom a ≤ 4^j * atom (a+j) := by
  cases a with
  | zero => exact (mul_nonneg (by positivity) (atom_nonneg _))
  | succ a =>
    rw [Nat.succ_add]
    simp only [atom, pow_add]
    have he : (4:ℝ)^j ≠ 0 := by positivity
    have h : (catalan a : ℝ) ≤ catalan (a+j) := by
      exact_mod_cast catalan_monotone (Nat.le_add_right a j)
    have e : (4:ℝ)^j * ((catalan (a+j):ℝ) / (2*(4^a * 4^j))) =
        (catalan (a+j):ℝ) / (2*4^a) := by field_simp
    rw [e]
    gcongr

theorem radius_bounds : 0 < radius ∧ radius < 1/5 := by
  unfold radius
  constructor <;> nlinarith [sq_sqrt (by norm_num : 0 ≤ (2:ℝ)), sqrt_nonneg 2]

theorem atom_le_half (j : ℕ) : atom j ≤ 1/2 := by
  by_cases h : j = 0
  · norm_num [h,atom]
  have hj : (1:ℝ) ≤ j := by exact_mod_cast (by omega : 1 ≤ j)
  have hs : 1 ≤ Real.sqrt (j:ℝ) := by
    exact Real.one_le_sqrt.mpr hj
  have hw : (1:ℝ) ≤ (j:ℝ)*Real.sqrt j := one_le_mul_of_one_le_of_one_le hj hs
  exact (le_mul_of_one_le_left (atom_nonneg j) hw).trans (atom_size_bounds (by omega : 0 < j)).2

theorem convolution_bounds (n : ℕ) :
    0 ≤ ∑ j ∈ Finset.Ioo 0 n, (radius^2)^j * atom j * atom (n-j) ∧
    ∑ j ∈ Finset.Ioo 0 n, (radius^2)^j * atom j * atom (n-j) ≤ (2/3) * atom n := by
  have ht : 4*radius^2 ≤ 1/4 := by
    nlinarith [radius_bounds.1, radius_bounds.2,
      mul_nonneg radius_bounds.1.le (sub_nonneg.mpr radius_bounds.2.le)]
  constructor
  · exact sum_nonneg fun j _ => mul_nonneg (mul_nonneg (by positivity) (atom_nonneg j)) (atom_nonneg _)
  · calc
      _ ≤ ∑ j ∈ Finset.Ioo 0 n, (1/4:ℝ)^j * ((1/2)*atom n) := by
        apply sum_le_sum
        intro j hj
        have hjn := (Finset.mem_Ioo.mp hj).2.le
        have shift := atom_shift_bound (n-j) j
        rw [Nat.sub_add_cancel hjn] at shift
        calc
          _ ≤ (radius^2)^j * (1/2) * (4^j * atom n) := by
            gcongr
            · exact atom_nonneg _
            · exact atom_le_half _
          _ = (4*radius^2)^j * ((1/2)*atom n) := by rw [mul_pow]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ht _)
            (mul_nonneg (by norm_num) (atom_nonneg n))
      _ ≤ ∑ j ∈ Finset.range n, (1/4:ℝ)^j * ((1/2)*atom n) := by
        apply sum_le_sum_of_subset_of_nonneg
        · exact fun j hj => mem_range.mpr (mem_Ioo.mp hj).2
        · exact fun j _ _ => mul_nonneg (by positivity) (mul_nonneg (by norm_num) (atom_nonneg n))
      _ ≤ _ := by
        rw [← sum_mul, geom_sum_eq (by norm_num : (1/4:ℝ) ≠ 1)]
        have hp : 0 ≤ (1/4:ℝ)^n := by positivity
        have hb : ((1/4:ℝ)^n-1)/(1/4-1) ≤ 4/3 := by
          rw [show ((1/4:ℝ)^n-1)/(1/4-1) = 4/3 - (4/3)*(1/4:ℝ)^n by ring]
          linarith only [hp]
        calc
          _ ≤ (4/3:ℝ)*((1/2)*atom n) := mul_le_mul_of_nonneg_right hb
            (mul_nonneg (by norm_num) (atom_nonneg n))
          _ = _ := by ring

end SeparableSize

end
end Item38_SchroederCriticalMass

section Item38_SchroederSizeSeries

noncomputable section

namespace SeparableSize

open Finset PowerSeries

private abbrev item38_SchroederSizeSeries_PS := PowerSeries ℝ

private def largeSeries : item38_SchroederSizeSeries_PS := PowerSeries.mk fun n => (largeSchroder n : ℝ)

private theorem coeff_largeSeries (n : ℕ) :
    coeff n largeSeries = (largeSchroder n : ℝ) := by
  rw [largeSeries, coeff_mk]

private theorem largeSeries_eq :
    1 + largeSeries * X + largeSeries ^ 2 * X = largeSeries := by
  ext n
  cases n with
  | zero => simp [largeSeries]
  | succ n =>
    change coeff (n + 1) (1 + largeSeries * X + largeSeries ^ 2 * X) =
      coeff (n + 1) largeSeries
    simp only [map_add, coeff_one, n.succ_ne_zero, if_false, zero_add, coeff_succ_mul_X]
    rw [pow_two, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk
      (fun p => coeff p.1 largeSeries * coeff p.2 largeSeries) n]
    simp only [coeff_largeSeries]
    rw [← Nat.Iio_eq_range (n + 1), Finset.Iio_add_one_eq_Iic]
    exact_mod_cast (Nat.largeSchroder_succ n).symm

private def atomSeries : item38_SchroederSizeSeries_PS := PowerSeries.mk atom

private theorem coeff_atomSeries (n : ℕ) : coeff n atomSeries = atom n := by
  rw [atomSeries, coeff_mk]

private def quarterCatalan : item38_SchroederSizeSeries_PS :=
  rescale (1 / 4) (PowerSeries.map (Nat.castRingHom ℝ) catalanSeries)

private theorem quarterCatalan_eq :
    quarterCatalan ^ 2 * (C (1 / 4) * X) + 1 = quarterCatalan := by
  have h := congrArg (PowerSeries.map (Nat.castRingHom ℝ)) catalanSeries_sq_mul_X_add_one
  simpa [quarterCatalan, rescale_X] using congrArg (rescale (1 / 4 : ℝ)) h

private theorem atomSeries_eq : atomSeries = C (1 / 2) * (quarterCatalan * X) := by
  ext n
  cases n with
  | zero => simp [atomSeries, atom, coeff_zero_eq_constantCoeff_apply]
  | succ n =>
    simp only [atomSeries, coeff_mk, atom, coeff_C_mul, coeff_succ_mul_X, quarterCatalan,
      coeff_rescale, coeff_map, catalanSeries_coeff, Nat.coe_castRingHom]
    rw [div_pow, one_pow]
    ring

private theorem atom_square_root : (1 - atomSeries) ^ 2 = (1 : item38_SchroederSizeSeries_PS) - X := by
  have half_sq : (C (1 / 2 : ℝ) : item38_SchroederSizeSeries_PS) ^ 2 = C (1 / 4) := by
    rw [← map_pow]
    norm_num
  have two_half : (2 : item38_SchroederSizeSeries_PS) * C (1 / 2) = 1 := by
    norm_cast
    change C (2 : ℝ) * C (1 / 2 : ℝ) = 1
    rw [← map_mul]
    norm_num
  have hsq : atomSeries ^ 2 = X * (quarterCatalan - 1) := by
    calc
      atomSeries ^ 2 = X * (quarterCatalan ^ 2 * (C (1 / 4) * X)) := by
        rw [atomSeries_eq, mul_pow, half_sq]
        ring
      _ = X * (quarterCatalan - 1) := by
        rw [eq_sub_of_add_eq quarterCatalan_eq]
  have htwo : 2 * atomSeries = X * quarterCatalan := by
    rw [atomSeries_eq, ← mul_assoc, two_half]
    ring
  linear_combination hsq - htwo

theorem atomSeries_square_root :
    ((1 : PowerSeries ℝ) - PowerSeries.mk atom) ^ 2 = 1 - X :=
  atom_square_root

private def discriminantRoot : item38_SchroederSizeSeries_PS := 1 - X - 2 * (largeSeries * X)

private theorem discriminantRoot_sq : discriminantRoot ^ 2 = 1 - 6 * X + X ^ 2 := by
  unfold discriminantRoot
  linear_combination (4 * X) * largeSeries_eq

theorem largeSchroder_discriminant :
    ((1 : PowerSeries ℝ) - X - 2 * ((PowerSeries.mk fun n => (largeSchroder n : ℝ)) * X))^2 =
      1 - 6 * X + X ^ 2 := discriminantRoot_sq

private theorem radius_eq : 1 + radius ^ 2 = 6 * radius := by
  unfold radius
  nlinarith [sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

private theorem discriminantRoot_scaled :
    rescale radius discriminantRoot = (1 - atomSeries) * (1 - rescale (radius ^ 2) atomSeries) := by
  let p : item38_SchroederSizeSeries_PS := rescale radius discriminantRoot
  let q : item38_SchroederSizeSeries_PS := (1 - atomSeries) * (1 - rescale (radius ^ 2) atomSeries)
  have hrad : (1 : item38_SchroederSizeSeries_PS) + C radius ^ 2 = 6 * C radius := by
    simpa only [map_add, map_one, map_pow, map_mul, map_ofNat] using
      congrArg (C (R := ℝ)) radius_eq
  have hp : p ^ 2 = 1 - 6 * (C radius * X) + (C radius * X) ^ 2 := by
    simpa only [p, map_add, map_sub, map_one, map_pow, map_mul, map_ofNat, rescale_X] using
      congrArg (rescale radius) discriminantRoot_sq
  have hq : q ^ 2 = (1 - X) * (1 - C (radius ^ 2) * X) := by
    have h := congrArg (rescale (radius ^ 2)) atom_square_root
    have h' : (1 - rescale (radius ^ 2) atomSeries) ^ 2 = 1 - C (radius ^ 2) * X := by
      simpa only [map_pow, map_sub, map_one, rescale_X] using h
    simp only [q, mul_pow, atom_square_root, h']
  have he : p ^ 2 = q ^ 2 := by
    rw [hp, hq, map_pow]
    linear_combination X * hrad
  have hp0 : coeff 0 p = 1 := by
    simp [p, discriminantRoot, coeff_zero_eq_constantCoeff_apply]
  have hq0 : coeff 0 q = 1 := by
    change coeff 0 ((1 - atomSeries) * (1 - rescale (radius ^ 2) atomSeries)) = 1
    rw [coeff_zero_eq_constantCoeff_apply, map_mul]
    have h0 : constantCoeff atomSeries = 0 := rfl
    have h0' : constantCoeff (rescale (radius ^ 2) atomSeries) = 0 := by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, pow_zero, one_mul,
        coeff_zero_eq_constantCoeff_apply, h0]
    simp [h0, h0']
  have hsum : p + q ≠ 0 := by
    intro h
    have h0 := congrArg (coeff 0) h
    change coeff 0 (p + q) = coeff 0 (0 : item38_SchroederSizeSeries_PS) at h0
    rw [map_add, map_zero, hp0, hq0] at h0
    norm_num at h0
  have hmul : (p - q) * (p + q) = 0 := by linear_combination he
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hsum)

private theorem coeff_atom_convolution (n : ℕ) :
    coeff n (rescale (radius ^ 2) atomSeries * atomSeries) =
      ∑ j ∈ Finset.Ioo 0 n, (radius ^ 2) ^ j * atom j * atom (n - j) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk
    (fun p => coeff p.1 (rescale (radius ^ 2) atomSeries) * coeff p.2 atomSeries) n]
  simp only [coeff_rescale, coeff_atomSeries]
  symm
  apply Finset.sum_subset
  · intro j hj
    simp only [Finset.mem_Ioo] at hj
    simp only [Finset.mem_range]
    omega
  · intro j hj hji
    simp only [Finset.mem_range] at hj
    simp only [Finset.mem_Ioo] at hji
    have he : j = 0 ∨ j = n := by omega
    rcases he with rfl | rfl <;> simp [atom]

theorem smallSchroder_size_convolution {n : ℕ} (hn : 2 ≤ n) :
    4 * (smallSchroder n : ℝ) * radius ^ n =
      atom n + (radius ^ 2) ^ n * atom n -
        ∑ j ∈ Finset.Ioo 0 n, (radius ^ 2) ^ j * atom j * atom (n - j) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hk : k ≠ 0 := by omega
  have hs : 2 * (smallSchroder (k + 1) : ℝ) = (largeSchroder k : ℝ) := by
    exact_mod_cast Nat.two_mul_smallSchroder_succ hk
  have h := congrArg (coeff (k + 1)) discriminantRoot_scaled
  have hlin : coeff (k + 1) (X : item38_SchroederSizeSeries_PS) = 0 := by
    rw [coeff_X, if_neg (by omega)]
  have htwo : (2 : item38_SchroederSizeSeries_PS) = C (2 : ℝ) := (map_ofNat (C (R := ℝ)) 2).symm
  have hq : (1 - atomSeries) * (1 - rescale (radius ^ 2) atomSeries) =
      1 - atomSeries - rescale (radius ^ 2) atomSeries +
        rescale (radius ^ 2) atomSeries * atomSeries := by ring
  rw [hq] at h
  simp only [coeff_rescale, discriminantRoot, map_sub, coeff_one, Nat.succ_ne_zero,
    if_false, hlin, htwo, coeff_C_mul, coeff_succ_mul_X, coeff_largeSeries, map_add,
    coeff_atom_convolution, coeff_atomSeries, zero_sub, sub_zero, mul_zero] at h
  rw [← hs] at h
  simp only [Nat.succ_eq_add_one] at ⊢
  linear_combination -h

end SeparableSize

end
end Item38_SchroederSizeSeries

section Item38_SchroederSizeBounds

noncomputable section
namespace SeparableSize

theorem smallSchroder_size_bounds {n : ℕ} (hn : 2 ≤ n) :
    1/48 ≤ (n:ℝ) * Real.sqrt n * ((smallSchroder n : ℝ) * radius ^ n) ∧
    (n:ℝ) * Real.sqrt n * ((smallSchroder n : ℝ) * radius ^ n) ≤ 1/4 := by
  have eqn := smallSchroder_size_convolution hn
  have conv := convolution_bounds n
  have atoms := atom_size_bounds (by omega : 0 < n)
  have hp : 0 ≤ (radius ^ 2)^n * atom n := mul_nonneg (by positivity) (atom_nonneg n)
  have hr : radius ^ 2 ≤ 1 := by
    nlinarith [radius_bounds.1, radius_bounds.2,
      mul_nonneg radius_bounds.1.le (sub_nonneg.mpr radius_bounds.2.le)]
  have hu : (radius ^ 2)^n * atom n ≤ atom n :=
    mul_le_of_le_one_left (atom_nonneg n) (pow_le_one₀ (sq_nonneg _) hr)
  have lo : (1/12:ℝ) * atom n ≤ (smallSchroder n : ℝ) * radius ^ n := by
    linarith [eqn, conv.2, hp]
  have hi : (smallSchroder n : ℝ) * radius ^ n ≤ (1/2:ℝ)*atom n := by
    linarith [eqn, conv.1, hu]
  have hw : 0 ≤ (n:ℝ)*Real.sqrt n := by positivity
  constructor
  · nlinarith [atoms.1, mul_le_mul_of_nonneg_left lo hw]
  · nlinarith [atoms.2, mul_le_mul_of_nonneg_left hi hw]

end SeparableSize

end
end Item38_SchroederSizeBounds

section Item38_SeparableSource

open Filter
open scoped Topology

namespace SeparableSource

def WordCut {n : ℕ} {α : Type*} [LT α] (f : Fin n → α) : Prop :=
  ∃ k : ℕ, 0 < k ∧ k < n ∧ ∀ i j : Fin n, i.val < k → k ≤ j.val → f i < f j

def DirectCut {n : ℕ} (π : Perm (Fin n)) : Prop := WordCut π

def SkewCut {n : ℕ} (π : Perm (Fin n)) : Prop :=
  WordCut (fun i => OrderDual.toDual (π i))

def complement {n : ℕ} (π : Perm (Fin n)) : Perm (Fin n) :=
  π.trans Fin.revPerm

@[simp] theorem complement_apply {n : ℕ} (π : Perm (Fin n)) (i : Fin n) :
    complement π i = (π i).rev := rfl

@[simp] theorem complement_complement {n : ℕ} (π : Perm (Fin n)) :
    complement (complement π) = π := by
  ext i
  simp

@[simp] theorem separable_complement {n : ℕ} (π : Perm (Fin n)) :
    Separable (complement π) ↔ Separable π := by
  unfold Separable WordAvoids
  simp only [complement_apply, Fin.rev_lt_rev]
  constructor
  · intro h i j k l hij hjk hkl
    obtain ⟨h₁, h₂⟩ := h i j k l hij hjk hkl
    exact ⟨fun hp => h₂ ⟨hp.2.2, hp.2.1, hp.1⟩, fun hp => h₁ ⟨hp.2.2, hp.2.1, hp.1⟩⟩
  · intro h i j k l hij hjk hkl
    obtain ⟨h₁, h₂⟩ := h i j k l hij hjk hkl
    exact ⟨fun hp => h₂ ⟨hp.2.2, hp.2.1, hp.1⟩, fun hp => h₁ ⟨hp.2.2, hp.2.1, hp.1⟩⟩

@[simp] theorem directCut_complement {n : ℕ} (π : Perm (Fin n)) :
    DirectCut (complement π) ↔ SkewCut π := by
  simp only [DirectCut, SkewCut, WordCut, complement_apply, Fin.rev_lt_rev]
  rfl

@[simp] theorem skewCut_complement {n : ℕ} (π : Perm (Fin n)) :
    SkewCut (complement π) ↔ DirectCut π := by
  simpa only [complement_complement] using (directCut_complement (complement π)).symm

theorem cuts_disjoint {n : ℕ} (π : Perm (Fin n)) : DirectCut π → ¬ SkewCut π := by
  rintro ⟨k, hk₀, hkn, hk⟩ ⟨l, hl₀, hln, hl⟩
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨n - 1, by omega⟩
  have hd := hk i j (by dsimp [i]; omega) (by dsimp [j]; omega)
  have hs := hl i j (by dsimp [i]; omega) (by dsimp [j]; omega)
  exact (lt_asymm hd) hs

def rootSignEquiv (n : ℕ) :
    {π : Perm (Fin n) // Separable π ∧ DirectCut π} ≃
    {π : Perm (Fin n) // Separable π ∧ SkewCut π} where
  toFun π := ⟨complement π.1, (separable_complement π.1).2 π.2.1,
    (skewCut_complement π.1).2 π.2.2⟩
  invFun π := ⟨complement π.1, (separable_complement π.1).2 π.2.1,
    (directCut_complement π.1).2 π.2.2⟩
  left_inv π := Subtype.ext (complement_complement π.1)
  right_inv π := Subtype.ext (complement_complement π.1)

theorem card_root_sign_eq (n : ℕ) :
    card {π : Perm (Fin n) // Separable π ∧ DirectCut π} =
      card {π : Perm (Fin n) // Separable π ∧ SkewCut π} :=
  card_congr (rootSignEquiv n)

private theorem wordAvoids_dual {n : ℕ} {α : Type*} [LT α] {f : Fin n → α}
    (h : WordAvoids f) : WordAvoids (fun i => OrderDual.toDual (f i)) := by
  intro i j k l hij hjk hkl
  obtain ⟨h₁, h₂⟩ := h i j k l hij hjk hkl
  exact ⟨fun hp => h₂ ⟨hp.2.2, hp.2.1, hp.1⟩, fun hp => h₁ ⟨hp.2.2, hp.2.1, hp.1⟩⟩

private theorem extend_word_cut {n : ℕ} {α : Type*} [LinearOrder α]
    {f : Fin (n + 1) → α} (hf : Injective f) (ha : WordAvoids f)
    (hc : WordCut (fun i : Fin n => f i.castSucc)) :
    WordCut f ∨ WordCut (fun i => OrderDual.toDual (f i)) := by
  classical
  obtain ⟨k, hk₀, hkn, hc⟩ := hc
  let last : Fin (n + 1) := Fin.last n
  have cross (i j : Fin (n + 1)) (hi : i.val < k) (hj : k ≤ j.val) (hjn : j.val < n) :
      f i < f j :=
    hc ⟨i.val, hi.trans hkn⟩ ⟨j.val, hjn⟩ hi hj
  have last_of_ge {i : Fin (n + 1)} (hi : n ≤ i.val) : i = last := by
    apply Fin.ext
    have := i.isLt
    change i.val = n
    omega
  by_cases fits : ∀ i : Fin (n + 1), i.val < k → f i < f last
  · left
    refine ⟨k, hk₀, by omega, fun i j hi hj => ?_⟩
    by_cases h : j.val < n
    · exact cross i j hi hj h
    · rw [last_of_ge (by omega : n ≤ j.val)]
      exact fits i hi
  · push Not at fits
    obtain ⟨a, hak, hal⟩ := fits
    have ha_last : a ≠ last := by
      intro h
      subst a
      change n < k at hak
      omega
    have high_a : f last < f a := lt_of_le_of_ne hal (fun e => ha_last (hf e).symm)
    have low_position (i : Fin (n + 1)) (hi : f i < f last) : i.val < k := by
      have hn : i.val < n := by
        by_contra! h
        exact (lt_irrefl _) ((last_of_ge h) ▸ hi)
      by_contra! h
      exact (lt_asymm (high_a.trans (cross a i hak h hn))) hi
    have no_high_before_low (i j : Fin (n + 1)) (hij : i < j)
        (hi : f last < f i) (hj : f j < f last) : False := by
      let b : Fin (n + 1) := ⟨k, by omega⟩
      have hjk := low_position j hj
      have hijk : i.val < k := (show i.val < j.val from hij).trans hjk
      have hbl : b < last := hkn
      exact (ha i j b last hij hjk hbl).2 ⟨hj, hi, cross i b hijk le_rfl hkn⟩
    by_cases hl : ∃ i : Fin (n + 1), f i < f last
    · left
      let highs := Finset.univ.filter fun i : Fin (n + 1) => f last < f i
      have hne : highs.Nonempty := ⟨a, by simp [highs, high_a]⟩
      let b := highs.min' hne
      have hb : f last < f b := (mem_filter.mp (Finset.min'_mem _ hne)).2
      have hn : b.val < n := by
        by_contra! hh
        exact (lt_irrefl _) ((last_of_ge hh) ▸ hb)
      have hb₀ : 0 < b.val := by
        obtain ⟨i, hi⟩ := hl
        have hbi : ¬ b < i := fun e => no_high_before_low b i e hb hi
        have hne : i ≠ b := fun e => (lt_asymm hb) (e ▸ hi)
        have hit : i < b := lt_of_le_of_ne (le_of_not_gt hbi) hne
        exact lt_of_le_of_lt (Nat.zero_le i.val) hit
      refine ⟨b.val, hb₀, by omega, fun i j hi hj => ?_⟩
      have hi_last : f i < f last := by
        by_contra! h
        have hi_n : i.val < n := hi.trans hn
        have hne : i ≠ last := by
          intro e
          subst i
          exact (lt_irrefl n) hi_n
        have hi_high : f last < f i := lt_of_le_of_ne h (fun e => hne (hf e).symm)
        exact (not_le_of_gt hi) (Finset.min'_le highs i (by simp [highs, hi_high]))
      have hlast_j : f last ≤ f j := by
        by_contra! h
        rcases eq_or_lt_of_le (show b ≤ j from hj) with e | e
        · exact (lt_asymm hb) (e.symm ▸ h)
        · exact no_high_before_low b j e hb h
      exact hi_last.trans_le hlast_j
    · right
      push Not at hl
      refine ⟨n, by omega, by omega, fun i j hi hj => ?_⟩
      rw [last_of_ge hj]
      exact lt_of_le_of_ne (hl i) (fun e => by
        have he := congrArg Fin.val (hf e)
        change i.val = n at he
        omega)

theorem word_has_cut {α : Type*} [LinearOrder α] {n : ℕ} (f : Fin n → α)
    (hf : Injective f) (ha : WordAvoids f) (hn : 2 ≤ n) :
    WordCut f ∨ WordCut (fun i => OrderDual.toDual (f i)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hsmall : n < 2
    · have he : n = 1 := by omega
      subst n
      let i : Fin 2 := 0
      let j : Fin 2 := 1
      have hne : f i ≠ f j := fun h => (show i ≠ j by decide) (hf h)
      have endpoints (x y : Fin 2) (hx : x.val < 1) (hy : 1 ≤ y.val) : x = i ∧ y = j := by
        constructor <;> apply Fin.ext
        · change x.val = 0
          omega
        · change y.val = 1
          have := y.isLt
          omega
      rcases lt_or_gt_of_ne hne with h | h
      · left
        refine ⟨1, by decide, by decide, fun x y hx hy => ?_⟩
        obtain ⟨rfl, rfl⟩ := endpoints x y hx hy
        exact h
      · right
        refine ⟨1, by decide, by decide, fun x y hx hy => ?_⟩
        obtain ⟨rfl, rfl⟩ := endpoints x y hx hy
        exact h
    · let pre := fun i : Fin n => f i.castSucc
      have hp : WordAvoids pre := by
        intro i j k l hij hjk hkl
        exact ha i.castSucc j.castSucc k.castSucc l.castSucc hij hjk hkl
      have hpi : Injective pre := fun _ _ h => Fin.castSucc_injective _ (hf h)
      rcases ih pre hpi hp (by omega) with h | h
      · exact extend_word_cut hf ha h
      · exact (extend_word_cut (f := fun i => OrderDual.toDual (f i)) hf (wordAvoids_dual ha) h).symm

theorem separable_has_cut {n : ℕ} {π : Perm (Fin n)} (ha : Separable π) (hn : 2 ≤ n) :
    DirectCut π ∨ SkewCut π := word_has_cut π π.injective ha hn

def directSum {m n : ℕ} (p : Perm (Fin m)) (q : Perm (Fin n)) :
    Perm (Fin (m + n)) :=
  (finSumFinEquiv.symm.trans (p.sumCongr q)).trans finSumFinEquiv

@[simp] theorem directSum_left {m n : ℕ} (p : Perm (Fin m))
    (q : Perm (Fin n)) (i : Fin m) :
    directSum p q (i.castAdd n) = (p i).castAdd n := by simp [directSum]

@[simp] theorem directSum_right {m n : ℕ} (p : Perm (Fin m))
    (q : Perm (Fin n)) (i : Fin n) :
    directSum p q (i.natAdd m) = (q i).natAdd m := by simp [directSum]

private theorem left_lt_right {m n : ℕ} (i : Fin m) (j : Fin n) :
    i.castAdd n < j.natAdd m := by
  change i.val < m + j.val
  omega

private theorem castAdd_lt {m n : ℕ} {i j : Fin m} :
    i.castAdd n < j.castAdd n ↔ i < j := Iff.rfl

theorem separable_directSum_iff {m n : ℕ} (p : Perm (Fin m))
    (q : Perm (Fin n)) : Separable (directSum p q) ↔ Separable p ∧ Separable q := by
  simp only [Separable, WordAvoids, Fin.forall_fin_add, directSum_left,
    directSum_right, castAdd_lt, Fin.natAdd_lt_natAdd_iff,
    left_lt_right, not_lt_of_ge (le_of_lt (left_lt_right _ _))]
  aesop

def skewSum {m n : ℕ} (p : Perm (Fin m)) (q : Perm (Fin n)) :
    Perm (Fin (m + n)) :=
  complement (directSum (complement p) (complement q))

theorem separable_skewSum_iff {m n : ℕ} (p : Perm (Fin m))
    (q : Perm (Fin n)) : Separable (skewSum p q) ↔ Separable p ∧ Separable q := by
  simp only [skewSum, separable_complement, separable_directSum_iff]

@[simp] theorem skewSum_left_val {m n : ℕ} (p : Perm (Fin m))
    (q : Perm (Fin n)) (i : Fin m) :
    (skewSum p q (i.castAdd n)).val = n + (p i).val := by
  simp only [skewSum, complement_apply, directSum_left, Fin.val_rev, Fin.val_castAdd]
  have := (p i).isLt
  omega

@[simp] theorem skewSum_right_val {m n : ℕ} (p : Perm (Fin m))
    (q : Perm (Fin n)) (j : Fin n) :
    (skewSum p q (j.natAdd m)).val = (q j).val := by
  simp only [skewSum, complement_apply, directSum_right, Fin.val_rev, Fin.val_natAdd]
  have := (q j).isLt
  omega

theorem miss_directSum_iff {m n : ℕ} (p : Perm (Fin m))
    (q : Perm (Fin n)) (d : ℤ) : miss (directSum p q) d ↔ miss p d ∧ miss q d := by
  simp only [miss, Fin.forall_fin_add, directSum_left, directSum_right,
    Fin.val_castAdd, Fin.val_natAdd, cast_add, add_sub_add_left_eq_sub]

theorem miss_skewSum_iff {m n : ℕ} (p : Perm (Fin m))
    (q : Perm (Fin n)) (d : ℤ) : miss (skewSum p q) d ↔ miss p (d - n) ∧ miss q (d + m) := by
  simp only [miss, Fin.forall_fin_add, skewSum_left_val, skewSum_right_val,
    Fin.val_castAdd, Fin.val_natAdd, cast_add]
  constructor <;> rintro ⟨x, y⟩
  · exact ⟨fun i hi => x i (by omega), fun j hj => y j (by omega)⟩
  · exact ⟨fun i hi => x i (by omega), fun j hj => y j (by omega)⟩

private theorem invariant_prefix {m n : ℕ} (p : Perm (Fin (m + n)))
    (h : ∀ i j : Fin (m + n), i.val < m → m ≤ j.val → p i < p j) :
    ∀ i, (p i).val < m ↔ i.val < m := by
  classical
  let initialSet := Finset.univ.filter fun i : Fin (m + n) => i.val < m
  let image := initialSet.image p
  have hm (i : Fin (m + n)) : i ∈ initialSet ↔ i.val < m := by simp [initialSet]
  have sameCard : image.card = initialSet.card := Finset.card_image_of_injective initialSet p.injective
  have cover : initialSet ⊆ image := by
    intro y hy
    by_contra miss
    let j := p.symm y
    have hpj : p j = y := p.apply_symm_apply y
    have hj : m ≤ j.val := by
      by_contra! hsmall
      exact miss (hpj ▸ Finset.mem_image_of_mem p ((hm j).2 hsmall))
    have subset : image ⊆ initialSet := by
      intro z hz
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
      have lt := h i j ((hm i).1 hi) hj
      rw [hpj] at lt
      exact (hm (p i)).2 ((show (p i).val < y.val from lt).trans ((hm y).1 hy))
    exact miss ((Finset.eq_of_subset_of_card_le subset sameCard.ge).symm ▸ hy)
  have equal : initialSet = image := Finset.eq_of_subset_of_card_le cover sameCard.le
  intro i
  constructor
  · intro hi
    have hmem : p i ∈ image := equal ▸ (hm (p i)).2 hi
    obtain ⟨j, hj, e⟩ := Finset.mem_image.mp hmem
    exact (hm i).1 (p.injective e ▸ hj)
  · intro hi
    have hmem : p i ∈ image := Finset.mem_image_of_mem p ((hm i).2 hi)
    exact (hm (p i)).1 (equal.symm ▸ hmem)

private def prefixIndices (m n : ℕ) : Fin m ≃ {i : Fin (m + n) // i.val < m} where
  toFun i := ⟨i.castAdd n, i.isLt⟩
  invFun i := ⟨i.val.val, i.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def suffixIndices (m n : ℕ) : Fin n ≃ {i : Fin (m + n) // m ≤ i.val} where
  toFun i := ⟨i.natAdd m, Nat.le_add_right _ _⟩
  invFun i := ⟨i.val.val - m, by have := i.val.isLt; omega⟩
  left_inv i := Fin.ext (by change m + i.val - m = i.val; omega)
  right_inv i := Subtype.ext (Fin.ext (by change m + (i.val.val - m) = i.val.val; have := i.2; omega))

theorem split_direct {m n : ℕ} (p : Perm (Fin (m + n)))
    (h : ∀ i j : Fin (m + n), i.val < m → m ≤ j.val → p i < p j) :
    ∃! a : Perm (Fin m) × Perm (Fin n), directSum a.1 a.2 = p := by
  have inv := invariant_prefix p h
  let left := (prefixIndices m n).symm.permCongr (p.subtypeEquiv (fun i => (inv i).symm))
  let right := (suffixIndices m n).symm.permCongr (p.subtypeEquiv (fun i => by
    have := inv i
    change m ≤ i.val ↔ m ≤ (p i).val
    omega))
  have liftLeft (i : Fin m) : (left i).castAdd n = p (i.castAdd n) := Fin.ext rfl
  have liftRight (i : Fin n) : (right i).natAdd m = p (i.natAdd m) := by
    apply Fin.ext
    change m + ((p (i.natAdd m)).val - m) = (p (i.natAdd m)).val
    have hh := inv (i.natAdd m)
    change (p (i.natAdd m)).val < m ↔ m + i.val < m at hh
    omega
  refine ⟨⟨left, right⟩, ?_, ?_⟩
  · apply Equiv.ext
    refine Fin.addCases ?_ ?_
    · intro i
      simpa only [directSum_left] using liftLeft i
    · intro i
      simpa only [directSum_right] using liftRight i
  · rintro ⟨a, b⟩ e
    apply Prod.ext
    · apply Equiv.ext
      intro i
      have hi := congrArg (fun v : Perm _ => v (i.castAdd n)) e
      simp only [directSum_left] at hi
      exact Fin.ext (congrArg (fun x : Fin (m + n) => x.val) (hi.trans (liftLeft i).symm))
    · apply Equiv.ext
      intro i
      have hi := congrArg (fun v : Perm _ => v (i.natAdd m)) e
      simp only [directSum_right] at hi
      have he := congrArg Fin.val (hi.trans (liftRight i).symm)
      exact Fin.ext (Nat.add_left_cancel he)

theorem split_skew {m n : ℕ} (p : Perm (Fin (m + n)))
    (h : ∀ i j : Fin (m + n), i.val < m → m ≤ j.val → p j < p i) :
    ∃! a : Perm (Fin m) × Perm (Fin n), skewSum a.1 a.2 = p := by
  have hc (i j : Fin (m + n)) (hi : i.val < m) (hj : m ≤ j.val) :
      complement p i < complement p j := by simpa only [complement_apply, Fin.rev_lt_rev] using h i j hi hj
  obtain ⟨⟨a, b⟩, hab, huniq⟩ := split_direct (complement p) hc
  refine ⟨⟨complement a, complement b⟩, ?_, ?_⟩
  · simpa only [skewSum, complement_complement] using congrArg complement hab
  · rintro ⟨x, y⟩ hxy
    have he : directSum (complement x) (complement y) = complement p := by
      simpa only [skewSum, complement_complement] using congrArg complement hxy
    have hu := huniq (complement x, complement y) he
    exact Prod.ext (by simpa using congrArg (fun q => complement q.1) hu)
      (by simpa using congrArg (fun q => complement q.2) hu)

def ascendingAt {n : ℕ} (p : Perm (Fin n)) (k : ℕ) : Prop :=
  ∀ i j : Fin n, i.val < k → k ≤ j.val → p i < p j

theorem directSum_cut_in_left {m n k : ℕ} (hk : k ≤ m) (p : Perm (Fin m))
    (q : Perm (Fin n)) : ascendingAt (directSum p q) k ↔ ascendingAt p k := by
  unfold ascendingAt
  constructor
  · intro h i j hi hj
    simpa only [directSum_left, castAdd_lt] using h (i.castAdd n) (j.castAdd n) hi hj
  · intro h
    refine Fin.addCases ?_ ?_
    · intro i
      refine Fin.addCases ?_ ?_
      · intro j hi hj
        simpa only [directSum_left, castAdd_lt] using h i j hi hj
      · intro j _ _
        simp only [directSum_left, directSum_right, left_lt_right]
    · intro i j hi _
      change m + i.val < k at hi
      omega

theorem least_direct_block {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (p : Perm (Fin m))
    (q : Perm (Fin n)) :
    IsLeast {k : ℕ | 0 < k ∧ k < m+n ∧ ascendingAt (directSum p q) k} m ↔ ¬ DirectCut p := by
  constructor
  · rintro h ⟨k, hk₀, hkm, hk⟩
    have hc : ascendingAt (directSum p q) k := (directSum_cut_in_left hkm.le p q).2 hk
    have hle := h.2 (show k ∈ {k : ℕ | 0 < k ∧ k < m+n ∧ ascendingAt (directSum p q) k} from
      ⟨hk₀, by omega, hc⟩)
    exact (not_le_of_gt hkm) hle
  · intro h
    have hmCut : ascendingAt p m := fun _ j _ hj => False.elim ((not_le_of_gt j.isLt) hj)
    refine ⟨⟨hm, by omega, (directSum_cut_in_left le_rfl p q).2 hmCut⟩, ?_⟩
    rintro k ⟨hk₀, _, hc⟩
    by_contra! hkm
    exact h ⟨k, hk₀, hkm, (directSum_cut_in_left hkm.le p q).1 hc⟩

theorem least_skew_block {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (p : Perm (Fin m))
    (q : Perm (Fin n)) :
    IsLeast {k : ℕ | 0 < k ∧ k < m+n ∧ ascendingAt (complement (skewSum p q)) k} m ↔
      ¬ SkewCut p := by
  simpa only [skewSum, complement_complement, directCut_complement] using
    least_direct_block hm hn (complement p) (complement q)

private theorem sep_one (n : ℕ) : Separable (1 : Perm (Fin n)) := by
  intro i j k l hij hjk hkl
  simp only [Perm.one_apply]
  exact ⟨fun h => (not_lt_of_ge (hij.trans hjk).le) h.1,
    fun h => (not_lt_of_ge ((hij.trans hjk).trans hkl).le) h.2.1⟩

inductive SignedBinaryTree : ℕ → Type where
  | leaf : SignedBinaryTree 1
  | direct {m n : ℕ} : SignedBinaryTree m → SignedBinaryTree n → SignedBinaryTree (m + n)
  | skew {m n : ℕ} : SignedBinaryTree m → SignedBinaryTree n → SignedBinaryTree (m + n)

def SignedBinaryTree.toPerm : {n : ℕ} → SignedBinaryTree n → Perm (Fin n)
  | _, .leaf => 1
  | _, .direct a b => directSum a.toPerm b.toPerm
  | _, .skew a b => skewSum a.toPerm b.toPerm

theorem SignedBinaryTree.separable {n : ℕ} (t : SignedBinaryTree n) : Separable t.toPerm := by
  induction t with
  | leaf => exact sep_one 1
  | direct a b ha hb => exact (separable_directSum_iff a.toPerm b.toPerm).2 ⟨ha, hb⟩
  | skew a b ha hb => exact (separable_skewSum_iff a.toPerm b.toPerm).2 ⟨ha, hb⟩

def SignedBinaryTree.leftIndecomposable : {n : ℕ} → SignedBinaryTree n → Prop
  | _, .leaf => True
  | _, .direct a b => (¬ DirectCut a.toPerm) ∧ a.leftIndecomposable ∧ b.leftIndecomposable
  | _, .skew a b => (¬ SkewCut a.toPerm) ∧ a.leftIndecomposable ∧ b.leftIndecomposable

private theorem least_witness {P : ℕ → Prop} (h : ∃ n, P n) :
    ∃ n, IsLeast {n | P n} n := by
  classical
  exact ⟨Nat.find h, Nat.find_spec h, fun _ hp => Nat.find_min' h hp⟩

theorem separable_iff_least_cut_expression {n : ℕ} (p : Perm (Fin n)) (hn : 0 < n) :
    Separable p ↔ ∃ t : SignedBinaryTree n, t.toPerm = p ∧ t.leftIndecomposable := by
  refine ⟨?_, by rintro ⟨t, rfl, _⟩; exact t.separable⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hp
    by_cases he : n = 1
    · subst n
      exact ⟨.leaf, Equiv.ext (fun _ => Subsingleton.elim _ _), trivial⟩
    rcases separable_has_cut hp (by omega) with hd | hs
    · change ∃ k, 0 < k ∧ k < n ∧ ascendingAt p k at hd
      obtain ⟨m, hleast⟩ := least_witness hd
      obtain ⟨hm, hmn, hc⟩ := hleast.1
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn.le
      obtain ⟨⟨a, b⟩, hab, _⟩ := split_direct p hc
      have good := (separable_directSum_iff a b).1 (hab.symm ▸ hp)
      have hInd := (least_direct_block hm (by omega) a b).1 (hab.symm ▸ hleast)
      obtain ⟨ta, hta, htaI⟩ := ih m (by omega) a hm good.1
      obtain ⟨tb, htb, htbI⟩ := ih k (by omega) b (by omega) good.2
      refine ⟨.direct ta tb, ?_, hta.symm ▸ hInd, htaI, htbI⟩
      change directSum ta.toPerm tb.toPerm = p
      rw [hta, htb, hab]
    · have hd := (directCut_complement p).2 hs
      change ∃ k, 0 < k ∧ k < n ∧ ascendingAt (complement p) k at hd
      obtain ⟨m, hleast⟩ := least_witness hd
      obtain ⟨hm, hmn, hc⟩ := hleast.1
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn.le
      have hdesc (i j : Fin (m + k)) (hi : i.val < m) (hj : m ≤ j.val) : p j < p i := by
        simpa only [complement_apply, Fin.rev_lt_rev] using hc i j hi hj
      obtain ⟨⟨a, b⟩, hab, _⟩ := split_skew p hdesc
      have good := (separable_skewSum_iff a b).1 (hab.symm ▸ hp)
      have hInd := (least_skew_block hm (by omega) a b).1 (hab.symm ▸ hleast)
      obtain ⟨ta, hta, htaI⟩ := ih m (by omega) a hm good.1
      obtain ⟨tb, htb, htbI⟩ := ih k (by omega) b (by omega) good.2
      refine ⟨.skew ta tb, ?_, hta.symm ▸ hInd, htaI, htbI⟩
      change skewSum ta.toPerm tb.toPerm = p
      rw [hta, htb, hab]

theorem SignedBinaryTree.size_pos {n : ℕ} (t : SignedBinaryTree n) : 0 < n := by
  induction t <;> omega

private theorem directSum_parts_eq {m n : ℕ} {a c : Perm (Fin m)}
    {b d : Perm (Fin n)} (h : directSum a b = directSum c d) : a = c ∧ b = d := by
  constructor <;> apply Equiv.ext
  · intro i
    have hi := congrArg (fun p : Perm _ => (p (i.castAdd n)).val) h
    simp only [directSum_left] at hi
    exact Fin.ext (show (a i).val = (c i).val from hi)
  · intro j
    have hj := congrArg (fun p : Perm _ => (p (j.natAdd m)).val) h
    simp only [directSum_right] at hj
    exact Fin.ext (Nat.add_left_cancel hj)

private theorem skewSum_parts_eq {m n : ℕ} {a c : Perm (Fin m)}
    {b d : Perm (Fin n)} (h : skewSum a b = skewSum c d) : a = c ∧ b = d := by
  have he : directSum (complement a) (complement b) = directSum (complement c) (complement d) := by
    simpa only [skewSum, complement_complement] using congrArg complement h
  obtain ⟨ha, hb⟩ := directSum_parts_eq he
  exact ⟨by simpa only [complement_complement] using congrArg complement ha,
    by simpa only [complement_complement] using congrArg complement hb⟩

private theorem perm_congr_heq {m n : ℕ} {p : Perm (Fin m)} {q : Perm (Fin n)}
    {α : Type*} (hn : m = n) (hp : HEq p q) (f : (k : ℕ) → Perm (Fin k) → α) :
    f m p = f n q := by
  subst n
  exact congrArg (f m) (eq_of_heq hp)

private theorem least_cut_expression_heq {m : ℕ} (t : SignedBinaryTree m)
    {n : ℕ} (u : SignedBinaryTree n) (hs : m = n) (hp : HEq t.toPerm u.toPerm)
    (ht : t.leftIndecomposable) (hu : u.leftIndecomposable) : HEq t u := by
  induction t generalizing n with
  | leaf =>
    cases u with
    | leaf => rfl
    | direct c d => have := c.size_pos; have := d.size_pos; omega
    | skew c d => have := c.size_pos; have := d.size_pos; omega
  | @direct i j a b iha ihb =>
    change (¬ DirectCut a.toPerm) ∧ a.leftIndecomposable ∧ b.leftIndecomposable at ht
    have ha := (least_direct_block a.size_pos b.size_pos a.toPerm b.toPerm).2 ht.1
    cases u with
    | leaf => have := a.size_pos; have := b.size_pos; omega
    | @direct k l c d =>
      change (¬ DirectCut c.toPerm) ∧ c.leftIndecomposable ∧ d.leftIndecomposable at hu
      have hc := (least_direct_block c.size_pos d.size_pos c.toPerm d.toPerm).2 hu.1
      have cuts := perm_congr_heq hs hp (fun n p => {k : ℕ | 0 < k ∧ k < n ∧ ascendingAt p k})
      change IsLeast {k : ℕ | 0 < k ∧ k < i+j ∧ ascendingAt (SignedBinaryTree.direct a b).toPerm k} i at ha
      rw [cuts] at ha
      have hik : i = k := ha.unique hc
      subst k
      have hjl : j = l := Nat.add_left_cancel hs
      subst l
      have ep : directSum a.toPerm b.toPerm = directSum c.toPerm d.toPerm := eq_of_heq hp
      obtain ⟨hleft, hright⟩ := directSum_parts_eq ep
      have eleft := eq_of_heq (iha c rfl (heq_of_eq hleft) ht.2.1 hu.2.1)
      have eright := eq_of_heq (ihb d rfl (heq_of_eq hright) ht.2.2 hu.2.2)
      cases eleft
      cases eright
      rfl
    | skew c d =>
      change (¬ SkewCut c.toPerm) ∧ c.leftIndecomposable ∧ d.leftIndecomposable at hu
      have hc := (least_skew_block c.size_pos d.size_pos c.toPerm d.toPerm).2 hu.1
      have h1 : DirectCut (SignedBinaryTree.direct a b).toPerm := ⟨i, ha.1⟩
      have h2 : SkewCut (SignedBinaryTree.skew c d).toPerm :=
        (directCut_complement _).1 ⟨_, hc.1⟩
      have e := perm_congr_heq hs hp (fun _ p => DirectCut p)
      exact False.elim (cuts_disjoint _ (e ▸ h1) h2)
  | @skew i j a b iha ihb =>
    change (¬ SkewCut a.toPerm) ∧ a.leftIndecomposable ∧ b.leftIndecomposable at ht
    have ha := (least_skew_block a.size_pos b.size_pos a.toPerm b.toPerm).2 ht.1
    cases u with
    | leaf => have := a.size_pos; have := b.size_pos; omega
    | direct c d =>
      change (¬ DirectCut c.toPerm) ∧ c.leftIndecomposable ∧ d.leftIndecomposable at hu
      have hc := (least_direct_block c.size_pos d.size_pos c.toPerm d.toPerm).2 hu.1
      have h1 : SkewCut (SignedBinaryTree.skew a b).toPerm :=
        (directCut_complement _).1 ⟨_, ha.1⟩
      have h2 : DirectCut (SignedBinaryTree.direct c d).toPerm := ⟨_, hc.1⟩
      have e := perm_congr_heq hs hp (fun _ p => SkewCut p)
      exact False.elim (cuts_disjoint _ h2 (e ▸ h1))
    | @skew k l c d =>
      change (¬ SkewCut c.toPerm) ∧ c.leftIndecomposable ∧ d.leftIndecomposable at hu
      have hc := (least_skew_block c.size_pos d.size_pos c.toPerm d.toPerm).2 hu.1
      have cuts := perm_congr_heq hs hp
        (fun n p => {k : ℕ | 0 < k ∧ k < n ∧ ascendingAt (complement p) k})
      change IsLeast {k : ℕ | 0 < k ∧ k < i+j ∧
        ascendingAt (complement (SignedBinaryTree.skew a b).toPerm) k} i at ha
      rw [cuts] at ha
      have hik : i = k := ha.unique hc
      subst k
      have hjl : j = l := Nat.add_left_cancel hs
      subst l
      have ep : skewSum a.toPerm b.toPerm = skewSum c.toPerm d.toPerm := eq_of_heq hp
      obtain ⟨hleft, hright⟩ := skewSum_parts_eq ep
      have eleft := eq_of_heq (iha c rfl (heq_of_eq hleft) ht.2.1 hu.2.1)
      have eright := eq_of_heq (ihb d rfl (heq_of_eq hright) ht.2.2 hu.2.2)
      cases eleft
      cases eright
      rfl

theorem separable_iff_unique_least_cut_expression {n : ℕ} (p : Perm (Fin n)) (hn : 0 < n) :
    Separable p ↔ ∃! t : SignedBinaryTree n, t.toPerm = p ∧ t.leftIndecomposable := by
  constructor
  · intro hp
    obtain ⟨t, ht, hti⟩ := (separable_iff_least_cut_expression p hn).1 hp
    refine ⟨t, ⟨ht, hti⟩, fun u hu => ?_⟩
    exact eq_of_heq (least_cut_expression_heq u t rfl (heq_of_eq (hu.1.trans ht.symm)) hu.2 hti)
  · rintro ⟨t, ⟨rfl, _⟩, _⟩
    exact t.separable

noncomputable def leastCutEquiv {n : ℕ} (hn : 0 < n) :
    {t : SignedBinaryTree n // t.leftIndecomposable} ≃
      {p : Perm (Fin n) // Separable p} :=
  ofBijective (fun t => ⟨t.1.toPerm, t.1.separable⟩) (by
    constructor
    · intro t u h
      have he := congrArg (fun p : {p : Perm (Fin n) // Separable p} => p.val) h
      exact Subtype.ext (eq_of_heq (least_cut_expression_heq t.1 u.1 rfl (heq_of_eq he) t.2 u.2))
    · intro p
      obtain ⟨t, he, hi⟩ := (separable_iff_least_cut_expression p.1 hn).1 p.2
      exact ⟨⟨t, hi⟩, Subtype.ext he⟩)

theorem sepCount_pos (n : ℕ) : 0 < sepCount n := by
  let : Nonempty {π : Perm (Fin n) // Separable π} := ⟨1, sep_one n⟩
  exact Nat.card_pos

theorem q_mem_unit (n : ℕ) (d : ℤ) : q n d ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · exact div_nonneg (cast_nonneg _) (cast_nonneg _)
  · apply (div_le_one (by exact_mod_cast sepCount_pos n)).mpr
    exact_mod_cast Nat.card_le_card_of_injective
      (fun p : {π : Perm (Fin n) // Separable π ∧ miss π d} =>
        (⟨p.1, p.2.1⟩ : {π : Perm (Fin n) // Separable π}))
      (fun a b h => Subtype.ext (congrArg (fun p : {π : Perm (Fin n) // Separable π} =>
        p.val) h))

private noncomputable def partitionRoot {n : ℕ} (hn : 2 ≤ n) (P : Perm (Fin n) → Prop)
    (hP : ∀ p, P p → Separable p) : {p // P p} ≃
      {p // P p ∧ DirectCut p} ⊕ {p // P p ∧ SkewCut p} := by
  classical
  refine ⟨fun p => if h : DirectCut p.1 then .inl ⟨p.1, p.2, h⟩ else
    .inr ⟨p.1, p.2, (separable_has_cut (hP p.1 p.2) hn).resolve_left h⟩,
    fun q => match q with
      | .inl p => ⟨p.1, p.2.1⟩
      | .inr p => ⟨p.1, p.2.1⟩,
    ?_, ?_⟩
  · intro p
    dsimp
    by_cases hd : DirectCut p.1 <;> simp [hd]
  · rintro (⟨p, hp, hd⟩ | ⟨p, hp, hs⟩)
    · simp only [hd, dite_true]
    · have hd : ¬ DirectCut p := fun h => cuts_disjoint p h hs
      simp only [hd, dite_false]

noncomputable def directQ (n : ℕ) (d : ℤ) : ℝ :=
  (card {p : Perm (Fin n) // (Separable p ∧ miss p d) ∧ DirectCut p} : ℝ) /
    (card {p : Perm (Fin n) // Separable p ∧ DirectCut p} : ℝ)

noncomputable def skewQ (n : ℕ) (d : ℤ) : ℝ :=
  (card {p : Perm (Fin n) // (Separable p ∧ miss p d) ∧ SkewCut p} : ℝ) /
    (card {p : Perm (Fin n) // Separable p ∧ SkewCut p} : ℝ)

theorem signed_average {n : ℕ} (hn : 2 ≤ n) (d : ℤ) :
    q n d = (directQ n d + skewQ n d) / 2 := by
  have all := card_congr (partitionRoot hn Separable (fun _ h => h))
  have missing := card_congr (partitionRoot hn (fun p => Separable p ∧ miss p d) (fun _ h => h.1))
  rw [Nat.card_sum] at all missing
  change sepCount n = _ at all
  change missCount n d = _ at missing
  have eq := card_root_sign_eq n
  have some : 0 < card {p : Perm (Fin n) // Separable p ∧ DirectCut p} := by
    have pos := sepCount_pos n
    omega
  unfold q directQ skewQ
  rw [all, missing, ← eq]
  push_cast
  have hn0 : (card {p : Perm (Fin n) // Separable p ∧ DirectCut p} : ℝ) ≠ 0 := by
    exact_mod_cast some.ne'
  field_simp
  ring

theorem cowanConstant_pos : 0 < cowanConstant := by
  have hr : 4 < 3 * Real.sqrt 2 := by
    nlinarith [sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), sqrt_nonneg 2]
  exact one_div_pos.mpr (mul_pos pi_pos (sub_pos.mpr hr))

theorem log_nat_atTop : Tendsto (fun n : ℕ => log n) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

end SeparableSource

end Item38_SeparableSource

section Item38_SchroederChildren

namespace SeparableSource.SchroederChildren

abbrev PackedTree := Sigma SignedBinaryTree

def rootKind : {n : ℕ} → SignedBinaryTree n → Option Bool
  | _, .leaf => none
  | _, .direct _ _ => some true
  | _, .skew _ _ => some false

def glue (positive : Bool) (left right : PackedTree) : PackedTree :=
  if positive then ⟨_, .direct left.2 right.2⟩ else ⟨_, .skew left.2 right.2⟩

def childrenFor : Bool → {n : ℕ} → SignedBinaryTree n → List PackedTree
  | true, _, .direct a b => ⟨_, a⟩ :: childrenFor true b
  | false, _, .skew a b => ⟨_, a⟩ :: childrenFor false b
  | _, n, t => [⟨n, t⟩]

def fuseRight (positive : Bool) : List PackedTree → Option PackedTree
  | [] => none
  | a :: as => some ((fuseRight positive as).elim a (glue positive a))

theorem fuse_childrenFor {n : ℕ} (positive : Bool) (t : SignedBinaryTree n) :
    fuseRight positive (childrenFor positive t) = some ⟨n, t⟩ := by
  induction t <;> cases positive <;> simp [childrenFor, fuseRight, glue, *]

theorem childrenFor_size {n : ℕ} (positive : Bool) (t : SignedBinaryTree n) :
    ((childrenFor positive t).map Sigma.fst).sum = n := by
  induction t <;> cases positive <;> simp [childrenFor, *]

theorem childrenFor_length_pos {n : ℕ} (positive : Bool) (t : SignedBinaryTree n) :
    0 < (childrenFor positive t).length := by
  cases t <;> cases positive <;> simp [childrenFor]

theorem childrenFor_root_arity {n : ℕ} (positive : Bool) (t : SignedBinaryTree n)
    (h : rootKind t = some positive) : 2 ≤ (childrenFor positive t).length := by
  cases t with
  | leaf => cases h
  | direct a b =>
    cases positive with
    | false => cases h
    | true =>
      have hb := childrenFor_length_pos true b
      change 2 ≤ (childrenFor true b).length + 1
      omega
  | skew a b =>
    cases positive with
    | false =>
      have hb := childrenFor_length_pos false b
      change 2 ≤ (childrenFor false b).length + 1
      omega
    | true => cases h

private theorem direct_node_cut {m n : ℕ} (a : SignedBinaryTree m) (b : SignedBinaryTree n) :
    DirectCut (SignedBinaryTree.direct a b).toPerm := by
  have hm := a.size_pos
  have hn := b.size_pos
  have hv : ascendingAt a.toPerm m := fun _ j _ hj => False.elim ((not_le_of_gt j.isLt) hj)
  exact ⟨m, hm, by omega, (directSum_cut_in_left le_rfl a.toPerm b.toPerm).2 hv⟩

private theorem skew_node_cut {m n : ℕ} (a : SignedBinaryTree m) (b : SignedBinaryTree n) :
    SkewCut (SignedBinaryTree.skew a b).toPerm := by
  have hm := a.size_pos
  have hn := b.size_pos
  have hv : ascendingAt (complement a.toPerm) m := fun _ j _ hj =>
    False.elim ((not_le_of_gt j.isLt) hj)
  apply (directCut_complement _).1
  have hc := (directSum_cut_in_left le_rfl (complement a.toPerm) (complement b.toPerm)).2 hv
  change DirectCut (complement (skewSum a.toPerm b.toPerm))
  simpa only [skewSum, complement_complement] using
    (show DirectCut (directSum (complement a.toPerm) (complement b.toPerm)) from ⟨m, hm, by omega, hc⟩)

theorem directCut_iff_rootKind {n : ℕ} (t : SignedBinaryTree n) :
    DirectCut t.toPerm ↔ rootKind t = some true := by
  cases t with
  | leaf =>
    constructor
    · rintro ⟨k, hk₀, hk₁, _⟩
      omega
    · intro h
      cases h
  | direct a b => exact ⟨fun _ => rfl, fun _ => direct_node_cut a b⟩
  | skew a b => exact ⟨fun h => False.elim (cuts_disjoint _ h (skew_node_cut a b)), fun h => by cases h⟩

theorem skewCut_iff_rootKind {n : ℕ} (t : SignedBinaryTree n) :
    SkewCut t.toPerm ↔ rootKind t = some false := by
  cases t with
  | leaf =>
    constructor
    · rintro ⟨k, hk₀, hk₁, _⟩
      omega
    · intro h
      cases h
  | direct a b => exact ⟨fun h => False.elim (cuts_disjoint _ (direct_node_cut a b) h), fun h => by cases h⟩
  | skew a b => exact ⟨fun _ => rfl, fun _ => skew_node_cut a b⟩

theorem childrenFor_alternate {n : ℕ} (positive : Bool) (t : SignedBinaryTree n)
    (ht : t.leftIndecomposable) (a : PackedTree) (ha : a ∈ childrenFor positive t) :
    a.2.leftIndecomposable ∧ rootKind a.2 ≠ some positive := by
  induction t generalizing positive with
  | leaf =>
    cases positive <;> simp only [childrenFor, List.mem_singleton] at ha <;>
      subst a <;> exact ⟨ht, by decide⟩
  | direct l r _ ihr =>
    cases positive with
    | false =>
      simp only [childrenFor, List.mem_singleton] at ha
      subst a
      exact ⟨ht, fun e => by cases e⟩
    | true =>
      rcases List.mem_cons.mp ha with rfl | h
      · exact ⟨ht.2.1, fun e => ht.1 ((directCut_iff_rootKind _).2 e)⟩
      · exact ihr true ht.2.2 h
  | skew l r _ ihr =>
    cases positive with
    | false =>
      rcases List.mem_cons.mp ha with rfl | h
      · exact ⟨ht.2.1, fun e => ht.1 ((skewCut_iff_rootKind _).2 e)⟩
      · exact ihr false ht.2.2 h
    | true =>
      simp only [childrenFor, List.mem_singleton] at ha
      subst a
      exact ⟨ht, fun e => by cases e⟩

private theorem childrenFor_singleton {n : ℕ} (positive : Bool) (t : SignedBinaryTree n)
    (ht : rootKind t ≠ some positive) : childrenFor positive t = [⟨n, t⟩] := by
  cases t <;> cases positive <;> simp [childrenFor, rootKind] at ht ⊢

private theorem none_iff_empty (positive : Bool) (ts : List PackedTree) :
    fuseRight positive ts = none ↔ ts = [] := by
  cases ts <;> simp [fuseRight]

private theorem glue_alternating (positive : Bool) (a b : PackedTree)
    (ha : a.2.leftIndecomposable ∧ rootKind a.2 ≠ some positive)
    (hb : b.2.leftIndecomposable) : (glue positive a b).2.leftIndecomposable := by
  cases positive
  · exact ⟨fun h => ha.2 ((skewCut_iff_rootKind _).1 h), ha.1, hb⟩
  · exact ⟨fun h => ha.2 ((directCut_iff_rootKind _).1 h), ha.1, hb⟩

private theorem glue_size (positive : Bool) (a b : PackedTree) :
    (glue positive a b).1 = a.1 + b.1 := by
  cases positive <;> rfl

private theorem childrenFor_glue (positive : Bool) (a b : PackedTree) :
    childrenFor positive (glue positive a b).2 = a :: childrenFor positive b.2 := by
  cases positive <;> rfl

theorem fuseRight_properties (positive : Bool) (ts : List PackedTree)
    (h : ∀ a ∈ ts, a.2.leftIndecomposable ∧ rootKind a.2 ≠ some positive)
    {t : PackedTree} (hf : fuseRight positive ts = some t) :
    t.2.leftIndecomposable ∧ t.1 = (ts.map Sigma.fst).sum ∧ childrenFor positive t.2 = ts := by
  induction ts generalizing t with
  | nil => simp [fuseRight] at hf
  | cons a as ih =>
    have ha := h a (by simp)
    have hs (b : PackedTree) (hb : b ∈ as) := h b (List.mem_cons_of_mem _ hb)
    cases he : fuseRight positive as with
    | none =>
      have empty := (none_iff_empty positive as).1 he
      subst as
      simp [fuseRight] at hf
      subst t
      exact ⟨ha.1, by simp, childrenFor_singleton positive a.2 ha.2⟩
    | some b =>
      obtain ⟨hb, hsize, hlist⟩ := ih hs he
      simp [fuseRight, he] at hf
      subst t
      refine ⟨glue_alternating positive a b ha hb, ?_, ?_⟩
      · rw [glue_size, hsize, List.map_cons, List.sum_cons]
      · rw [childrenFor_glue, hlist]

theorem fuseRight_root (positive : Bool) (ts : List PackedTree) (hlen : 2 ≤ ts.length)
    {t : PackedTree} (hf : fuseRight positive ts = some t) : rootKind t.2 = some positive := by
  cases ts with
  | nil => simp at hlen
  | cons a as =>
    cases he : fuseRight positive as with
    | none =>
      have empty := (none_iff_empty positive as).1 he
      subst as
      simp at hlen
    | some b =>
      simp [fuseRight, he] at hf
      subst t
      cases positive <;> rfl

structure NodeData (positive : Bool) where
  children : List PackedTree
  arity : 2 ≤ children.length
  alternating : ∀ a ∈ children, a.2.leftIndecomposable ∧ rootKind a.2 ≠ some positive

theorem NodeData.ext {positive : Bool}
    {a b : NodeData positive} (h : a.children = b.children) : a = b := by
  cases a
  cases b
  simp_all

abbrev CanonicalRoot (positive : Bool) :=
  {t : PackedTree // t.2.leftIndecomposable ∧ rootKind t.2 = some positive}

def toNodeData (positive : Bool) (t : CanonicalRoot positive) : NodeData positive where
  children := childrenFor positive t.1.2
  arity := childrenFor_root_arity positive t.1.2 t.2.2
  alternating := childrenFor_alternate positive t.1.2 t.2.1

private theorem fuseNode_exists (positive : Bool) (node : NodeData positive) :
    ∃ t, fuseRight positive node.children = some t := by
  cases hs : fuseRight positive node.children with
  | none =>
    have e := (none_iff_empty positive node.children).1 hs
    have ha := node.arity
    simp [e] at ha
  | some t => exact ⟨t, rfl⟩

noncomputable def ofNodeData (positive : Bool) (node : NodeData positive) : CanonicalRoot positive :=
  let t := Classical.choose (fuseNode_exists positive node)
  let h := Classical.choose_spec (fuseNode_exists positive node)
  ⟨t, (fuseRight_properties positive node.children node.alternating h).1,
    fuseRight_root positive node.children node.arity h⟩

theorem fuse_ofNodeData (positive : Bool) (node : NodeData positive) :
    fuseRight positive node.children = some (ofNodeData positive node).1 :=
  Classical.choose_spec (fuseNode_exists positive node)

noncomputable def nodeEquiv (positive : Bool) : CanonicalRoot positive ≃ NodeData positive where
  toFun := toNodeData positive
  invFun := ofNodeData positive
  left_inv t := by
    apply Subtype.ext
    have h := fuse_ofNodeData positive (toNodeData positive t)
    change fuseRight positive (childrenFor positive t.1.2) = some _ at h
    rw [fuse_childrenFor] at h
    exact (Option.some.inj h).symm
  right_inv node := by
    apply NodeData.ext
    exact (fuseRight_properties positive node.children node.alternating
      (fuse_ofNodeData positive node)).2.2

theorem nodeEquiv_size (positive : Bool) (t : CanonicalRoot positive) :
    (((nodeEquiv positive t).children).map Sigma.fst).sum = t.1.1 :=
  childrenFor_size positive t.1.2

private theorem member_size_le (ts : List PackedTree) (a : PackedTree) (ha : a ∈ ts) :
    a.1 ≤ (ts.map Sigma.fst).sum := by
  induction ts with
  | nil => simp at ha
  | cons b bs ih =>
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp ha with rfl | h
    · omega
    · have := ih h
      omega

theorem NodeData.child_size_lt {positive : Bool} (node : NodeData positive)
    (a : PackedTree) (ha : a ∈ node.children) : a.1 < (node.children.map Sigma.fst).sum := by
  have ha2 := node.arity
  cases h : node.children with
  | nil => simp [h] at ha2
  | cons b bs =>
    cases bs with
    | nil => simp [h] at ha2
    | cons c cs =>
      rw [List.map_cons, List.sum_cons]
      rw [h] at ha
      rcases List.mem_cons.mp ha with rfl | hr
      · rw [List.map_cons, List.sum_cons]
        have := c.2.size_pos
        omega
      · have := b.2.size_pos
        have := member_size_le (c :: cs) a hr
        omega

structure RootRecord (positive : Bool) where
  before : List PackedTree
  after : List PackedTree
  hasSide : before ≠ [] ∨ after ≠ []
  alternating : ∀ a ∈ before ++ after, a.2.leftIndecomposable ∧ rootKind a.2 ≠ some positive

def RootRecord.sideSize {positive : Bool} (record : RootRecord positive) : ℕ :=
  (record.before.map Sigma.fst).sum + (record.after.map Sigma.fst).sum

def RootRecord.fillNode {positive : Bool} (record : RootRecord positive) (t : PackedTree)
    (ht : t.2.leftIndecomposable ∧ rootKind t.2 ≠ some positive) : NodeData positive where
  children := record.before ++ t :: record.after
  arity := by
    rw [List.length_append, List.length_cons]
    obtain h | h := record.hasSide
    · have hn := List.length_pos_iff.mpr h
      omega
    · have hn := List.length_pos_iff.mpr h
      omega
  alternating := by
    intro a ha
    simp only [List.mem_append, List.mem_cons] at ha
    rcases ha with h | rfl | h
    · exact record.alternating a (List.mem_append_left _ h)
    · exact ht
    · exact record.alternating a (List.mem_append_right _ h)

noncomputable def RootRecord.fill {positive : Bool} (record : RootRecord positive) (t : PackedTree)
    (ht : t.2.leftIndecomposable ∧ rootKind t.2 ≠ some positive) : CanonicalRoot positive :=
  (nodeEquiv positive).symm (record.fillNode t ht)

theorem RootRecord.fill_children {positive : Bool} (record : RootRecord positive) (t : PackedTree)
    (ht : t.2.leftIndecomposable ∧ rootKind t.2 ≠ some positive) :
    childrenFor positive (record.fill t ht).1.2 = record.before ++ t :: record.after := by
  exact congrArg NodeData.children ((nodeEquiv positive).apply_symm_apply (record.fillNode t ht))

theorem RootRecord.fill_size {positive : Bool} (record : RootRecord positive) (t : PackedTree)
    (ht : t.2.leftIndecomposable ∧ rootKind t.2 ≠ some positive) :
    (record.fill t ht).1.1 = t.1 + record.sideSize := by
  rw [← childrenFor_size positive (record.fill t ht).1.2, record.fill_children t ht, RootRecord.sideSize,
    List.map_append, List.sum_append, List.map_cons, List.sum_cons]
  omega

theorem RootRecord.side_child_smaller {positive : Bool} (record : RootRecord positive)
    {t : PackedTree} (hbig : record.sideSize < t.1) {a : PackedTree}
    (ha : a ∈ record.before ++ record.after) : a.1 < t.1 := by
  have hle := member_size_le (record.before ++ record.after) a ha
  rw [List.map_append, List.sum_append] at hle
  exact (show a.1 ≤ record.sideSize from hle).trans_lt hbig

theorem RootRecord.fill_injective {positive : Bool} (record : RootRecord positive)
    {a b : PackedTree} {ha : a.2.leftIndecomposable ∧ rootKind a.2 ≠ some positive}
    {hb : b.2.leftIndecomposable ∧ rootKind b.2 ≠ some positive}
    (h : record.fill a ha = record.fill b hb) : a = b := by
  have he := congrArg (fun t : CanonicalRoot positive => childrenFor positive t.1.2) h
  rw [record.fill_children a ha, record.fill_children b hb] at he
  exact (List.cons.inj (List.append_cancel_left he)).1

def Fits (positive : Bool) (t : PackedTree) : Prop :=
  t.2.leftIndecomposable ∧ (rootKind t.2 = some positive ∨ rootKind t.2 = none)

abbrev FittingTree (positive : Bool) := {t : PackedTree // Fits positive t}

private theorem Fits.as_child {positive : Bool} {t : PackedTree} (h : Fits (!positive) t) :
    t.2.leftIndecomposable ∧ rootKind t.2 ≠ some positive := by
  refine ⟨h.1, ?_⟩
  obtain e | e := h.2 <;> rw [e] <;> cases positive <;> decide

inductive SpineRecord : Bool → Type where
  | stop (positive : Bool) : SpineRecord positive
  | step {positive : Bool} : RootRecord positive → SpineRecord (!positive) → SpineRecord positive

def SpineRecord.bottomSign : {positive : Bool} → SpineRecord positive → Bool
  | _, .stop positive => positive
  | _, .step _ tail => tail.bottomSign

def SpineRecord.sideSize : {positive : Bool} → SpineRecord positive → ℕ
  | _, .stop _ => 0
  | _, .step root tail => root.sideSize + tail.sideSize

noncomputable def SpineRecord.fill : {positive : Bool} → (record : SpineRecord positive) →
    FittingTree record.bottomSign → FittingTree positive
  | _, .stop _, t => t
  | _, .step root tail, t =>
    let next := tail.fill t
    let filled := root.fill next.1 next.2.as_child
    ⟨filled.1, filled.2.1, Or.inl filled.2.2⟩

theorem SpineRecord.fill_size {positive : Bool} (record : SpineRecord positive)
    (t : FittingTree record.bottomSign) : (record.fill t).1.1 = t.1.1 + record.sideSize := by
  induction record with
  | stop p => simp [SpineRecord.fill, SpineRecord.sideSize]
  | step root tail ih =>
    change FittingTree tail.bottomSign at t
    change (root.fill (tail.fill t).1 (tail.fill t).2.as_child).1.1 = _
    rw [root.fill_size, ih t, SpineRecord.sideSize]
    omega

theorem SpineRecord.fill_injective {positive : Bool} (record : SpineRecord positive) :
    Injective record.fill := by
  induction record with
  | stop p => exact fun _ _ h => h
  | step root tail ih =>
    intro a b h
    apply ih
    apply Subtype.ext
    apply root.fill_injective
    exact Subtype.ext (congrArg (fun t : FittingTree _ => t.val) h)

def SpineRecord.followsLargest : {positive : Bool} → (record : SpineRecord positive) →
    FittingTree record.bottomSign → Prop
  | _, .stop _, _ => True
  | _, .step root tail, t =>
    (∀ a ∈ root.before ++ root.after, a.1 < (tail.fill t).1.1) ∧ tail.followsLargest t

theorem SpineRecord.followsLargest_of_sideSize_lt {positive : Bool} (record : SpineRecord positive)
    (t : FittingTree record.bottomSign) (h : record.sideSize < t.1.1) : record.followsLargest t := by
  induction record with
  | stop p => trivial
  | step root tail ih =>
    change FittingTree tail.bottomSign at t
    change root.sideSize + tail.sideSize < t.1.1 at h
    change (∀ a ∈ root.before ++ root.after, a.1 < (tail.fill t).1.1) ∧ tail.followsLargest t
    refine ⟨fun a ha => root.side_child_smaller ?_ ha, ih t (by omega)⟩
    rw [tail.fill_size]
    omega

private def fixedSizeEquiv (positive : Bool) (n : ℕ) :
    {u : FittingTree positive // u.1.1 = n} ≃
      {t : SignedBinaryTree n // Fits positive ⟨n, t⟩} where
  toFun u := by
    obtain ⟨⟨⟨k, t⟩, ht⟩, e⟩ := u
    change k = n at e
    subst k
    exact ⟨t, ht⟩
  invFun t := ⟨⟨⟨n, t.1⟩, t.2⟩, rfl⟩
  left_inv u := by
    obtain ⟨⟨⟨k, t⟩, ht⟩, e⟩ := u
    change k = n at e
    subst k
    rfl
  right_inv _ := rfl

def signCut {n : ℕ} (positive : Bool) (p : Perm (Fin n)) : Prop :=
  if positive then DirectCut p else SkewCut p

private theorem fits_iff_signCut {n : ℕ} (hn : 2 ≤ n) (positive : Bool) (t : SignedBinaryTree n) :
    Fits positive ⟨n, t⟩ ↔ t.leftIndecomposable ∧ signCut positive t.toPerm := by
  have hnone : rootKind t ≠ none := by
    cases t with
    | leaf => omega
    | direct a b => exact fun h => by cases h
    | skew a b => exact fun h => by cases h
  cases positive <;> simp [Fits, signCut, hnone, directCut_iff_rootKind, skewCut_iff_rootKind]

noncomputable def fittingPermEquiv {n : ℕ} (hn : 2 ≤ n) (positive : Bool) :
    {u : FittingTree positive // u.1.1 = n} ≃
      {p : Perm (Fin n) // Separable p ∧ signCut positive p} :=
  (fixedSizeEquiv positive n).trans (ofBijective
    (fun t => ⟨t.1.toPerm, t.1.separable, ((fits_iff_signCut hn positive t.1).1 t.2).2⟩) (by
      constructor
      · intro t u hu
        apply Subtype.ext
        obtain ⟨p, hp, huq⟩ := (separable_iff_unique_least_cut_expression t.1.toPerm (by omega)).1 t.1.separable
        have he := congrArg (fun x : {p : Perm (Fin n) // Separable p ∧ signCut positive p} => x.val) hu
        exact (huq t.1 ⟨rfl, t.2.1⟩).trans (huq u.1 ⟨he.symm, u.2.1⟩).symm
      · intro p
        obtain ⟨t, he, hI⟩ := (separable_iff_least_cut_expression p.1 (by omega)).1 p.2.1
        refine ⟨⟨t, (fits_iff_signCut hn positive t).2 ⟨hI, he.symm ▸ p.2.2⟩⟩, ?_⟩
        exact Subtype.ext he))

def missesChildren (positive : Bool) : ℕ → List PackedTree → ℤ → Prop
  | _, [], _ => True
  | left, a :: after, d =>
    miss a.2.toPerm (if positive then d else d - ((after.map Sigma.fst).sum : ℤ) + left) ∧
      missesChildren positive (left + a.1) after d

theorem fuseRight_miss_iff (positive : Bool) (ts : List PackedTree)
    (h : ∀ a ∈ ts, a.2.leftIndecomposable ∧ rootKind a.2 ≠ some positive)
    {t : PackedTree} (hf : fuseRight positive ts = some t) (left : ℕ) (d : ℤ) :
    miss t.2.toPerm (if positive then d else d + left) ↔ missesChildren positive left ts d := by
  induction ts generalizing t left with
  | nil => simp [fuseRight] at hf
  | cons a as ih =>
    have hs (b : PackedTree) (hb : b ∈ as) := h b (List.mem_cons_of_mem _ hb)
    cases he : fuseRight positive as with
    | none =>
      have empty := (none_iff_empty positive as).1 he
      subst as
      simp [fuseRight] at hf
      subst t
      simp [missesChildren]
    | some b =>
      have hsize := (fuseRight_properties positive as hs he).2.1
      simp [fuseRight, he] at hf
      subst t
      cases positive with
      | false =>
        change miss (skewSum a.2.toPerm b.2.toPerm) (d + left) ↔
          miss a.2.toPerm (d - ((as.map Sigma.fst).sum : ℤ) + left) ∧
            missesChildren false (left + a.1) as d
        rw [miss_skewSum_iff]
        have hhead : d + (left : ℤ) - b.1 = d - ((as.map Sigma.fst).sum : ℤ) + left := by
          rw [hsize]
          ring
        have htail : d + (left : ℤ) + a.1 = d + (↑(left + a.1) : ℤ) := by
          rw [cast_add, add_assoc]
        rw [hhead, htail]
        exact and_congr_right (fun _ => ih hs he (left + a.1))
      | true =>
        change miss (directSum a.2.toPerm b.2.toPerm) d ↔
          miss a.2.toPerm d ∧ missesChildren true (left + a.1) as d
        rw [miss_directSum_iff]
        exact and_congr_right (fun _ => ih hs he (left + a.1))

theorem RootRecord.fill_miss_iff {positive : Bool} (record : RootRecord positive) (t : PackedTree)
    (ht : t.2.leftIndecomposable ∧ rootKind t.2 ≠ some positive) (d : ℤ) :
    miss (record.fill t ht).1.2.toPerm d ↔
      missesChildren positive 0 (record.before ++ t :: record.after) d := by
  have hf := fuse_ofNodeData positive (record.fillNode t ht)
  have ha := (record.fillNode t ht).alternating
  change miss (ofNodeData positive (record.fillNode t ht)).1.2.toPerm d ↔
    missesChildren positive 0 (record.fillNode t ht).children d
  simpa only [Nat.cast_zero, add_zero, ite_self] using fuseRight_miss_iff positive _ ha hf 0 d

theorem missesChildren_direct_iff (left : ℕ) (ts : List PackedTree) (d : ℤ) :
    missesChildren true left ts d ↔ ∀ a ∈ ts, miss a.2.toPerm d := by
  induction ts generalizing left with
  | nil => simp [missesChildren]
  | cons a as ih =>
    simp only [missesChildren, if_true, ih, List.mem_cons]
    constructor
    · rintro ⟨ha, hs⟩ b (rfl | hb)
      · exact ha
      · exact hs b hb
    · intro h
      exact ⟨h a (Or.inl rfl), fun b hb => h b (Or.inr hb)⟩

end SeparableSource.SchroederChildren

end Item38_SchroederChildren

section Item38_SchroederTreeCount

noncomputable section

namespace SeparableSource.SchroederChildren

open Finset

private abbrev AllTree := {t : PackedTree // t.2.leftIndecomposable}
private abbrev AllSize (n : ℕ) := {t : AllTree // t.1.1 = n}
private abbrev FitSize (s : Bool) (n : ℕ) := {t : FittingTree s // t.1.1 = n}

private theorem none_size {t : PackedTree} (h : rootKind t.2 = none) : t.1 = 1 := by
  obtain ⟨n, t⟩ := t
  cases t <;> simp_all [rootKind]

private theorem fit_root {s : Bool} {n : ℕ} (hn : 2 ≤ n) (t : FitSize s n) :
    rootKind t.1.1.2 = some s :=
  t.1.2.2.resolve_right fun h => by have := none_size h; have := t.2; omega

private theorem child_fits_iff (s : Bool) (t : PackedTree) :
    Fits (!s) t ↔ t.2.leftIndecomposable ∧ rootKind t.2 ≠ some s := by
  cases s <;> cases h : rootKind t.2 with
  | none => simp [Fits, h]
  | some b => cases b <;> simp [Fits, h]

private def rootParts (s : Bool) (t : CanonicalRoot s) : FittingTree (!s) × AllTree := by
  obtain ⟨⟨n, t⟩, h⟩ := t
  have ht := h.1
  have hs := h.2
  cases s with
  | false =>
    cases t with
    | leaf => cases hs
    | direct _ _ => cases hs
    | @skew m n a b =>
      exact ⟨⟨⟨m, a⟩, (child_fits_iff false _).2
        ⟨ht.2.1, fun h => ht.1 ((skewCut_iff_rootKind a).2 h)⟩⟩, ⟨⟨n, b⟩, ht.2.2⟩⟩
  | true =>
    cases t with
    | leaf => cases hs
    | @direct m n a b =>
      exact ⟨⟨⟨m, a⟩, (child_fits_iff true _).2
        ⟨ht.2.1, fun h => ht.1 ((directCut_iff_rootKind a).2 h)⟩⟩, ⟨⟨n, b⟩, ht.2.2⟩⟩
    | skew _ _ => cases hs

private def joinRoot (s : Bool) (p : FittingTree (!s) × AllTree) : CanonicalRoot s := by
  have h := (child_fits_iff s p.1.1).1 p.1.2
  refine ⟨glue s p.1.1 p.2.1, ?_, ?_⟩
  · cases s
    · exact ⟨fun hc => h.2 ((skewCut_iff_rootKind _).1 hc), h.1, p.2.2⟩
    · exact ⟨fun hc => h.2 ((directCut_iff_rootKind _).1 hc), h.1, p.2.2⟩
  · cases s <;> rfl

private def rootPartsEquiv (s : Bool) : CanonicalRoot s ≃ FittingTree (!s) × AllTree where
  toFun := rootParts s
  invFun := joinRoot s
  left_inv := by
    rintro ⟨⟨n, t⟩, ht, hs⟩
    cases s <;> cases t <;> first | rfl | cases hs
  right_inv := by
    rintro ⟨⟨⟨m, a⟩, ha⟩, ⟨⟨n, b⟩, hb⟩⟩
    cases s <;> rfl

private theorem joinRoot_size (s : Bool) (p : FittingTree (!s) × AllTree) :
    (joinRoot s p).1.1 = p.1.1.1 + p.2.1.1 := by
  cases s <;> rfl

private def fittingRootEquiv (s : Bool) {n : ℕ} (hn : 2 ≤ n) :
    FitSize s n ≃ {t : CanonicalRoot s // t.1.1 = n} where
  toFun t := ⟨⟨t.1.1, t.1.2.1, fit_root hn t⟩, t.2⟩
  invFun t := ⟨⟨t.1.1, t.1.2.1, Or.inl t.1.2.2⟩, t.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def pairSizesEquiv (s : Bool) (n : ℕ) :
    {p : FittingTree (!s) × AllTree // p.1.1.1 + p.2.1.1 = n + 2} ≃
      Σ k : Fin (n + 1), FitSize (!s) (k.val + 1) × AllSize (n + 1 - k.val) := by
  let e : {p : FittingTree (!s) × AllTree // p.1.1.1 + p.2.1.1 = n + 2} ≃
      Σ k : Fin (n + 1), {p : FittingTree (!s) × AllTree //
        p.1.1.1 = k.val + 1 ∧ p.2.1.1 = n + 1 - k.val} :=
    { toFun := fun p => by
        have ha := p.1.1.1.2.size_pos
        have hb := p.1.2.1.2.size_pos
        have h := p.2
        refine ⟨⟨p.1.1.1.1 - 1, by omega⟩, ⟨p.1, ?_, ?_⟩⟩ <;> dsimp <;> omega
      invFun := fun ⟨k, p⟩ => by
        have hk := k.isLt
        have ha := p.2.1
        have hb := p.2.2
        exact ⟨p.1, by omega⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := by
        rintro ⟨k, p⟩
        apply Sigma.subtype_ext
        · apply Fin.ext
          change p.1.1.1.1 - 1 = k.val
          have := p.2.1
          omega
        · rfl }
  exact e.trans (Equiv.sigmaCongrRight fun k =>
    Equiv.subtypeProdEquivProd
      (p := fun t : FittingTree (!s) => t.1.1 = k.val + 1)
      (q := fun t : AllTree => t.1.1 = n + 1 - k.val))

private def fitSplitEquiv (s : Bool) (n : ℕ) : FitSize s (n + 2) ≃
    Σ k : Fin (n + 1), FitSize (!s) (k.val + 1) × AllSize (n + 1 - k.val) :=
  (fittingRootEquiv s (by omega)).trans
    ((Equiv.subtypeEquiv (rootPartsEquiv s) (fun t => by
      have h := congrArg (fun u : CanonicalRoot s => u.1.1)
        ((rootPartsEquiv s).symm_apply_apply t)
      change (joinRoot s (rootParts s t)).1.1 = t.1.1 at h
      rw [joinRoot_size] at h
      change t.1.1 = n + 2 ↔ (rootParts s t).1.1.1 + (rootParts s t).2.1.1 = n + 2
      rw [h])).trans (pairSizesEquiv s n))

private def allSizedEquiv (n : ℕ) : AllSize n ≃
    {t : SignedBinaryTree n // t.leftIndecomposable} where
  toFun t := by
    obtain ⟨⟨⟨m, t⟩, ht⟩, h⟩ := t
    change m = n at h
    subst m
    exact ⟨t, ht⟩
  invFun t := ⟨⟨⟨n, t.1⟩, t.2⟩, rfl⟩
  left_inv := by
    rintro ⟨⟨⟨m, t⟩, ht⟩, h⟩
    change m = n at h
    subst m
    rfl
  right_inv _ := rfl

private instance (n : ℕ) : Finite (AllSize n) := by
  by_cases hn : 0 < n
  · exact Finite.of_injective _ ((allSizedEquiv n).trans (leastCutEquiv hn)).injective
  · let _ : IsEmpty (AllSize n) := ⟨fun t => hn (t.2 ▸ t.1.1.2.size_pos)⟩
    infer_instance

private instance (s : Bool) (n : ℕ) : Finite (FitSize s n) :=
  Finite.of_injective (fun t : FitSize s n => (⟨⟨t.1.1, t.1.2.1⟩, t.2⟩ : AllSize n))
    (fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun t : AllSize n => t.1.1) h)))

private def allSplitEquiv (n : ℕ) (hn : 2 ≤ n) : AllSize n ≃ FitSize true n ⊕ FitSize false n := by
  classical
  have opposite (t : AllSize n) (h : rootKind t.1.1.2 ≠ some true) :
      rootKind t.1.1.2 = some false := by
    cases e : rootKind t.1.1.2 with
    | none => have := none_size e; have := t.2; omega
    | some b => cases b <;> simp_all
  refine ⟨fun t => if h : rootKind t.1.1.2 = some true then
      .inl ⟨⟨t.1.1, t.1.2, Or.inl h⟩, t.2⟩ else
      .inr ⟨⟨t.1.1, t.1.2, Or.inl (opposite t h)⟩, t.2⟩,
    (fun | .inl t => ⟨⟨t.1.1, t.1.2.1⟩, t.2⟩ | .inr t => ⟨⟨t.1.1, t.1.2.1⟩, t.2⟩), ?_, ?_⟩
  · intro t
    dsimp
    by_cases h : rootKind t.1.1.2 = some true <;> simp only [h, dite_true, dite_false]
  · rintro (t | t)
    · have h := fit_root hn t
      simp only [h, dite_true]
    · have h := fit_root hn t
      have h' : rootKind t.1.1.2 ≠ some true := by rw [h]; decide
      simp only [h', dite_false]

private theorem fit_sign_card (n : ℕ) (hn : 2 ≤ n) :
    card (FitSize true n) = card (FitSize false n) := by
  rw [card_congr (fittingPermEquiv hn true), card_congr (fittingPermEquiv hn false)]
  exact card_root_sign_eq n

private theorem all_card_twice (s : Bool) (n : ℕ) (hn : 2 ≤ n) :
    card (AllSize n) = 2 * card (FitSize s n) := by
  rw [card_congr (allSplitEquiv n hn), Nat.card_sum]
  have h := fit_sign_card n hn
  cases s <;> omega

private theorem fit_card_succ (s : Bool) (n : ℕ) :
    card (FitSize s (n + 2)) = ∑ k : Fin (n + 1),
      card (FitSize (!s) (k.val + 1)) * card (AllSize (n + 1 - k.val)) := by
  rw [card_congr (fitSplitEquiv s n), Nat.card_sigma]
  simp only [Nat.card_prod]

private theorem all_one (t : AllSize 1) : t = ⟨⟨⟨1, .leaf⟩, trivial⟩, rfl⟩ := by
  obtain ⟨⟨⟨n, t⟩, ht⟩, h⟩ := t
  change n = 1 at h
  cases t with
  | leaf => rfl
  | direct a b => have := a.size_pos; have := b.size_pos; omega
  | skew a b => have := a.size_pos; have := b.size_pos; omega

private theorem all_card_one : card (AllSize 1) = 1 := by
  let _ : Subsingleton (AllSize 1) := ⟨fun a b => (all_one a).trans (all_one b).symm⟩
  exact Nat.card_of_subsingleton ⟨⟨⟨1, .leaf⟩, trivial⟩, rfl⟩

private theorem fit_card_one (s : Bool) : card (FitSize s 1) = 1 := by
  have h₀ (t : FitSize s 1) : t = ⟨⟨⟨1, .leaf⟩, trivial, Or.inr rfl⟩, rfl⟩ := by
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun u : AllSize 1 => u.1.1) (all_one ⟨⟨t.1.1, t.1.2.1⟩, t.2⟩)
  let _ : Subsingleton (FitSize s 1) := ⟨fun a b => (h₀ a).trans (h₀ b).symm⟩
  exact Nat.card_of_subsingleton ⟨⟨⟨1, .leaf⟩, trivial, Or.inr rfl⟩, rfl⟩

private theorem all_card_succ (n : ℕ) : card (AllSize (n + 2)) =
    card (AllSize (n + 1)) + ∑ k : Fin (n + 1),
      card (AllSize (k.val + 1)) * card (AllSize (n + 1 - k.val)) := by
  rw [all_card_twice false (n + 2) (by omega), fit_card_succ, Finset.mul_sum]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Fin.val_zero, zero_add, Nat.sub_zero, fit_card_one, all_card_one, one_mul]
  rw [show (∑ k : Fin n, 2 * (card (FitSize (!false) (k.succ.val + 1)) *
      card (AllSize (n + 1 - k.succ.val)))) =
      ∑ k : Fin n, card (AllSize (k.succ.val + 1)) *
        card (AllSize (n + 1 - k.succ.val)) from by
    apply Finset.sum_congr rfl
    intro k _
    rw [← Nat.mul_assoc, ← all_card_twice (!false) _ (by simp)]]
  omega

private theorem all_card_large (n : ℕ) : card (AllSize (n + 1)) = largeSchroder n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simpa using all_card_one
    | succ n =>
      rw [all_card_succ, largeSchroder, ih n (by omega)]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      have hk := k.isLt
      have h : n + 1 - k.val = (n - k.val) + 1 := by omega
      rw [h, ih k.val (by omega), ih (n - k.val) (by omega)]

theorem card_fittingTrees_eq_smallSchroder (s : Bool) {n : ℕ} (hn : 0 < n) :
    card {t : FittingTree s // t.1.1 = n} = smallSchroder n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  by_cases hk : k = 0
  · subst k
    simpa only [Nat.zero_add, Nat.smallSchroder_one] using fit_card_one s
  have h := all_card_twice s (k + 1) (by omega)
  rw [all_card_large, ← Nat.two_mul_smallSchroder_succ hk] at h
  exact Nat.mul_left_cancel (by decide : 0 < 2) h.symm

theorem card_signed_permutations_eq_smallSchroder (s : Bool) {n : ℕ} (hn : 2 ≤ n) :
    card {p : Perm (Fin n) // Separable p ∧ signCut s p} = smallSchroder n :=
  (card_congr (fittingPermEquiv hn s)).symm.trans
    (card_fittingTrees_eq_smallSchroder s (by omega))

end SeparableSource.SchroederChildren

end
end Item38_SchroederTreeCount

section Item38_SchroederLaw

noncomputable section

namespace SchroederLaw

open Finset
open SchroederAtoms (radius criticalMass sideSeries)

private theorem radius_pos : 0 < radius := SeparableSize.radius_bounds.1

private theorem mass_pos : 0 < criticalMass := by
  unfold criticalMass
  nlinarith [sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), sqrt_nonneg 2]

private theorem mass_lt_one : criticalMass < 1 := by
  unfold criticalMass
  have := sqrt_pos.2 (show (0 : ℝ) < 2 by norm_num)
  linarith

private theorem root_factor (q : ℂ) :
    (radius : ℂ) * (1 - q) - q * (1 - 2 * q) = 2 * ((criticalMass : ℂ) - q) ^ 2 := by
  have hl : 4 * (criticalMass : ℂ) = 1 + (radius : ℂ) := by
    unfold criticalMass radius
    push_cast
    ring
  have hq : (radius : ℂ) = 2 * (criticalMass : ℂ) ^ 2 := by
    have h : radius = 2 * criticalMass ^ 2 := by
      unfold radius criticalMass
      nlinarith [sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    exact_mod_cast h
  linear_combination q * hl + hq

private theorem bounded_root_unique {z q w : ℂ}
    (hq : z * (1 - q) = q * (1 - 2 * q))
    (hw : z * (1 - w) = w * (1 - 2 * w))
    (hnq : ‖q‖ ≤ criticalMass) (hnw : ‖w‖ ≤ criticalMass) : q = w := by
  by_contra hne
  have hsum : 2 * (q + w) = 1 + z := by
    have hdiff : (q - w) * (2 * (q + w) - (1 + z)) = 0 := by
      linear_combination hq - hw
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hne))
  have hprod : (1 - q) * (1 - w) = 1 / 2 := by
    linear_combination (q - 1) * hsum / 2 - hq / 2
  have hnorm := congrArg (fun x : ℂ => ‖x‖) hprod
  norm_num [norm_mul, norm_div] at hnorm
  have hs : 0 < 1 - criticalMass := sub_pos.mpr mass_lt_one
  have hs₂ : (1 - criticalMass) * (1 - criticalMass) = 1 / 2 := by
    unfold criticalMass
    nlinarith [sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hlo (u : ℂ) (hu : ‖u‖ ≤ criticalMass) : 1 - criticalMass ≤ ‖1 - u‖ := by
    have h := re_le_norm (1 - u)
    simp only [sub_re, one_re] at h
    linarith [re_le_norm u]
  have hq' : ‖1 - q‖ = 1 - criticalMass := by
    apply le_antisymm _ (hlo q hnq)
    by_contra! h
    have hlt := mul_lt_mul_of_pos_right h hs
    have hle := mul_le_mul_of_nonneg_left (hlo w hnw) (norm_nonneg (1 - q))
    rw [hs₂] at hlt
    rw [hnorm] at hle
    exact (hlt.trans_le hle).false
  have hw' : ‖1 - w‖ = 1 - criticalMass := by
    rw [hq', ← hs₂] at hnorm
    exact mul_left_cancel₀ hs.ne' hnorm
  have he (u : ℂ) (hn : ‖u‖ ≤ criticalMass) (h₁ : ‖1 - u‖ = 1 - criticalMass) :
      u = (criticalMass : ℂ) := by
    have hre := re_le_norm (1 - u)
    simp only [sub_re, one_re, h₁] at hre
    have hre' : u.re = criticalMass := le_antisymm ((re_le_norm u).trans hn) (by linarith)
    have hsq : ‖u‖ ^ 2 ≤ criticalMass ^ 2 := (sq_le_sq₀ (norm_nonneg _) mass_pos.le).mpr hn
    rw [sq_norm, normSq_apply, hre'] at hsq
    have hi : u.im = 0 := by nlinarith [sq_nonneg u.im]
    apply Complex.ext
    · simpa using hre'
    · simpa using hi
  exact hne ((he q hnq hq').trans (he w hnw hw').symm)

def leafCount (n : ℕ) : ℕ := if n = 0 then 0 else smallSchroder n

private def scaled (n : ℕ) : ℝ := (leafCount n : ℝ) * radius ^ n

private theorem scaled_nonneg (n : ℕ) : 0 ≤ scaled n := by
  exact mul_nonneg (cast_nonneg _) (pow_nonneg radius_pos.le _)

private theorem summable_scaled : Summable scaled := by
  rw [← summable_nat_add_iff 2]
  have hs : Summable (fun n : ℕ => (1 / 4 : ℝ) * (n : ℝ) ^ (-3 / 2 : ℝ)) :=
    (Real.summable_nat_rpow.mpr (by norm_num : (-3 / 2 : ℝ) < -1)).mul_left _
  apply ((summable_nat_add_iff 2).mpr hs).of_nonneg_of_le (fun n => scaled_nonneg (n + 2))
  intro j
  let n := j + 2
  have hn : (0 : ℝ) < n := by positivity
  have hm : (n : ℝ) ^ (3 / 2 : ℝ) = (n : ℝ) * Real.sqrt n := by
    calc
      _ = (n : ℝ) ^ (1 + 1 / 2 : ℝ) := by norm_num
      _ = _ := by rw [rpow_add hn, rpow_one, ← sqrt_eq_rpow]
  have he : (n : ℝ) ^ (-3 / 2 : ℝ) = 1 / ((n : ℝ) * Real.sqrt n) := by
    rw [show (-3 / 2 : ℝ) = -(3 / 2) by ring, rpow_neg hn.le, hm, one_div]
  have hB := (SeparableSize.smallSchroder_size_bounds (n := n) (by dsimp [n]; omega)).2
  change (n : ℝ) * Real.sqrt n * ((smallSchroder n : ℝ) * radius ^ n) ≤ 1 / 4 at hB
  change scaled n ≤ (1 / 4 : ℝ) * (n : ℝ) ^ (-3 / 2 : ℝ)
  rw [he, ← div_eq_mul_one_div]
  apply (le_div_iff₀ (by positivity)).mpr
  unfold scaled leafCount
  rw [if_neg (by dsimp [n]; omega)]
  change ((smallSchroder n : ℝ) * radius ^ n) * ((n : ℝ) * Real.sqrt n) ≤ 1 / 4
  simpa only [mul_comm ((smallSchroder n : ℝ) * radius ^ n)] using hB

private def largeCoeff (z : ℂ) (n : ℕ) : ℂ := (largeSchroder n : ℂ) * z ^ n

private theorem scaled_large_summable :
    Summable (fun n : ℕ => (largeSchroder n : ℝ) * radius ^ n) := by
  rw [← summable_nat_add_iff 1]
  have hs := ((summable_nat_add_iff 2).mpr summable_scaled).mul_left (2 / radius)
  refine hs.congr (fun n => ?_)
  have h : (largeSchroder (n + 1) : ℝ) = 2 * (smallSchroder (n + 2) : ℝ) := by
    exact_mod_cast (Nat.two_mul_smallSchroder_succ (n := n + 1) (by omega)).symm
  rw [h]
  unfold scaled leafCount
  rw [if_neg (by omega : n + 2 ≠ 0), show n + 2 = (n + 1) + 1 by omega, pow_succ]
  field_simp [radius_pos.ne']

private theorem large_abs_summable {z : ℂ} (hz : ‖z‖ ≤ radius) :
    Summable (fun n => ‖largeCoeff z n‖) := by
  refine scaled_large_summable.of_nonneg_of_le (fun n => norm_nonneg (largeCoeff z n)) (fun n => ?_)
  rw [largeCoeff, norm_mul, norm_pow, Complex.norm_natCast]
  gcongr

private def largeValue (z : ℂ) : ℂ := ∑' n, largeCoeff z n

private theorem large_second_order {z : ℂ} (hz : ‖z‖ ≤ radius) :
    1 + z * largeValue z + z * largeValue z ^ 2 = largeValue z := by
  have hs := (large_abs_summable hz).of_norm.hasSum
  have hp := hasSum_sum_range_mul_of_summable_norm (large_abs_summable hz) (large_abs_summable hz)
  have hshift := (hs.mul_left z).add (hp.mul_left z)
  have he (n : ℕ) :
      z * largeCoeff z n + z * (∑ k ∈ range (n + 1), largeCoeff z k * largeCoeff z (n - k)) =
        largeCoeff z (n + 1) := by
    have hNat := Nat.largeSchroder_succ n
    rw [← Finset.Iio_add_one_eq_Iic, Nat.Iio_eq_range] at hNat
    have hc : (largeSchroder (n + 1) : ℂ) =
        (largeSchroder n : ℂ) +
          ∑ k ∈ range (n + 1), (largeSchroder k : ℂ) * (largeSchroder (n - k) : ℂ) := by
      exact_mod_cast hNat
    have hm : (∑ k ∈ range (n + 1), largeCoeff z k * largeCoeff z (n - k)) =
        (∑ k ∈ range (n + 1), (largeSchroder k : ℂ) * (largeSchroder (n - k) : ℂ)) *
          z ^ n := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k hk
      unfold largeCoeff
      rw [mul_mul_mul_comm, ← pow_add, Nat.add_sub_of_le (by simpa using hk)]
    rw [hm]
    simp only [largeCoeff, hc, pow_succ]
    ring
  simp_rw [he] at hshift
  have hsum := (hasSum_nat_add_iff 1).mp hshift
  simp only [sum_range_one, largeCoeff, Nat.largeSchroder_zero, cast_one, pow_zero, mul_one] at hsum
  change HasSum (largeCoeff z) (z * largeValue z + z * (largeValue z * largeValue z) + 1) at hsum
  have h : z * largeValue z + z * (largeValue z * largeValue z) + 1 = largeValue z :=
    hsum.unique hs
  linear_combination h

private def smallValue (z : ℂ) : ℂ := z * (largeValue z + 1) / 2

private theorem smallValue_eq {z : ℂ} (hz : ‖z‖ ≤ radius) :
    z * (1 - smallValue z) = smallValue z * (1 - 2 * smallValue z) := by
  unfold smallValue
  linear_combination z / 2 * large_second_order hz

private def smallCoeff (z : ℂ) (n : ℕ) : ℂ := (leafCount n : ℂ) * z ^ n

private theorem small_abs_summable {z : ℂ} (hz : ‖z‖ ≤ radius) :
    Summable (fun n => ‖smallCoeff z n‖) := by
  refine summable_scaled.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
  rw [smallCoeff, norm_mul, norm_pow, Complex.norm_natCast, scaled]
  gcongr

private theorem smallCoeff_tail (z : ℂ) (n : ℕ) :
    smallCoeff z (n + 2) = (z / 2) * largeCoeff z (n + 1) := by
  have h : (largeSchroder (n + 1) : ℂ) = 2 * (smallSchroder (n + 2) : ℂ) := by
    exact_mod_cast (Nat.two_mul_smallSchroder_succ (n := n + 1) (by omega)).symm
  unfold smallCoeff largeCoeff leafCount
  rw [if_neg (by omega : n + 2 ≠ 0), h, show n + 2 = (n + 1) + 1 by omega, pow_succ z (n + 1)]
  ring

private theorem smallValue_hasSum {z : ℂ} (hz : ‖z‖ ≤ radius) :
    HasSum (fun n : ℕ => (leafCount n : ℂ) * z ^ n) (smallValue z) := by
  have hL : Summable (largeCoeff z) := (large_abs_summable hz).of_norm
  have hS : Summable (smallCoeff z) := (small_abs_summable hz).of_norm
  have htail : (∑' n : ℕ, largeCoeff z (n + 1)) = largeValue z - 1 := by
    apply eq_sub_of_add_eq
    have h := hL.sum_add_tsum_nat_add 1
    rw [sum_range_one, show largeCoeff z 0 = 1 by simp [largeCoeff]] at h
    rwa [add_comm] at h
  have hprefix : (∑ i ∈ range 2, smallCoeff z i) = z := by
    rw [show (2 : ℕ) = 1 + 1 by rfl, sum_range_succ, sum_range_one]
    simp [smallCoeff, leafCount]
  have hsum : (∑' n, smallCoeff z n) = smallValue z := calc
    _ = (∑ i ∈ range 2, smallCoeff z i) + ∑' i, smallCoeff z (i + 2) :=
      (hS.sum_add_tsum_nat_add 2).symm
    _ = z + (z / 2) * (largeValue z - 1) := by
      simp_rw [hprefix, smallCoeff_tail, tsum_mul_left, htail]
    _ = _ := by unfold smallValue; ring
  rw [← hsum]
  exact hS.hasSum

private theorem norm_radius : ‖(radius : ℂ)‖ = radius :=
  by rw [norm_real, norm_eq_abs, abs_of_pos radius_pos]

private theorem smallValue_at_radius : smallValue (radius : ℂ) = (criticalMass : ℂ) := by
  have h := smallValue_eq norm_radius.le
  have hsq : 2 * ((criticalMass : ℂ) - smallValue (radius : ℂ)) ^ 2 = 0 := by
    rw [← root_factor, h, sub_self]
  exact (sub_eq_zero.mp ((pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0)).mp
    ((mul_eq_zero.mp hsq).resolve_left (by norm_num)))).symm

theorem size_hasSum {z : ℂ} (hz : ‖z‖ ≤ radius) :
    HasSum (fun n : ℕ => (leafCount n : ℂ) * z ^ n) (sideSeries z) := by
  have hs := smallValue_hasSum hz
  have hsn : Summable (fun n => ‖(leafCount n : ℂ) * z ^ n‖) := small_abs_summable hz
  have hnorm : ‖smallValue z‖ ≤ criticalMass := by
    rw [← hs.tsum_eq]
    refine (norm_tsum_le_tsum_norm hsn).trans ?_
    have hle : ∀ n : ℕ, ‖(leafCount n : ℂ) * z ^ n‖ ≤ scaled n := by
      intro n
      rw [norm_mul, norm_pow, Complex.norm_natCast, scaled]
      gcongr
    refine (hsn.tsum_le_tsum hle summable_scaled).trans_eq ?_
    have hr := (smallValue_hasSum norm_radius.le).tsum_eq
    rw [smallValue_at_radius] at hr
    apply Complex.ofReal_injective
    rw [ofReal_tsum]
    simpa [scaled] using hr
  have he : z * (1 - sideSeries z) = sideSeries z * (1 - 2 * sideSeries z) := by
    have hD : (SchroederAtoms.discriminant z ^ (1 / 2 : ℂ)) ^ (2 : ℕ) =
        SchroederAtoms.discriminant z := by rw [← Complex.cpow_nat_mul]; norm_num
    unfold sideSeries SchroederAtoms.discriminant
    unfold SchroederAtoms.discriminant at hD
    linear_combination hD / 8
  rw [← bounded_root_unique (smallValue_eq hz) he hnorm (SchroederAtoms.sideSeries_norm_le hz)]
  exact hs

def singleMass (n : ℕ) : ℝ := scaled n / criticalMass

theorem singleMass_nonneg (n : ℕ) : 0 ≤ singleMass n :=
  div_nonneg (scaled_nonneg n) mass_pos.le

theorem singleMass_eq_fittingTrees (s : Bool) {n : ℕ} (hn : 0 < n) :
    singleMass n =
      (card {t : SeparableSource.SchroederChildren.FittingTree s // t.1.1 = n} : ℝ) *
        radius ^ n / criticalMass := by
  rw [SeparableSource.SchroederChildren.card_fittingTrees_eq_smallSchroder s hn]
  simp [singleMass, scaled, leafCount, hn.ne']

theorem singleMass_summable : Summable singleMass :=
  summable_scaled.div_const criticalMass

theorem singleMass_characteristic (t : ℝ) :
    HasSum (fun n : ℕ => (singleMass n : ℂ) * SchroederAtoms.mode (n : ℤ) t)
      (SchroederAtoms.characteristic t) := by
  let z := (radius : ℂ) * exp (Complex.I * t)
  have hnorm : ‖z‖ ≤ radius := by
    dsimp [z]
    rw [norm_mul, norm_exp_I_mul_ofReal, mul_one, norm_radius]
  have hs := (size_hasSum hnorm).mul_right (criticalMass : ℂ)⁻¹
  change HasSum _ (sideSeries z / (criticalMass : ℂ))
  rw [div_eq_mul_inv]
  refine hs.congr_fun (fun n => ?_)
  have he : SchroederAtoms.mode (n : ℤ) t = exp (Complex.I * t) ^ n := by
    unfold SchroederAtoms.mode
    rw [← Complex.exp_nat_mul]
    push_cast
    congr 1
    ring
  simp only [singleMass, scaled, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_natCast, he, z, mul_pow]
  ring

theorem singleMass_normalized : HasSum singleMass 1 := by
  have hs : (∑' n, scaled n) = criticalMass := by
    apply Complex.ofReal_injective
    rw [ofReal_tsum]
    simpa [scaled, smallValue_at_radius] using (smallValue_hasSum norm_radius.le).tsum_eq
  have hsum : (∑' n, singleMass n) = 1 := by
    simp_rw [singleMass, div_eq_mul_inv]
    rw [tsum_mul_right, hs, mul_inv_cancel₀ mass_pos.ne']
  rw [← hsum]
  exact singleMass_summable.hasSum

end SchroederLaw

end
end Item38_SchroederLaw

section Item38_SchroederRootLaw

noncomputable section
open scoped ENNReal BigOperators

namespace SeparableSource.SchroederChildren

open SchroederAtoms (radius criticalMass)

abbrev NonemptyListPair (α : Type*) :=
  {p : List α × List α // p ≠ ([], [])}

private theorem item38_SchroederRootLaw_child_fits {s : Bool} {t : PackedTree} :
    Fits (!s) t ↔ t.2.leftIndecomposable ∧ rootKind t.2 ≠ some s := by
  cases s <;> cases h : rootKind t.2 <;> simp [Fits, h]

private def rootPairs {s : Bool} (r : RootRecord s) : NonemptyListPair (FittingTree (!s)) := by
  let before := r.before.attachWith _ (fun t ht => item38_SchroederRootLaw_child_fits.2 (r.alternating t (List.mem_append_left _ ht)))
  let after := r.after.attachWith _ (fun t ht => item38_SchroederRootLaw_child_fits.2 (r.alternating t (List.mem_append_right _ ht)))
  refine ⟨(before, after), ?_⟩
  intro he
  have hb : r.before = [] := List.attachWith_eq_nil_iff.mp (congrArg Prod.fst he)
  have ha : r.after = [] := List.attachWith_eq_nil_iff.mp (congrArg Prod.snd he)
  exact r.hasSide.elim (fun h => h hb) (fun h => h ha)

private def rootOfPairs {s : Bool} (p : NonemptyListPair (FittingTree (!s))) : RootRecord s where
  before := p.1.1.map val
  after := p.1.2.map val
  hasSide := by
    by_contra! he
    exact p.2 (Prod.ext (List.map_eq_nil_iff.mp he.1) (List.map_eq_nil_iff.mp he.2))
  alternating := by
    intro t ht
    rw [← List.map_append] at ht
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp ht
    exact item38_SchroederRootLaw_child_fits.mp u.2

private theorem rootOfPairs_left {s : Bool} (r : RootRecord s) : rootOfPairs (rootPairs r) = r := by
  cases r
  simp [rootOfPairs, rootPairs]

private theorem rootOfPairs_right {s : Bool} (p : NonemptyListPair (FittingTree (!s))) :
    rootPairs (rootOfPairs p) = p := by
  apply Subtype.ext
  refine Prod.ext ?_ ?_
  · apply List.map_injective_iff.mpr val_injective
    simp [rootPairs, rootOfPairs]
  · apply List.map_injective_iff.mpr val_injective
    simp [rootPairs, rootOfPairs]

def rootRecordPairsEquiv (s : Bool) : RootRecord s ≃ NonemptyListPair (FittingTree (!s)) where
  toFun := rootPairs
  invFun := rootOfPairs
  left_inv := rootOfPairs_left
  right_inv := rootOfPairs_right

theorem rootRecordPairsEquiv_sideSize (s : Bool) (r : RootRecord s) :
    let p := rootRecordPairsEquiv s r
    r.sideSize = (p.1.1.map (fun t => t.1.1)).sum + (p.1.2.map (fun t => t.1.1)).sum := by
  simp [rootRecordPairsEquiv, rootPairs, RootRecord.sideSize]

theorem rootRecordPairsEquiv_symm_sideSize (s : Bool) (p : NonemptyListPair (FittingTree (!s))) :
    ((rootRecordPairsEquiv s).symm p).sideSize =
      (p.1.1.map (fun t => t.1.1)).sum + (p.1.2.map (fun t => t.1.1)).sum := by
  simpa using rootRecordPairsEquiv_sideSize s ((rootRecordPairsEquiv s).symm p)

theorem tsum_pair_weight {α β : Type*} (w : α → ℝ≥0∞) (v : β → ℝ≥0∞) :
    (∑' p : α × β, w p.1 * v p.2) = (∑' a, w a) * ∑' b, v b := by
  rw [tsum_prod' (f := fun p => w p.1 * v p.2)]
  simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]

private theorem tsum_tuple_weight {α : Type*} (w : α → ℝ≥0∞) (n : ℕ) :
    (∑' f : Fin n → α, ∏ j, w (f j)) = (∑' a, w a) ^ n := by
  induction n with
  | zero => simp [tsum_fintype]
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => α)).tsum_eq]
    simp_rw [Fin.prod_univ_succ, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
    rw [tsum_pair_weight w (fun (f : Fin n → α) => ∏ j, w (f j)), ih, pow_succ']

theorem tsum_list_weight {α : Type*} (w : α → ℝ≥0∞) :
    (∑' l : List α, (l.map w).prod) = (1 - ∑' a, w a)⁻¹ := by
  rw [← List.equivSigmaTuple.symm.tsum_eq, tsum_sigma']
  refine (tsum_congr fun n => ?_).trans (ENNReal.tsum_geometric _)
  change (∑' f : Fin n → α, (List.map w (List.ofFn f)).prod) = _
  simp_rw [List.map_ofFn, List.prod_ofFn]
  exact tsum_tuple_weight w n

theorem list_pow_sideSize {M α : Type*} [Monoid M] (q : M) (size : α → ℕ) (l : List α) :
    q ^ (l.map size).sum = (l.map (fun a => q ^ size a)).prod := by
  induction l with
  | nil => simp
  | cons a l ih => simp [pow_add, ih]

private theorem norm_radius_nonneg : 0 ≤ radius := SeparableSize.radius_bounds.1.le

private theorem mass_sqrt_square : (1 - criticalMass) ^ 2 = 1 / 2 := by
  unfold criticalMass
  nlinarith [sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

private theorem item38_SchroederRootLaw_mass_pos : 0 < criticalMass := by
  unfold criticalMass
  nlinarith [sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), sqrt_nonneg 2]

theorem tsum_fittingTree_weight_by_size (s : Bool) (n : ℕ) :
    (∑' t : {t : FittingTree s // t.1.1 = n}, (ofReal radius) ^ t.1.1.1) =
      ofReal (SchroederLaw.singleMass n * criticalMass) := by
  by_cases hn : 0 < n
  · let _ : Fintype {t : FittingTree s // t.1.1 = n} := Fintype.ofFinite _
    have hcard : Fintype.card {t : FittingTree s // t.1.1 = n} = smallSchroder n := by
      rw [← Nat.card_eq_fintype_card]
      exact card_fittingTrees_eq_smallSchroder s hn
    simp_rw [show ∀ t : {t : FittingTree s // t.1.1 = n}, t.1.1.1 = n from fun t => t.2]
    rw [tsum_fintype, sum_const, Finset.card_univ, hcard, nsmul_eq_mul,
      SchroederLaw.singleMass_eq_fittingTrees s hn, card_fittingTrees_eq_smallSchroder s hn,
      div_mul_cancel₀ _ item38_SchroederRootLaw_mass_pos.ne', ofReal_mul (cast_nonneg _),
      ENNReal.ofReal_natCast, ofReal_pow norm_radius_nonneg]
  · have hn' : n = 0 := by omega
    subst n
    let _ : IsEmpty {t : FittingTree s // t.1.1 = 0} := ⟨fun t => (Nat.ne_of_gt t.1.1.2.size_pos) t.2⟩
    rw [tsum_empty]
    change (0 : ℝ≥0∞) =
      ofReal ((SchroederLaw.leafCount 0 : ℝ) * radius ^ 0 / criticalMass * criticalMass)
    simp [SchroederLaw.leafCount]

theorem tsum_fittingTree_weight (s : Bool) :
    (∑' t : FittingTree s, (ofReal radius) ^ t.1.1) = ofReal criticalMass := by
  let size := fun t : FittingTree s => t.1.1
  rw [← (sigmaFiberEquiv size).tsum_eq, tsum_sigma']
  have h : Summable (fun n => SchroederLaw.singleMass n * criticalMass) :=
    SchroederLaw.singleMass_summable.mul_right _
  simp_rw [Equiv.sigmaFiberEquiv_apply, size, tsum_fittingTree_weight_by_size]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (SchroederLaw.singleMass_nonneg n) item38_SchroederRootLaw_mass_pos.le) h,
    tsum_mul_right, SchroederLaw.singleMass_normalized.tsum_eq, one_mul]

theorem tsum_nonempty_list_pairs_add_one {α : Type*} (w : α → ℝ≥0∞) :
    1 + (∑' p : NonemptyListPair α, (p.1.1.map w).prod * (p.1.2.map w).prod) =
      ((1 - ∑' t, w t)⁻¹) ^ 2 := by
  classical
  let f := fun p : List α × List α => (p.1.map w).prod * (p.2.map w).prod
  have hsplit : 1 + (∑' p : NonemptyListPair α, f p.1) = ∑' p, f p := by
    let e : NonemptyListPair α ≃ ↑(↑({([], [])} : Finset (List α × List α)) : Set (List α × List α))ᶜ :=
      Equiv.subtypeEquivRight fun p => by simp
    have he := e.tsum_eq (fun p => f p.1)
    change (∑' p : NonemptyListPair α, f p.1) = _ at he
    rw [he]
    simpa only [Finset.sum_singleton, f, List.map_nil, List.prod_nil, one_mul] using
      ENNReal.sum_add_tsum_compl {([], [])} f
  have hprod : (∑' p : List α × List α, f p) = ((1 - ∑' t, w t)⁻¹) ^ 2 := by
    rw [pow_two, ← tsum_list_weight w, ← tsum_pair_weight]
  rw [hprod] at hsplit
  exact hsplit

private theorem geometric_mass_sq : ((1 - ofReal criticalMass)⁻¹) ^ 2 = 2 := by
  have h : 0 < 1 - criticalMass := by
    unfold criticalMass
    have := sqrt_pos.2 (show (0 : ℝ) < 2 by norm_num)
    linarith
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 item38_SchroederRootLaw_mass_pos.le, ← ofReal_inv_of_pos h,
    ← ofReal_pow (inv_nonneg.mpr h.le), inv_pow, mass_sqrt_square]
  norm_num

theorem rootRecord_weight_normalized (s : Bool) :
    (∑' r : RootRecord s, (ofReal radius) ^ r.sideSize) = 1 := by
  rw [← (rootRecordPairsEquiv s).symm.tsum_eq]
  simp_rw [rootRecordPairsEquiv_symm_sideSize, pow_add, list_pow_sideSize]
  have h := tsum_nonempty_list_pairs_add_one (fun t : FittingTree (!s) => (ofReal radius) ^ t.1.1)
  rw [tsum_fittingTree_weight, geometric_mass_sq] at h
  exact (ENNReal.add_right_inj one_ne_top).mp (h.trans (by norm_num : (2 : ℝ≥0∞) = 1 + 1))

end SeparableSource.SchroederChildren

end
end Item38_SchroederRootLaw

section Item38_SchroederOccupationMoments

noncomputable section
open Filter
open scoped BigOperators Classical ENNReal Topology

namespace SeparableSource.SchroederChildren

def diagonalPointCount {n : ℕ} (p : Perm (Fin n)) (x : ℤ) : ℕ :=
  card {i : Fin n // (p i : ℤ) - (i : ℤ) = x}

theorem diagonalPointCount_pos_iff {n : ℕ} (p : Perm (Fin n)) (x : ℤ) :
    0 < diagonalPointCount p x ↔ ¬miss p x := by
  rw [diagonalPointCount, Nat.card_pos_iff, miss, not_forall]
  have hf : Finite {i : Fin n // (p i : ℤ) - (i : ℤ) = x} := inferInstance
  simp [hf]

private theorem card_split_fibers {m n : ℕ} (P : Fin (m + n) → Prop)
    (A : Fin m → Prop) (B : Fin n → Prop)
    (hA : ∀ i, P (i.castAdd n) ↔ A i) (hB : ∀ j, P (j.natAdd m) ↔ B j) :
    card {i // P i} = card {i // A i} + card {j // B j} := by
  let e : {i : Fin m ⊕ Fin n // P (finSumFinEquiv i)} ≃ {i // P i} :=
    Equiv.subtypeEquiv finSumFinEquiv (fun _ => Iff.rfl)
  rw [← card_congr e, card_congr Equiv.subtypeSum, Nat.card_sum]
  simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
  rw [card_congr (Equiv.subtypeEquivRight hA), card_congr (Equiv.subtypeEquivRight hB)]

theorem diagonalPointCount_directSum {m n : ℕ} (p : Perm (Fin m))
    (q : Perm (Fin n)) (x : ℤ) :
    diagonalPointCount (directSum p q) x = diagonalPointCount p x + diagonalPointCount q x := by
  unfold diagonalPointCount
  apply card_split_fibers
  · intro i
    simp
  · intro j
    simp

theorem diagonalPointCount_skewSum {m n : ℕ} (p : Perm (Fin m))
    (q : Perm (Fin n)) (x : ℤ) :
    diagonalPointCount (skewSum p q) x =
      diagonalPointCount p (x - n) + diagonalPointCount q (x + m) := by
  unfold diagonalPointCount
  apply card_split_fibers
  · intro i
    simp only [skewSum_left_val, Fin.val_castAdd, cast_add]
    omega
  · intro j
    simp only [skewSum_right_val, Fin.val_natAdd, cast_add]
    omega

theorem skew_children_one_count_zero {m n : ℕ} (p : Perm (Fin m))
    (q : Perm (Fin n)) (x : ℤ) :
    diagonalPointCount p (x - n) = 0 ∨ diagonalPointCount q (x + m) = 0 := by
  by_contra! h
  have hp := (diagonalPointCount_pos_iff p (x - n)).1 (Nat.pos_of_ne_zero h.1)
  have hq := (diagonalPointCount_pos_iff q (x + m)).1 (Nat.pos_of_ne_zero h.2)
  unfold miss at hp hq
  push Not at hp hq
  obtain ⟨i, hi⟩ := hp
  obtain ⟨j, hj⟩ := hq
  have hi₀ := i.isLt
  have hj₀ := (q j).isLt
  omega

theorem diagonalPointPower_skewSum {m n : ℕ} (p : Perm (Fin m))
    (q : Perm (Fin n)) (x : ℤ) {r : ℕ} (hr : r ≠ 0) :
    diagonalPointCount (skewSum p q) x ^ r =
      diagonalPointCount p (x - n) ^ r + diagonalPointCount q (x + m) ^ r := by
  rw [diagonalPointCount_skewSum]
  rcases skew_children_one_count_zero p q x with h | h <;> simp [h, hr]

private theorem criticalMass_pos' : 0 < SchroederAtoms.criticalMass := by
  unfold SchroederAtoms.criticalMass
  nlinarith [sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), sqrt_nonneg 2]

def boltzmannTreeWeight {s : Bool} (t : FittingTree s) : ℝ :=
  SchroederAtoms.radius ^ t.1.1 / SchroederAtoms.criticalMass

theorem boltzmannTreeWeight_nonneg {s : Bool} (t : FittingTree s) : 0 ≤ boltzmannTreeWeight t :=
  div_nonneg (pow_nonneg SeparableSize.radius_bounds.1.le _) criticalMass_pos'.le

theorem summable_boltzmannTreeWeight (s : Bool) : Summable (fun t : FittingTree s => boltzmannTreeWeight t) := by
  have h := summable_toReal (f := fun t : FittingTree s =>
    (ofReal SchroederAtoms.radius) ^ t.1.1) (by rw [tsum_fittingTree_weight]; simp)
  have hr : 0 ≤ SchroederAtoms.radius := SeparableSize.radius_bounds.1.le
  simpa only [toReal_pow, toReal_ofReal hr,
    boltzmannTreeWeight] using h.div_const SchroederAtoms.criticalMass

def boltzmannOccupation (s : Bool) (x : ℤ) : ℝ :=
  ∑' t : FittingTree s, if miss t.1.2.toPerm x then 0 else boltzmannTreeWeight t

def normalizedPointCount {s : Bool} (x : ℤ) (scale : ℝ) (t : FittingTree s) : ℝ :=
  (diagonalPointCount t.1.2.toPerm x : ℝ) / scale

def weightedPointPower {s : Bool} (x : ℤ) (scale : ℝ) (r : ℕ) (t : FittingTree s) : ℝ :=
  boltzmannTreeWeight t * normalizedPointCount x scale t ^ r

def boltzmannPointMoment (s : Bool) (x : ℤ) (scale : ℝ) (r : ℕ) : ℝ :=
  ∑' t : FittingTree s, weightedPointPower x scale r t

theorem boltzmannOccupation_ge_four_moments (s : Bool) (x : ℤ) (scale : ℝ)
    (h₁ : Summable (weightedPointPower (s := s) x scale 1))
    (h₂ : Summable (weightedPointPower (s := s) x scale 2))
    (h₃ : Summable (weightedPointPower (s := s) x scale 3))
    (h₄ : Summable (weightedPointPower (s := s) x scale 4)) :
    2 * boltzmannPointMoment s x scale 1 - (4 / 3) * boltzmannPointMoment s x scale 2 +
      (1 / 3) * boltzmannPointMoment s x scale 3 - (1 / 36) * boltzmannPointMoment s x scale 4 ≤
        boltzmannOccupation s x := by
  have ho : Summable (fun t : FittingTree s => if miss t.1.2.toPerm x then 0 else boltzmannTreeWeight t) :=
    (summable_boltzmannTreeWeight s).of_nonneg_of_le
      (fun t => by split_ifs <;> [exact le_rfl; exact boltzmannTreeWeight_nonneg t])
      (fun t => by split_ifs <;> [exact boltzmannTreeWeight_nonneg t; exact le_rfl])
  have hsum := (((h₁.hasSum.mul_left 2).sub (h₂.hasSum.mul_left (4 / 3))).add
    (h₃.hasSum.mul_left (1 / 3))).sub (h₄.hasSum.mul_left (1 / 36))
  have hbound := hsum.summable.tsum_le_tsum (fun t => ?_) ho
  · rw [hsum.tsum_eq] at hbound
    exact hbound
  · change 2 * weightedPointPower x scale 1 t - (4 / 3) * weightedPointPower x scale 2 t +
        (1 / 3) * weightedPointPower x scale 3 t - (1 / 36) * weightedPointPower x scale 4 t ≤
          if miss t.1.2.toPerm x then 0 else boltzmannTreeWeight t
    by_cases hx : miss t.1.2.toPerm x
    · have hz : diagonalPointCount t.1.2.toPerm x = 0 := by
        by_contra! hn
        exact ((diagonalPointCount_pos_iff _ _).1 (Nat.pos_of_ne_zero hn)) hx
      simp [hx, weightedPointPower, normalizedPointCount, hz]
    · rw [if_neg hx]
      let y := normalizedPointCount x scale t
      have hw := boltzmannTreeWeight_nonneg t
      calc
        _ = boltzmannTreeWeight t * (1 - (1 - y + y ^ 2 / 6) ^ 2) := by
          simp only [weightedPointPower, y]
          ring
        _ ≤ boltzmannTreeWeight t * 1 := by
          apply mul_le_mul_of_nonneg_left _ hw
          nlinarith [sq_nonneg (1 - y + y ^ 2 / 6)]
        _ = _ := mul_one _

theorem boltzmannOccupation_eventually_ge_two_thirds (s : Bool) (x : ℕ → ℤ)
    (scale normalization : ℕ → ℝ) (hnorm : ∀ n, 0 ≤ normalization n)
    (hsum : ∀ n r : ℕ, 1 ≤ r → r ≤ 4 → Summable (weightedPointPower (s := s) (x n) (scale n) r))
    {C K : ℝ} (hK : K < (2 / 3) * C)
    (hlimit : ∀ r : ℕ, 1 ≤ r → r ≤ 4 →
      Tendsto (fun n => normalization n * boltzmannPointMoment s (x n) (scale n) r) atTop
        (𝓝 ((r.factorial : ℝ) * C))) :
    ∀ᶠ n : ℕ in atTop, K ≤ normalization n * boltzmannOccupation s (x n) := by
  let M := fun n r => boltzmannPointMoment s (x n) (scale n) r
  let f := fun n => normalization n * (2 * M n 1 - (4 / 3) * M n 2 +
    (1 / 3) * M n 3 - (1 / 36) * M n 4)
  have h : Tendsto f atTop (𝓝 ((2 / 3) * C)) := by
    have h₁ := (hlimit 1 (by decide) (by decide)).const_mul 2
    have h₂ := (hlimit 2 (by decide) (by decide)).const_mul (4 / 3)
    have h₃ := (hlimit 3 (by decide) (by decide)).const_mul (1 / 3)
    have h₄ := (hlimit 4 (by decide) (by decide)).const_mul (1 / 36)
    convert ((h₁.sub h₂).add h₃).sub h₄ using 1
    · funext n
      dsimp [f, M]
      ring
    · norm_num [Nat.factorial]
      ring
  filter_upwards [h.eventually_const_le hK] with n hn
  refine hn.trans (mul_le_mul_of_nonneg_left ?_ (hnorm n))
  exact boltzmannOccupation_ge_four_moments s (x n) (scale n)
    (hsum n 1 (by decide) (by decide)) (hsum n 2 (by decide) (by decide))
    (hsum n 3 (by decide) (by decide)) (hsum n 4 (by decide) (by decide))

end SeparableSource.SchroederChildren

end
end Item38_SchroederOccupationMoments

section Item38_SchroederWalk

noncomputable section
namespace SchroederWalk
open SchroederAtoms

private def boundary (t : ℝ) : ℂ := (criticalMass:ℂ) * characteristic t

def stepCharacteristic (t : ℝ) : ℂ := ((1/‖1-boundary t‖^2-1:ℝ) : ℂ)

private theorem mass_bounds : 1/4 < criticalMass ∧ criticalMass < 1/3 := by
  unfold criticalMass
  constructor <;> nlinarith [sq_sqrt (by norm_num : 0 ≤ (2:ℝ)), sqrt_nonneg 2]

private theorem mass_identity : (1-criticalMass)^2 = 1/2 := by
  unfold criticalMass
  nlinarith [sq_sqrt (by norm_num : 0 ≤ (2:ℝ))]

private theorem boundary_norm (t : ℝ) : ‖boundary t‖ ≤ criticalMass := by
  have h : boundary t = sideSeries (radius * exp (Complex.I * t)) := by
    unfold boundary characteristic
    field_simp [show (criticalMass:ℂ) ≠ 0 by
      exact Complex.ofReal_ne_zero.mpr (by linarith [mass_bounds.1])]
  rw [h]
  apply sideSeries_norm_le
  rw [norm_mul, norm_exp_I_mul_ofReal, mul_one, norm_real, norm_eq_abs]
  exact le_of_eq (abs_of_nonneg (by
    unfold radius
    nlinarith [sq_sqrt (by norm_num : 0 ≤ (2:ℝ)), sqrt_nonneg 2]))

private theorem denominator_pos (t : ℝ) : 0 < ‖1-boundary t‖ := by
  have h := norm_sub_norm_le (1:ℂ) (boundary t)
  rw [norm_one] at h
  linarith [mass_bounds.2, boundary_norm t]

theorem continuous_stepCharacteristic : Continuous stepCharacteristic := by
  have hz : Continuous boundary := continuous_const.mul continuous_characteristic
  have hu : Continuous (fun t : ℝ => ‖1-boundary t‖) := (continuous_const.sub hz).norm
  unfold stepCharacteristic
  apply Complex.continuous_ofReal.comp
  exact (continuous_const.div (hu.pow _) (fun t => pow_ne_zero _ (denominator_pos t).ne')).sub continuous_const

theorem stepCharacteristic_norm {t : ℝ} (ht : |t| ≤ Real.pi) :
    ‖stepCharacteristic t‖ ≤ 1 - Real.sqrt |t| / 256 := by
  let u := ‖1-boundary t‖
  let d := Real.sqrt |t| / 64
  have hd : 0 ≤ d := by positivity
  have hd' : d ≤ 1 := by
    have hs := sq_sqrt (abs_nonneg t)
    have hp := Real.pi_lt_four
    dsimp [d]
    nlinarith [sqrt_nonneg |t|]
  have hu : 0 < u := denominator_pos t
  have hd2 : 0 < u^2 := sq_pos_of_pos hu
  have hnorm := characteristic_norm_le ht
  have hz : ‖boundary t‖ ≤ criticalMass*(1-d) := by
    rw [boundary,norm_mul,norm_real,norm_eq_abs,abs_of_pos (by linarith [mass_bounds.1])]
    exact mul_le_mul_of_nonneg_left hnorm (by linarith [mass_bounds.1])
  have hlow : 1-criticalMass+criticalMass*d ≤ u := by
    have h := norm_sub_norm_le (1:ℂ) (boundary t)
    rw [norm_one] at h
    dsimp only [u]
    linarith
  have hhigh : u ≤ 4/3 := by
    have h := norm_sub_le (1:ℂ) (boundary t)
    rw [norm_one] at h
    dsimp only [u]
    linarith [boundary_norm t, mass_bounds.2]
  have hu2 : u^2 ≤ 2 := by nlinarith [sq_le_sq' (by linarith : -(4/3:ℝ) ≤ u) hhigh]
  have hprod : 1/4 ≤ 2*(1-criticalMass)*criticalMass := by
    nlinarith [mass_identity, mass_bounds.1, mass_bounds.2]
  have hs : (1-criticalMass+criticalMass*d)^2 ≤ u^2 :=
    sq_le_sq' (by linarith [mul_nonneg (by linarith [mass_bounds.1] : 0 ≤ criticalMass) hd, mass_bounds.2]) hlow
  have strongly : 1/2 + d/4 ≤ u^2 := by
    nlinarith only [hs, mass_identity, mul_le_mul_of_nonneg_right hprod hd, sq_nonneg (criticalMass*d)]
  have hp : (1/u^2-1:ℝ) ≤ 1-d/4 := by
    apply (sub_le_iff_le_add).2
    apply (div_le_iff₀ hd2).2
    nlinarith only [strongly, mul_le_mul_of_nonneg_right hu2 hd]
  have hm : -(1-d/4) ≤ (1/u^2-1:ℝ) := by
    apply (le_sub_iff_add_le).2
    apply (le_div_iff₀ hd2).2
    nlinarith only [mul_le_mul_of_nonneg_right hu2 hd, hd']
  have hfrac := abs_le.mpr ⟨hm,hp⟩
  rw [stepCharacteristic, norm_real, norm_eq_abs]
  dsimp only [u,d] at hfrac
  linarith only [hfrac]

theorem step_atom_le (H : ℕ) (hH : 0 < H) (k : ℤ) (p : ℤ → ℂ)
    (hp : Summable (fun j => ‖p j‖))
    (hchar : ∀ t : ℝ, HasSum (fun j => p j * mode j t) (stepCharacteristic t ^ H)) :
    ‖p k‖ ≤ 262144 / (H:ℝ)^2 := by
  rw [← fourierCoeff_eq_of_hasSum _ k p hp hchar]
  simpa only [show (4:ℝ)*256^2 = 262144 by norm_num] using
    fourierCoeff_norm_le 256 (by norm_num) stepCharacteristic continuous_stepCharacteristic
      (fun _ h => stepCharacteristic_norm h) H hH k

end SchroederWalk

end
end Item38_SchroederWalk

section Item38_SchroederInterior

namespace SeparableSource.SchroederChildren

private def childTotal (ts : List PackedTree) : ℕ := (ts.map Sigma.fst).sum

private theorem childTotal_cons (t : PackedTree) (ts : List PackedTree) :
    childTotal (t :: ts) = t.1 + childTotal ts := rfl

private theorem childTotal_append (as bs : List PackedTree) :
    childTotal (as ++ bs) = childTotal as + childTotal bs := by
  simp [childTotal, List.map_append, List.sum_append]

private theorem miss_of_outside {n : ℕ} (p : Perm (Fin n)) (d : ℤ)
    (h : (n : ℤ) ≤ d ∨ d ≤ -(n : ℤ)) : miss p d := by
  intro i hi
  have hi' := i.isLt
  have hp := (p i).isLt
  change ((p i).val : ℤ) - (i.val : ℤ) = d at hi
  omega

private theorem right_children_miss (ts : List PackedTree) (left : ℕ) (d : ℤ)
    (h : d + (left : ℤ) ≥ (childTotal ts : ℤ)) :
    missesChildren false left ts d := by
  induction ts generalizing left with
  | nil => trivial
  | cons a as ih =>
    rw [childTotal_cons, cast_add] at h
    change miss a.2.toPerm (d - (childTotal as : ℤ) + left) ∧
      missesChildren false (left + a.1) as d
    refine ⟨miss_of_outside _ _ (Or.inl (by omega)), ih (left + a.1) ?_⟩
    rw [cast_add]
    omega

private theorem skew_miss_iff_central (before after : List PackedTree) (t : PackedTree)
    (left : ℕ) (d : ℤ)
    (hl : - (t.1 : ℤ) + (childTotal before : ℤ) + childTotal after + left ≤ d)
    (hr : d + (left : ℤ) + childTotal before + childTotal after ≤ (t.1 : ℤ)) :
    missesChildren false left (before ++ t :: after) d ↔
      miss t.2.toPerm (d - (childTotal after : ℤ) + (left + childTotal before : ℕ)) := by
  induction before generalizing left with
  | nil =>
    change miss t.2.toPerm (d - (childTotal after : ℤ) + left) ∧
      missesChildren false (left + t.1) after d ↔
      miss t.2.toPerm (d - (childTotal after : ℤ) + left)
    have hs := right_children_miss after (left + t.1) d (by
      change -(t.1 : ℤ) + 0 + childTotal after + left ≤ d at hl
      rw [cast_add]
      omega)
    simp [hs]
  | cons a as ih =>
    rw [childTotal_cons, cast_add] at hl hr
    change (miss a.2.toPerm (d - (childTotal (as ++ t :: after) : ℤ) + left) ∧
      missesChildren false (left + a.1) (as ++ t :: after) d) ↔
      miss t.2.toPerm (d - (childTotal after : ℤ) + (left + childTotal (a :: as) : ℕ))
    have ha : miss a.2.toPerm (d - (childTotal (as ++ t :: after) : ℤ) + left) := by
      apply miss_of_outside
      right
      rw [childTotal_append, childTotal_cons, cast_add, cast_add]
      omega
    simp only [ha, true_and, childTotal_cons, ← Nat.add_assoc]
    apply ih
    · rw [cast_add]
      omega
    · rw [cast_add]
      omega

def RootRecord.childTarget {positive : Bool} (root : RootRecord positive) (d : ℤ) : ℤ :=
  if positive then d else d - (childTotal root.after : ℤ) + childTotal root.before

def RootRecord.directSideMiss {positive : Bool} (root : RootRecord positive) (d : ℤ) : Prop :=
  if positive then ∀ a ∈ root.before ++ root.after, miss a.2.toPerm d else True

theorem RootRecord.abs_childTarget_le {positive : Bool} (root : RootRecord positive) (d : ℤ) :
    |root.childTarget d| ≤ |d| + (root.sideSize : ℤ) := by
  have h : (root.sideSize : ℤ) = (childTotal root.before : ℤ) + childTotal root.after := by
    simp [RootRecord.sideSize, childTotal]
  have h₀ := le_abs_self d
  have h₁ := neg_abs_le d
  cases positive with
  | false =>
    simp [RootRecord.childTarget, h, abs_le]
    exact ⟨by omega, by omega⟩
  | true =>
    simp only [RootRecord.childTarget, if_true]
    omega

theorem RootRecord.fill_miss_iff_of_interior {positive : Bool} (root : RootRecord positive)
    (t : PackedTree) (ht : t.2.leftIndecomposable ∧ rootKind t.2 ≠ some positive) (d : ℤ)
    (h : |d| + (root.sideSize : ℤ) ≤ (t.1 : ℤ)) :
    miss (root.fill t ht).1.2.toPerm d ↔
      root.directSideMiss d ∧ miss t.2.toPerm (root.childTarget d) := by
  rw [root.fill_miss_iff]
  have hsize : (root.sideSize : ℤ) = (childTotal root.before : ℤ) + childTotal root.after := by
    simp [RootRecord.sideSize, childTotal]
  rw [hsize] at h
  have h₀ := le_abs_self d
  have h₁ := neg_abs_le d
  cases positive with
  | false =>
    simpa [RootRecord.directSideMiss, RootRecord.childTarget] using
      skew_miss_iff_central root.before root.after t 0 d (by simp; omega) (by simp; omega)
  | true =>
    rw [missesChildren_direct_iff]
    simp only [RootRecord.directSideMiss, RootRecord.childTarget, if_true, List.mem_append,
      List.mem_cons]
    constructor
    · intro ha
      exact ⟨fun a hmem => ha a (hmem.imp_right Or.inr), ha t (Or.inr (Or.inl rfl))⟩
    · rintro ⟨hs, ht'⟩ a (ha | rfl | ha)
      · exact hs a (Or.inl ha)
      · exact ht'
      · exact hs a (Or.inr ha)

def SpineRecord.bottomTarget : {positive : Bool} → SpineRecord positive → ℤ → ℤ
  | _, .stop _, d => d
  | _, .step root tail, d => tail.bottomTarget (root.childTarget d)

def SpineRecord.directSidesMiss : {positive : Bool} → SpineRecord positive → ℤ → Prop
  | _, .stop _, _ => True
  | _, .step root tail, d => root.directSideMiss d ∧ tail.directSidesMiss (root.childTarget d)

theorem SpineRecord.fill_miss_iff_of_interior {positive : Bool} (record : SpineRecord positive)
    (t : FittingTree record.bottomSign) (d : ℤ)
    (h : |d| + (record.sideSize : ℤ) ≤ (t.1.1 : ℤ)) :
    miss (record.fill t).1.2.toPerm d ↔
      record.directSidesMiss d ∧ miss t.1.2.toPerm (record.bottomTarget d) := by
  induction record generalizing d with
  | stop positive => simp [SpineRecord.fill, SpineRecord.directSidesMiss, SpineRecord.bottomTarget]
  | @step positive root tail ih =>
    change |d| + ((root.sideSize + tail.sideSize : ℕ) : ℤ) ≤ (t.1.1 : ℤ) at h
    rw [cast_add] at h
    have htail : |root.childTarget d| + (tail.sideSize : ℤ) ≤ (t.1.1 : ℤ) := by
      have htarget := root.abs_childTarget_le d
      omega
    have hroot : |d| + (root.sideSize : ℤ) ≤ ((tail.fill t).1.1 : ℤ) := by
      rw [tail.fill_size t, cast_add]
      omega
    change (miss (root.fill (tail.fill t).1 _).1.2.toPerm d) ↔
      (root.directSideMiss d ∧ tail.directSidesMiss (root.childTarget d)) ∧
        miss t.1.2.toPerm (tail.bottomTarget (root.childTarget d))
    rw [root.fill_miss_iff_of_interior _ _ _ hroot, ih t (root.childTarget d) htail, and_assoc]

end SeparableSource.SchroederChildren

end Item38_SchroederInterior

section Item38_SchroederDisplacementLaw

noncomputable section
open scoped ENNReal BigOperators ComplexConjugate

namespace SeparableSource.SchroederChildren

open SchroederAtoms (radius criticalMass sideSeries mode characteristic)

private theorem radius_pos : 0 < radius := SeparableSize.radius_bounds.1

private theorem criticalMass_lt_one : criticalMass < 1 := by
  unfold criticalMass
  linarith [sqrt_pos.2 (show (0 : ℝ) < 2 by norm_num)]

private theorem summable_norm_of_ennreal {α : Type*} (w : α → ℂ)
    (h : (∑' a, ofReal ‖w a‖) ≠ ∞) : Summable (fun a => ‖w a‖) := by
  have hs := NNReal.summable_coe.mpr (ENNReal.summable_toNNReal_of_tsum_ne_top h)
  simpa [ofReal, Real.coe_toNNReal, norm_nonneg] using hs

private theorem fittingTree_norm_summable (s : Bool) {z : ℂ} (hz : ‖z‖ ≤ radius) :
    Summable (fun t : FittingTree s => ‖z ^ t.1.1‖) := by
  apply summable_norm_of_ennreal
  apply ne_top_of_le_ne_top ofReal_ne_top
  rw [← tsum_fittingTree_weight s]
  apply tsum_le_tsum (fun a => ?_)
  rw [norm_pow, ← ofReal_pow radius_pos.le]
  exact ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hz _)

private theorem fittingTree_tsum (s : Bool) {z : ℂ} (hz : ‖z‖ ≤ radius) :
    (∑' t : FittingTree s, z ^ t.1.1) = sideSeries z := by
  let size := fun t : FittingTree s => t.1.1
  let e := sigmaFiberEquiv size
  have hs : Summable (fun p => z ^ (e p).1.1) :=
    (fittingTree_norm_summable s hz).of_norm.comp_injective e.injective
  have hsub (n : ℕ) : Summable (fun t : {t : FittingTree s // size t = n} => z ^ t.1.1.1) :=
    (fittingTree_norm_summable s hz).of_norm.comp_injective val_injective
  rw [← e.tsum_eq, hs.tsum_sigma' hsub]
  have he (n : ℕ) : (∑' t : {t : FittingTree s // size t = n}, z ^ t.1.1.1) =
      (SchroederLaw.leafCount n : ℂ) * z ^ n := by
    by_cases hn : 0 < n
    · let _ : Fintype {t : FittingTree s // size t = n} := Fintype.ofFinite _
      have hcard : Fintype.card {t : FittingTree s // size t = n} = smallSchroder n := by
        rw [← Nat.card_eq_fintype_card]
        exact card_fittingTrees_eq_smallSchroder s hn
      simp_rw [show ∀ t : {t : FittingTree s // size t = n}, t.1.1.1 = n from fun t => t.2]
      rw [tsum_fintype, sum_const, Finset.card_univ, hcard, nsmul_eq_mul,
        SchroederLaw.leafCount, if_neg hn.ne']
    · have hn' : n = 0 := by omega
      subst n
      let _ : IsEmpty {t : FittingTree s // size t = 0} := ⟨fun t => (Nat.ne_of_gt t.1.1.2.size_pos) t.2⟩
      simp [SchroederLaw.leafCount]
  simp_rw [e, Equiv.sigmaFiberEquiv_apply, he]
  exact (SchroederLaw.size_hasSum hz).tsum_eq

private def treeSizeList {s : Bool} (l : List (FittingTree s)) : ℕ :=
  (l.map fun t => t.1.1).sum

private def listWeight {s : Bool} (z : ℂ) (l : List (FittingTree s)) : ℂ := z ^ treeSizeList l

private theorem listWeight_norm_summable (s : Bool) {z : ℂ} (hz : ‖z‖ ≤ radius) :
    Summable (fun l : List (FittingTree s) => ‖listWeight z l‖) := by
  apply summable_norm_of_ennreal
  have hgeom : ((1 - ofReal criticalMass)⁻¹) ≠ ∞ := by
    apply ENNReal.inv_ne_top.mpr
    exact ne_of_gt (tsub_pos_of_lt (by simpa using ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1) |>.mpr criticalMass_lt_one))
  apply ne_top_of_le_ne_top hgeom
  rw [← tsum_fittingTree_weight s, ← tsum_list_weight]
  apply tsum_le_tsum (fun l => ?_)
  rw [listWeight, norm_pow, ← list_pow_sideSize, ← ofReal_pow radius_pos.le]
  exact ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hz _)

private theorem listWeight_ofFn (s : Bool) (z : ℂ) (n : ℕ) (f : Fin n → FittingTree s) :
    listWeight z (List.ofFn f) = ∏ j, z ^ (f j).1.1 := by
  unfold listWeight treeSizeList
  rw [list_pow_sideSize, List.map_ofFn, List.prod_ofFn]
  rfl

private theorem tupleWeight_tsum (s : Bool) {z : ℂ} (hz : ‖z‖ ≤ radius) (n : ℕ) :
    (∑' f : Fin n → FittingTree s, ∏ j, z ^ (f j).1.1) = (sideSeries z) ^ n := by
  let w := fun t : FittingTree s => z ^ t.1.1
  induction n with
  | zero => simp [tsum_fintype]
  | succ n ih =>
    let v := fun f : Fin n → FittingTree s => ∏ j, w (f j)
    have hv : Summable (fun f => ‖v f‖) := by
      simp_rw [v, w, ← listWeight_ofFn]
      exact (listWeight_norm_summable s hz).comp_injective List.ofFn_injective
    have hw : Summable (fun a => ‖w a‖) := fittingTree_norm_summable s hz
    have hpair := (tsum_mul_tsum_of_summable_norm hw hv).symm
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => FittingTree s)).tsum_eq]
    simp_rw [Fin.prod_univ_succ, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
    change (∑' p : FittingTree s × (Fin n → FittingTree s), w p.1 * v p.2) = _
    rw [hpair, show (∑' a, w a) = sideSeries z from fittingTree_tsum s hz,
      show (∑' f, v f) = sideSeries z ^ n from ih, pow_succ']

private theorem listWeight_tsum (s : Bool) {z : ℂ} (hz : ‖z‖ ≤ radius) :
    (∑' l : List (FittingTree s), listWeight z l) = (1 - sideSeries z)⁻¹ := by
  let e : (Σ n : ℕ, Fin n → FittingTree s) ≃ List (FittingTree s) := List.equivSigmaTuple.symm
  have houter : Summable (fun p => listWeight z (e p)) :=
    (listWeight_norm_summable s hz).of_norm.comp_injective e.injective
  have hfiber (n : ℕ) :
      Summable (fun f : Fin n → FittingTree s => listWeight z (List.ofFn f)) :=
    (listWeight_norm_summable s hz).of_norm.comp_injective List.ofFn_injective
  rw [← e.tsum_eq, houter.tsum_sigma' (f := fun p => listWeight z (e p)) hfiber]
  change (∑' n : ℕ, ∑' f : Fin n → FittingTree s, listWeight z (List.ofFn f)) = _
  refine (tsum_congr (fun n => ?_)).trans
    (tsum_geometric_of_norm_lt_one ((SchroederAtoms.sideSeries_norm_le hz).trans_lt criticalMass_lt_one))
  simp_rw [listWeight_ofFn]
  exact tupleWeight_tsum s hz n

private theorem rootPairWeight_tsum (s : Bool) {z : ℂ} (hz : ‖z‖ ≤ radius) :
    (∑' p : NonemptyListPair (FittingTree (!s)), listWeight z p.1.1 * listWeight (conj z) p.1.2) =
      (1 - sideSeries z)⁻¹ * conj ((1 - sideSeries z)⁻¹) - 1 := by
  classical
  have hz' : ‖conj z‖ ≤ radius := by simpa using hz
  let f := fun p : List (FittingTree (!s)) × List (FittingTree (!s)) =>
    listWeight z p.1 * listWeight (conj z) p.2
  have hfull : Summable f :=
    summable_mul_of_summable_norm (listWeight_norm_summable (!s) hz) (listWeight_norm_summable (!s) hz')
  have hc (l : List (FittingTree (!s))) : listWeight (conj z) l = conj (listWeight z l) := by
    simp [listWeight, map_pow]
  have hsum : (∑' p, f p) = (1 - sideSeries z)⁻¹ * conj ((1 - sideSeries z)⁻¹) := by
    rw [← tsum_mul_tsum_of_summable_norm (listWeight_norm_summable (!s) hz)
      (listWeight_norm_summable (!s) hz'), listWeight_tsum (!s) hz]
    simp_rw [hc, ← Complex.conj_tsum, listWeight_tsum (!s) hz]
  have hsplit : 1 + (∑' p : NonemptyListPair (FittingTree (!s)), f p.1) = ∑' p, f p := by
    let e : NonemptyListPair (FittingTree (!s)) ≃
        ↑(↑({([], [])} : Finset (List (FittingTree (!s)) × List (FittingTree (!s)))) :
          Set (List (FittingTree (!s)) × List (FittingTree (!s))))ᶜ :=
      Equiv.subtypeEquivRight fun p => by simp
    have he := e.tsum_eq (fun p => f p.1)
    change (∑' p : NonemptyListPair (FittingTree (!s)), f p.1) = _ at he
    rw [he]
    simpa [f, listWeight, treeSizeList] using (hfull.sum_add_tsum_compl (s := {([], [])}))
  rw [hsum] at hsplit
  change (∑' p : NonemptyListPair (FittingTree (!s)), f p.1) = _
  linear_combination hsplit

def RootRecord.displacement {s : Bool} (r : RootRecord s) : ℤ :=
  ((r.before.map Sigma.fst).sum : ℤ) - (r.after.map Sigma.fst).sum

theorem RootRecord.skew_childTarget_eq_add_displacement (r : RootRecord false) (x : ℤ) :
    r.childTarget x = x + r.displacement := by
  change x - ((r.after.map Sigma.fst).sum : ℤ) + (r.before.map Sigma.fst).sum =
    x + (((r.before.map Sigma.fst).sum : ℤ) - (r.after.map Sigma.fst).sum)
  ring

private theorem rootRecordPairs_displacement (s : Bool) (p : NonemptyListPair (FittingTree (!s))) :
    ((rootRecordPairsEquiv s).symm p).displacement =
      (treeSizeList p.1.1 : ℤ) - treeSizeList p.1.2 := by
  change (((p.1.1.map val).map Sigma.fst).sum : ℤ) -
    ((p.1.2.map val).map Sigma.fst).sum =
      (treeSizeList p.1.1 : ℤ) - treeSizeList p.1.2
  simp [treeSizeList, List.map_map, comp_def]

private theorem phase_product (a b : ℕ) (t : ℝ) :
    ((radius : ℂ) * exp (Complex.I * t)) ^ a *
      (conj ((radius : ℂ) * exp (Complex.I * t))) ^ b =
      (radius : ℂ) ^ (a + b) * mode ((a : ℤ) - b) t := by
  rw [map_mul, conj_ofReal, ← exp_conj]
  simp only [map_mul, Complex.conj_I, conj_ofReal, mul_pow, ← Complex.exp_nat_mul]
  unfold mode
  rw [mul_mul_mul_comm, ← pow_add, ← exp_add]
  congr 2
  push_cast
  ring

theorem rootRecord_displacement_characteristic (s : Bool) (t : ℝ) :
    HasSum (fun r : RootRecord s => (radius : ℂ) ^ r.sideSize * mode r.displacement t)
      (SchroederWalk.stepCharacteristic t) := by
  let z := (radius : ℂ) * exp (Complex.I * t)
  have hz : ‖z‖ ≤ radius := by
    change ‖(radius : ℂ) * exp (Complex.I * t)‖ ≤ radius
    rw [norm_mul, norm_exp_I_mul_ofReal, mul_one, norm_real, norm_eq_abs,
      abs_of_pos radius_pos]
  let f := fun r : RootRecord s => (radius : ℂ) ^ r.sideSize * mode r.displacement t
  have hf : Summable (fun r => ‖f r‖) := by
    apply summable_norm_of_ennreal
    simp_rw [f, norm_mul, norm_pow, SchroederAtoms.norm_mode, mul_one, norm_real,
      norm_eq_abs, abs_of_pos radius_pos, ofReal_pow radius_pos.le]
    rw [rootRecord_weight_normalized s]
    exact one_ne_top
  have hsum : (∑' r, f r) = SchroederWalk.stepCharacteristic t := by
    rw [← (rootRecordPairsEquiv s).symm.tsum_eq]
    have hterm (p : NonemptyListPair (FittingTree (!s))) :
        f ((rootRecordPairsEquiv s).symm p) = listWeight z p.1.1 * listWeight (conj z) p.1.2 := by
      unfold f listWeight
      rw [rootRecordPairsEquiv_symm_sideSize, rootRecordPairs_displacement]
      exact (phase_product _ _ t).symm
    simp_rw [hterm]
    rw [rootPairWeight_tsum s hz, map_inv₀, ← mul_inv, Complex.mul_conj']
    have hb : (criticalMass : ℂ) * characteristic t = sideSeries z := by
      change (criticalMass : ℂ) * (sideSeries z / (criticalMass : ℂ)) = _
      field_simp [Complex.ofReal_ne_zero.mpr (by
        unfold criticalMass
        nlinarith [sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), sqrt_nonneg 2] :
          criticalMass ≠ 0)]
    rw [← Complex.ofReal_pow]
    change ((‖1 - sideSeries z‖ ^ 2 : ℝ) : ℂ)⁻¹ - 1 =
      ((1 / ‖1 - (criticalMass : ℂ) * characteristic t‖ ^ 2 - 1 : ℝ) : ℂ)
    rw [hb]
    simp only [one_div, ofReal_sub, Complex.ofReal_inv, ofReal_one]
  rw [← hsum]
  exact hf.of_norm.hasSum

end SeparableSource.SchroederChildren

end
end Item38_SchroederDisplacementLaw

section Item38_SchroederPointedTree

noncomputable section

namespace SeparableSource.SchroederChildren

private def listLeaves (ts : List PackedTree) : ℕ := (ts.map Sigma.fst).sum

private theorem listLeaves_append (a b : List PackedTree) :
    listLeaves (a ++ b) = listLeaves a + listLeaves b := by
  simp [listLeaves]

private theorem listLeaves_cons (t : PackedTree) (ts : List PackedTree) :
    listLeaves (t :: ts) = t.1 + listLeaves ts := by
  simp [listLeaves]

private theorem listLeaves_nil : listLeaves [] = 0 := rfl

private theorem pointed_split_exists (ts : List PackedTree) (i : ℕ) (hi : i < listLeaves ts) :
    ∃ before child after, ts = before ++ child :: after ∧
      listLeaves before ≤ i ∧ i < listLeaves before + child.1 := by
  induction ts generalizing i with
  | nil => simp [listLeaves] at hi
  | cons t ts ih =>
    by_cases h : i < t.1
    · exact ⟨[], t, ts, rfl, by simp [listLeaves], by simpa [listLeaves] using h⟩
    · have ht : i - t.1 < listLeaves ts := by rw [listLeaves_cons] at hi; omega
      obtain ⟨before, child, after, hts, hlo, hhi⟩ := ih (i - t.1) ht
      refine ⟨t :: before, child, after, by rw [hts]; rfl, ?_, ?_⟩
      · rw [listLeaves_cons]; omega
      · rw [listLeaves_cons]; omega

private theorem pointed_split_unique (a b : List PackedTree) (p q : PackedTree)
    (A B : List PackedTree) (i : ℕ)
    (he : a ++ p :: A = b ++ q :: B)
    (ha : listLeaves a ≤ i) (ha' : i < listLeaves a + p.1)
    (hb : listLeaves b ≤ i) (hb' : i < listLeaves b + q.1) :
    a = b ∧ p = q ∧ A = B := by
  induction a generalizing b i with
  | nil =>
    cases b with
    | nil =>
      have h := List.cons.inj he
      exact ⟨rfl, h.1, h.2⟩
    | cons t b =>
      have ht : p = t := (List.cons.inj he).1
      rw [listLeaves_nil, zero_add, ht] at ha'
      rw [listLeaves_cons] at hb
      omega
  | cons t a ih =>
    cases b with
    | nil =>
      have ht : t = q := (List.cons.inj he).1
      rw [listLeaves_nil, zero_add, ← ht] at hb'
      rw [listLeaves_cons] at ha
      omega
    | cons u b =>
      obtain ⟨he₁, he₂⟩ := List.cons.inj he
      subst u
      simp only [listLeaves_cons] at ha ha' hb hb'
      obtain ⟨e₁, e₂, e₃⟩ := ih b (i - t.1) he₂
        (by omega) (by omega) (by omega) (by omega)
      exact ⟨congrArg (t :: ·) e₁, e₂, e₃⟩

abbrev PointedFittingTree (s : Bool) :=
  {p : FittingTree s × ℕ // p.2 < p.1.1.1}

private def fittingLeaf (s : Bool) : FittingTree s :=
  ⟨⟨1, .leaf⟩, trivial, Or.inr rfl⟩

private theorem fittingTree_eq_leaf_of_none {s : Bool} (t : FittingTree s)
    (h : rootKind t.1.2 = none) : t = fittingLeaf s := by
  obtain ⟨⟨n, t⟩, ht⟩ := t
  cases t with
  | leaf => rfl
  | direct _ _ => cases h
  | skew _ _ => cases h

private theorem fittingTree_child_iff (s : Bool) (t : PackedTree) :
    Fits (!s) t ↔ t.2.leftIndecomposable ∧ rootKind t.2 ≠ some s := by
  cases s <;> cases h : rootKind t.2 <;> simp [Fits, h]

private theorem rootRecord_ext_sides {s : Bool} {a b : RootRecord s}
    (h : a.before = b.before) (h' : a.after = b.after) : a = b := by
  cases a
  cases b
  simp_all

private theorem rootRecord_sideSize_pos {s : Bool} (r : RootRecord s) :
    0 < r.sideSize := by
  have hp (xs : List PackedTree) (h : xs ≠ []) : 0 < listLeaves xs := by
    cases xs with
    | nil => contradiction
    | cons t ts =>
      rw [listLeaves_cons]
      exact (t.2.size_pos).trans_le (Nat.le_add_right _ _)
  change 0 < listLeaves r.before + listLeaves r.after
  rcases r.hasSide with h | h
  · have := hp _ h
    omega
  · have := hp _ h
    omega

private def SpineRecord.markIndex : {s : Bool} → SpineRecord s → ℕ
  | _, .stop _ => 0
  | _, .step r tail => listLeaves r.before + tail.markIndex

private theorem SpineRecord.markIndex_le_sideSize {s : Bool} (r : SpineRecord s) :
    r.markIndex ≤ r.sideSize := by
  induction r with
  | stop => exact le_rfl
  | step root tail ih =>
    change listLeaves root.before + tail.markIndex ≤
      listLeaves root.before + listLeaves root.after + tail.sideSize
    omega

private def SpineRecord.markedTree {s : Bool} (r : SpineRecord s) : FittingTree s :=
  r.fill (fittingLeaf r.bottomSign)

private theorem SpineRecord.markedTree_size {s : Bool} (r : SpineRecord s) :
    r.markedTree.1.1 = 1 + r.sideSize :=
  r.fill_size (fittingLeaf r.bottomSign)

private theorem SpineRecord.markIndex_lt_markedTree {s : Bool} (r : SpineRecord s) :
    r.markIndex < r.markedTree.1.1 := by
  rw [r.markedTree_size]
  have := r.markIndex_le_sideSize
  omega

private def SpineRecord.pointed {s : Bool} (r : SpineRecord s) : PointedFittingTree s :=
  ⟨(r.markedTree, r.markIndex), r.markIndex_lt_markedTree⟩

private theorem SpineRecord.pointed_injective (s : Bool) :
    Injective (SpineRecord.pointed (s := s)) := by
  intro a
  induction a with
  | stop s =>
    intro b h
    cases b with
    | stop => rfl
    | step root tail =>
      have he := congrArg (fun p : PointedFittingTree s => p.1.1.1.1) h
      have hp := rootRecord_sideSize_pos root
      change (SpineRecord.stop s).markedTree.1.1 = (SpineRecord.step root tail).markedTree.1.1 at he
      rw [SpineRecord.markedTree_size, SpineRecord.markedTree_size] at he
      change 1 = 1 + (root.sideSize + tail.sideSize) at he
      omega
  | @step s root tail ih =>
    intro b h
    cases b with
    | stop =>
      have he := congrArg (fun p : PointedFittingTree s => p.1.1.1.1) h
      have hp := rootRecord_sideSize_pos root
      change (SpineRecord.step root tail).markedTree.1.1 = (SpineRecord.stop s).markedTree.1.1 at he
      rw [SpineRecord.markedTree_size, SpineRecord.markedTree_size] at he
      change 1 + (root.sideSize + tail.sideSize) = 1 at he
      omega
    | step root' tail' =>
      have ht := congrArg (fun p : PointedFittingTree s => p.1.1.1) h
      have hi := congrArg (fun p : PointedFittingTree s => p.1.2) h
      change listLeaves root.before + tail.markIndex = listLeaves root'.before + tail'.markIndex at hi
      have ht' :
          root.fill tail.markedTree.1 ((fittingTree_child_iff s _).1 tail.markedTree.2) =
            root'.fill tail'.markedTree.1 ((fittingTree_child_iff s _).1 tail'.markedTree.2) :=
        Subtype.ext ht
      have he := congrArg (fun t : CanonicalRoot s => childrenFor s t.1.2) ht'
      simp only [RootRecord.fill_children] at he
      have h₀ := tail.markIndex_lt_markedTree
      have h₁ := tail'.markIndex_lt_markedTree
      obtain ⟨hb, hc, ha⟩ := pointed_split_unique root.before root'.before
        tail.markedTree.1 tail'.markedTree.1 root.after root'.after
        (listLeaves root.before + tail.markIndex) he (by omega) (by omega) (by omega) (by omega)
      have hr := rootRecord_ext_sides hb ha
      subst root'
      have hmark : tail.markIndex = tail'.markIndex := by omega
      have hd : tail = tail' := ih (Subtype.ext (Prod.ext (Subtype.ext hc) hmark))
      subst tail'
      rfl

private theorem SpineRecord.pointed_surjective (s : Bool) :
    Function.Surjective (SpineRecord.pointed (s := s)) := by
  suffices hs : ∀ n, ∀ s : Bool, ∀ t : FittingTree s, t.1.1 = n → ∀ i, i < n →
      ∃ r : SpineRecord s, r.markedTree = t ∧ r.markIndex = i by
    rintro ⟨⟨t, i⟩, hi⟩
    obtain ⟨r, ht, hi'⟩ := hs t.1.1 s t rfl i hi
    exact ⟨r, Subtype.ext (Prod.ext ht hi')⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro s t ht i hi
    by_cases hz : rootKind t.1.2 = none
    · have he := fittingTree_eq_leaf_of_none t hz
      subst t
      change 1 = n at ht
      subst n
      exact ⟨.stop s, rfl, by change 0 = i; omega⟩
    · let tRoot : CanonicalRoot s := ⟨t.1, t.2.1, t.2.2.resolve_right hz⟩
      let node := nodeEquiv s tRoot
      have hsize : listLeaves node.children = n := (nodeEquiv_size s tRoot).trans ht
      obtain ⟨before, child, after, hsplit, hi₀, hi₁⟩ :=
        pointed_split_exists node.children i (hsize ▸ hi)
      have hc : child ∈ node.children := by rw [hsplit]; simp
      have hcfit : Fits (!s) child := (fittingTree_child_iff s child).2 (node.alternating child hc)
      have hcsize : child.1 < n := (node.child_size_lt child hc).trans_le (le_of_eq hsize)
      let u : FittingTree (!s) := ⟨child, hcfit⟩
      have hSide : before ≠ [] ∨ after ≠ [] := by
        by_contra! hzero
        have harity := node.arity
        rw [hsplit, hzero.1, hzero.2] at harity
        simp at harity
      let r : RootRecord s :=
        ⟨before, after, hSide, fun a ha => node.alternating a (by
          rw [hsplit, List.mem_append, List.mem_cons]
          rcases List.mem_append.mp ha with hb | ht
          · exact Or.inl hb
          · exact Or.inr (Or.inr ht))⟩
      obtain ⟨v, hv, hi'⟩ := ih child.1 hcsize (!s) u rfl (i - listLeaves before) (by omega)
      refine ⟨.step r v, ?_, ?_⟩
      · have he : r.fillNode child (node.alternating child hc) = node := NodeData.ext hsplit.symm
        apply Subtype.ext
        change (r.fill v.markedTree.1 ((fittingTree_child_iff s _).1 v.markedTree.2)).1 = t.1
        rw [hv]
        change ((nodeEquiv s).symm (r.fillNode child (node.alternating child hc))).1 = t.1
        rw [he, Equiv.symm_apply_apply]
      · change listLeaves before + v.markIndex = i
        rw [hi']
        omega

def pointedFittingTreeEquiv (s : Bool) : SpineRecord s ≃ PointedFittingTree s :=
  ofBijective _ ⟨SpineRecord.pointed_injective s, SpineRecord.pointed_surjective s⟩

private def pointOffset (t : PackedTree) (i : ℕ) (hi : i < t.1) : ℤ :=
  (t.2.toPerm ⟨i, hi⟩ : ℤ) - i

def PointedFittingTree.displacement {s : Bool} (p : PointedFittingTree s) : ℤ :=
  pointOffset p.1.1.1 p.1.2 p.2

private theorem pointOffset_glue_left (s : Bool) (a b : PackedTree) (i : ℕ)
    (hi : i < a.1) (h : i < (glue s a b).1) :
    pointOffset (glue s a b) i h =
      pointOffset a i hi + (if s then 0 else (b.1 : ℤ)) := by
  cases s with
  | false =>
    change ((skewSum a.2.toPerm b.2.toPerm) ((⟨i, hi⟩ : Fin a.1).castAdd b.1) : ℤ) - i =
      ((a.2.toPerm ⟨i, hi⟩ : Fin a.1) : ℤ) - i + b.1
    rw [skewSum_left_val, cast_add]
    ring
  | true =>
    change ((directSum a.2.toPerm b.2.toPerm) ((⟨i, hi⟩ : Fin a.1).castAdd b.1) : ℤ) - i =
      ((a.2.toPerm ⟨i, hi⟩ : Fin a.1) : ℤ) - i + 0
    rw [directSum_left, Fin.val_castAdd, add_zero]

private theorem pointOffset_glue_right (s : Bool) (a b : PackedTree) (i : ℕ)
    (hi : i < b.1) (h : a.1 + i < (glue s a b).1) :
    pointOffset (glue s a b) (a.1 + i) h =
      pointOffset b i hi - (if s then 0 else (a.1 : ℤ)) := by
  cases s with
  | false =>
    change ((skewSum a.2.toPerm b.2.toPerm) ((⟨i, hi⟩ : Fin b.1).natAdd a.1) : ℤ) -
      ((a.1 + i : ℕ) : ℤ) = ((b.2.toPerm ⟨i, hi⟩ : Fin b.1) : ℤ) - i - a.1
    rw [skewSum_right_val, cast_add]
    ring
  | true =>
    change ((directSum a.2.toPerm b.2.toPerm) ((⟨i, hi⟩ : Fin b.1).natAdd a.1) : ℤ) -
      ((a.1 + i : ℕ) : ℤ) = ((b.2.toPerm ⟨i, hi⟩ : Fin b.1) : ℤ) - i - 0
    rw [directSum_right, Fin.val_natAdd, cast_add, cast_add]
    ring

private theorem fuseRight_pointOffset (s : Bool) (before : List PackedTree)
    (child : PackedTree) (after : List PackedTree) {t : PackedTree}
    (hAlt : ∀ a ∈ before ++ child :: after, a.2.leftIndecomposable ∧ rootKind a.2 ≠ some s)
    (hf : fuseRight s (before ++ child :: after) = some t) (i : ℕ)
    (hi : i < child.1) (hj : listLeaves before + i < t.1) :
    pointOffset t (listLeaves before + i) hj =
      pointOffset child i hi +
        (if s then 0 else (listLeaves after : ℤ) - listLeaves before) := by
  induction before generalizing t with
  | nil =>
    cases after with
    | nil =>
      simp only [List.nil_append, fuseRight, Option.elim_none, Option.some.injEq] at hf
      subst t
      simp [listLeaves]
    | cons a after =>
      obtain ⟨u, hu⟩ : ∃ u, fuseRight s (a :: after) = some u := by
        simp [fuseRight]
      have huSize : u.1 = listLeaves (a :: after) := (fuseRight_properties s _
        (fun b hb => hAlt b (List.mem_cons_of_mem _ hb)) hu).2.1
      change some ((fuseRight s (a :: after)).elim child (glue s child)) = some t at hf
      rw [hu, Option.elim_some, Option.some.injEq] at hf
      subst t
      simp only [listLeaves_nil, zero_add, Nat.cast_zero, sub_zero] at hj ⊢
      rw [pointOffset_glue_left s child u i hi hj, huSize]
  | cons a before ih =>
    obtain ⟨u, hu⟩ : ∃ u, fuseRight s (before ++ child :: after) = some u := by
      cases before <;> simp [fuseRight]
    have hAlt' (b : PackedTree) (hb : b ∈ before ++ child :: after) :
        b.2.leftIndecomposable ∧ rootKind b.2 ≠ some s :=
      hAlt b (List.mem_cons_of_mem _ hb)
    have huSize : u.1 = listLeaves (before ++ child :: after) :=
      (fuseRight_properties s _ hAlt' hu).2.1
    have huPos : listLeaves before + i < u.1 := by
      rw [huSize, listLeaves_append, listLeaves_cons]
      omega
    simp only [List.cons_append, fuseRight, hu, Option.elim_some, Option.some.injEq] at hf
    subst t
    simp only [listLeaves_cons, Nat.add_assoc] at hj ⊢
    rw [pointOffset_glue_right s a u (listLeaves before + i) huPos hj, ih hAlt' hu huPos]
    cases s <;> simp only [Bool.false_eq_true, if_true, if_false, cast_add] <;> ring

private theorem rootRecord_pointOffset {s : Bool} (r : RootRecord s) (child : PackedTree)
    (hfit : child.2.leftIndecomposable ∧ rootKind child.2 ≠ some s)
    (i : ℕ) (hi : i < child.1) (hj : listLeaves r.before + i < (r.fill child hfit).1.1) :
    pointOffset (r.fill child hfit).1 (listLeaves r.before + i) hj =
      pointOffset child i hi + (if s then 0 else (listLeaves r.after : ℤ) - listLeaves r.before) :=
  fuseRight_pointOffset s r.before child r.after (r.fillNode child hfit).alternating
    (fuse_ofNodeData s (r.fillNode child hfit)) i hi hj

private theorem childTarget_eq_sub_sideOffset {s : Bool} (r : RootRecord s) (x : ℤ) :
    r.childTarget x = x - (if s then 0 else (listLeaves r.after : ℤ) - listLeaves r.before) := by
  cases s with
  | false =>
    rw [r.skew_childTarget_eq_add_displacement]
    change x + ((listLeaves r.before : ℤ) - listLeaves r.after) =
      x - ((listLeaves r.after : ℤ) - listLeaves r.before)
    ring
  | true => simp [RootRecord.childTarget]

private theorem pointed_bottomTarget {s : Bool} (r : SpineRecord s) (x : ℤ) :
    r.bottomTarget x = x - r.pointed.displacement := by
  induction r generalizing x with
  | stop s =>
    change x = x - pointOffset (fittingLeaf s).1 0 (by change 0 < 1; decide)
    simp [fittingLeaf, pointOffset, SignedBinaryTree.toPerm]
  | @step s root tail ih =>
    have hfit := (fittingTree_child_iff s _).1 tail.markedTree.2
    have hIndex :
        listLeaves root.before + tail.markIndex < (root.fill tail.markedTree.1 hfit).1.1 :=
      SpineRecord.markIndex_lt_markedTree (.step root tail)
    change tail.bottomTarget (root.childTarget x) =
      x - pointOffset (root.fill tail.markedTree.1 hfit).1
        (listLeaves root.before + tail.markIndex) hIndex
    have he := rootRecord_pointOffset root _ hfit _ tail.markIndex_lt_markedTree hIndex
    rw [ih, childTarget_eq_sub_sideOffset, he]
    change _ - pointOffset tail.markedTree.1 tail.markIndex _ = _
    ring

theorem pointedFittingTreeEquiv_bottomTarget {s : Bool} (r : SpineRecord s) (x : ℤ) :
    r.bottomTarget x = x - (pointedFittingTreeEquiv s r).displacement :=
  pointed_bottomTarget r x

theorem pointedFittingTreeEquiv_size {s : Bool} (r : SpineRecord s) :
    (pointedFittingTreeEquiv s r).1.1.1.1 = 1 + r.sideSize := r.markedTree_size

end SeparableSource.SchroederChildren

end
end Item38_SchroederPointedTree

section Item38_SeparableUpper

noncomputable section
open Filter
open scoped BigOperators Classical Topology

namespace SeparableSource.SchroederChildren

def SpineRecord.depth : {positive : Bool} → SpineRecord positive → ℕ
  | _, .stop _ => 0
  | _, .step _ tail => tail.depth + 1

private theorem strict_mark_unique {α : Type*} (size : α → ℕ)
    {before after before' after' : List α} {a a' : α}
    (he : before ++ a :: after = before' ++ a' :: after')
    (ha : ∀ x ∈ before ++ after, size x < size a)
    (ha' : ∀ x ∈ before' ++ after', size x < size a') :
    before = before' ∧ a = a' ∧ after = after' := by
  induction before generalizing before' with
  | nil =>
    cases before' with
    | nil =>
      obtain ⟨h, h'⟩ := List.cons.inj he
      exact ⟨rfl, h, h'⟩
    | cons x xs =>
      obtain ⟨h, h'⟩ := List.cons.inj he
      have hl := ha' a (by simp [h])
      have hr := ha a' (by rw [List.nil_append, h']; simp)
      omega
  | cons x xs ih =>
    cases before' with
    | nil =>
      obtain ⟨h, h'⟩ := List.cons.inj he
      have hl := ha a' (by simp [← h])
      have hr := ha' a (by rw [List.nil_append, ← h']; simp)
      omega
    | cons y ys =>
      obtain ⟨h, h'⟩ := List.cons.inj he
      obtain ⟨hxs, ha, ht⟩ := ih h'
        (fun z hz => ha z (List.mem_cons_of_mem _ hz))
        (fun z hz => ha' z (List.mem_cons_of_mem _ hz))
      exact ⟨by rw [h, hxs], ha, ht⟩

theorem SpineRecord.unique_of_followsLargest {positive : Bool}
    (a b : SpineRecord positive) (ta : FittingTree a.bottomSign)
    (tb : FittingTree b.bottomSign) (hd : a.depth = b.depth)
    (ha : a.followsLargest ta) (hb : b.followsLargest tb)
    (hfill : a.fill ta = b.fill tb) : a = b := by
  induction a with
  | stop p =>
    cases b with
    | stop => rfl
    | step root tail => simp [SpineRecord.depth] at hd
  | @step positive ra a ih =>
    cases b with
    | stop => simp [SpineRecord.depth] at hd
    | step rb b =>
      change (∀ x ∈ ra.before ++ ra.after, x.1 < (a.fill ta).1.1) ∧ a.followsLargest ta at ha
      change (∀ x ∈ rb.before ++ rb.after, x.1 < (b.fill tb).1.1) ∧ b.followsLargest tb at hb
      have he := congrArg (fun t : FittingTree positive => childrenFor positive t.1.2) hfill
      change childrenFor positive (ra.fill (a.fill ta).1 _).1.2 =
        childrenFor positive (rb.fill (b.fill tb).1 _).1.2 at he
      rw [ra.fill_children, rb.fill_children] at he
      obtain ⟨hbefore, hchild, hafter⟩ := strict_mark_unique Sigma.fst he ha.1 hb.1
      have hroot : ra = rb := by
        cases ra
        cases rb
        simp_all only
      have htail : a = b := ih b ta tb (by simpa [SpineRecord.depth] using hd)
        ha.2 hb.2 (Subtype.ext hchild)
      rw [hroot, htail]

abbrev SignedPerm (positive : Bool) (n : ℕ) :=
  {p : Perm (Fin n) // Separable p ∧ signCut positive p}

private abbrev Terminal {positive : Bool} (record : SpineRecord positive) (n : ℕ) :=
  {t : FittingTree record.bottomSign // t.1.1 = n - record.sideSize}

private def completeAt {positive : Bool} (record : SpineRecord positive) (n : ℕ)
    (hsize : record.sideSize ≤ n) (t : Terminal record n) :
    {u : FittingTree positive // u.1.1 = n} :=
  ⟨record.fill t.1, by rw [record.fill_size, t.2, Nat.sub_add_cancel hsize]⟩

private theorem fittingPermEquiv_miss {n : ℕ} (hn : 2 ≤ n) (positive : Bool)
    (t : {u : FittingTree positive // u.1.1 = n}) (d : ℤ) :
    miss (fittingPermEquiv hn positive t).1 d ↔ miss t.1.1.2.toPerm d := by
  obtain ⟨⟨⟨k, t⟩, ht⟩, e⟩ := t
  change k = n at e
  subst k
  rfl

theorem finite_hit_count {positive : Bool} {n : ℕ} (hn : 2 ≤ n) (depth : ℕ)
    (records : Finset (SpineRecord positive))
    (hdepth : ∀ r ∈ records, r.depth = depth)
    (hsize : ∀ r ∈ records, r.sideSize < n - r.sideSize ∧ 2 ≤ n - r.sideSize)
    (hhit : ∀ r ∈ records, ¬ r.directSidesMiss 0) :
    (∑ r ∈ records, card (SignedPerm r.bottomSign (n - r.sideSize))) ≤
      card {p : SignedPerm positive n // ¬ miss p.1 0} := by
  classical
  let : ∀ r : {r // r ∈ records}, Fintype (Terminal r.1 n) := fun r =>
    Fintype.ofEquiv _ (fittingPermEquiv (hsize r.1 r.2).2 r.1.bottomSign).symm
  let complete (r : {r // r ∈ records}) (t : Terminal r.1 n) :=
    completeAt r.1 n (by have := (hsize r.1 r.2).1; omega) t
  let fill : (Σ r : {r // r ∈ records}, Terminal r.1 n) →
      {p : SignedPerm positive n // ¬ miss p.1 0} := fun x =>
    ⟨fittingPermEquiv hn positive (complete x.1 x.2), by
      intro hm
      have hf := (fittingPermEquiv_miss hn positive (complete x.1 x.2) 0).1 hm
      have hinside : |(0 : ℤ)| + (x.1.1.sideSize : ℤ) ≤ (x.2.1.1.1 : ℤ) := by
        have hs := (hsize x.1.1 x.1.2).1
        have hterm := x.2.2
        simp only [abs_zero, zero_add]
        exact_mod_cast (show x.1.1.sideSize ≤ x.2.1.1.1 by omega)
      have hm' : miss (x.1.1.fill x.2.1).1.2.toPerm 0 := hf
      exact hhit x.1.1 x.1.2 ((x.1.1.fill_miss_iff_of_interior x.2.1 0 hinside).1 hm').1⟩
  have hinj : Injective fill := by
    rintro ⟨r, t⟩ ⟨s, u⟩ eq
    have hf := (fittingPermEquiv hn positive).injective (congrArg val eq)
    have hfilled : r.1.fill t.1 = s.1.fill u.1 := congrArg val hf
    have ht : r.1.sideSize < t.1.1.1 := by rw [t.2]; exact (hsize r.1 r.2).1
    have hu : s.1.sideSize < u.1.1.1 := by rw [u.2]; exact (hsize s.1 s.2).1
    have hrec : r = s := Subtype.ext (r.1.unique_of_followsLargest s.1 t.1 u.1
      ((hdepth r.1 r.2).trans (hdepth s.1 s.2).symm)
      (r.1.followsLargest_of_sideSize_lt t.1 ht)
      (s.1.followsLargest_of_sideSize_lt u.1 hu) hfilled)
    subst s
    have hterminal : t = u := Subtype.ext (r.1.fill_injective hfilled)
    cases hterminal
    rfl
  have hcount := Fintype.card_le_of_injective fill hinj
  rw [Fintype.card_sigma, ← Nat.card_eq_fintype_card] at hcount
  have hfiber (r : {r // r ∈ records}) : Fintype.card (Terminal r.1 n) =
      card (SignedPerm r.1.bottomSign (n - r.1.sideSize)) := by
    rw [← Nat.card_eq_fintype_card]
    exact card_congr (fittingPermEquiv (hsize r.1 r.2).2 r.1.bottomSign)
  simp_rw [hfiber] at hcount
  rwa [← Finset.sum_attach records, Finset.attach_eq_univ]

def signedMiss (positive : Bool) (n : ℕ) : ℝ :=
  if positive then directQ n 0 else skewQ n 0

private theorem signedMiss_eq (positive : Bool) (n : ℕ) : signedMiss positive n =
    (card {p : SignedPerm positive n // miss p.1 0} : ℝ) /
      (card (SignedPerm positive n) : ℝ) := by
  let e : {p : SignedPerm positive n // miss p.1 0} ≃
      {p : Perm (Fin n) // (Separable p ∧ miss p 0) ∧ signCut positive p} :=
    { toFun := fun p => ⟨p.1.1, ⟨p.1.2.1, p.2⟩, p.1.2.2⟩
      invFun := fun p => ⟨⟨p.1, p.2.1.1, p.2.2⟩, p.2.1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [card_congr e]
  cases positive <;> rfl

theorem signedMiss_le_of_hit_records {positive : Bool} {n : ℕ} (hn : 2 ≤ n) (depth : ℕ)
    (records : Finset (SpineRecord positive))
    (hdepth : ∀ r ∈ records, r.depth = depth)
    (hsize : ∀ r ∈ records, r.sideSize < n - r.sideSize ∧ 2 ≤ n - r.sideSize)
    (hhit : ∀ r ∈ records, ¬ r.directSidesMiss 0) :
    signedMiss positive n ≤ 1 - ∑ r ∈ records,
      (card (SignedPerm r.bottomSign (n - r.sideSize)) : ℝ) /
        (card (SignedPerm positive n) : ℝ) := by
  classical
  have hcard := card_congr (Equiv.sumCompl (fun p : SignedPerm positive n => miss p.1 0))
  rw [Nat.card_sum] at hcard
  have hc := finite_hit_count hn depth records hdepth hsize hhit
  rw [signedMiss_eq, ← sum_div]
  by_cases h : card (SignedPerm positive n) = 0
  · simp only [h, Nat.cast_zero, div_zero, sub_zero, zero_le_one]
  · have hpos : (0 : ℝ) < card (SignedPerm positive n) := by
      exact_mod_cast Nat.pos_of_ne_zero h
    rw [le_sub_iff_add_le, ← add_div, div_le_iff₀ hpos, one_mul]
    exact_mod_cast (show card {p : SignedPerm positive n // miss p.1 0} +
      (∑ r ∈ records, card (SignedPerm r.bottomSign (n - r.sideSize))) ≤
      card (SignedPerm positive n) by omega)

def criticalRadius : ℝ := 3 - 2 * Real.sqrt 2

def sizeError (ε : ℝ) (n : ℕ) : ℝ := (n : ℝ) ^ (-ε)

structure CowanPrefixInputs (β ε : ℝ) where
  tailConstant : ℝ
  survivalConstant : ℝ
  tail_nonneg : 0 ≤ tailConstant
  survival_nonneg : 0 ≤ survivalConstant
  depth : ℕ → ℕ
  records (positive : Bool) (n : ℕ) : Finset (SpineRecord positive)
  fixedDepth : ∀ positive n r, r ∈ records positive n → r.depth = depth n
  eligible : ∀ positive n r, r ∈ records positive n → r.sideSize ≤ n / 4
  coverage : ∀ᶠ n : ℕ in atTop, ∀ positive,
    1 - tailConstant * sizeError ε n ≤
      ∑ r ∈ records positive n, criticalRadius ^ r.sideSize
  survival : ∀ᶠ n : ℕ in atTop, ∀ positive,
    (∑ r ∈ (records positive n).filter (fun r => r.directSidesMiss 0),
      criticalRadius ^ r.sideSize) ≤ survivalConstant * (log n) ^ (-β)

structure CowanUpperInputs (β ε : ℝ) extends CowanPrefixInputs β ε where
  ratioConstant : ℝ
  ratio_nonneg : 0 ≤ ratioConstant
  countRatio : ∀ᶠ n : ℕ in atTop, ∀ positive r, r ∈ records positive n →
    (1 - ratioConstant * sizeError ε n) * criticalRadius ^ r.sideSize ≤
      (card (SignedPerm r.bottomSign (n - r.sideSize)) : ℝ) /
        (card (SignedPerm positive n) : ℝ)

private theorem sizeError_tendsto {ε : ℝ} (hε : 0 < ε) :
    Tendsto (sizeError ε) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop hε).comp tendsto_natCast_atTop_atTop

theorem actual_upper_of_prefix_estimates {β ε : ℝ} (hε : 0 < ε) (input : CowanUpperInputs β ε) :
    ∀ᶠ n : ℕ in atTop, q n 0 ≤ input.survivalConstant * (log n) ^ (-β) +
      (input.tailConstant + input.ratioConstant) * sizeError ε n := by
  have hlossLimit : Tendsto (fun n => input.ratioConstant * sizeError ε n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (sizeError_tendsto hε).const_mul input.ratioConstant
  have hsmall := hlossLimit.eventually_lt_const (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [eventually_ge_atTop (4 : ℕ), input.coverage, input.survival, input.countRatio,
    hsmall] with n hn hcoverage hsurvival hratio hsmall
  let tail := input.tailConstant * sizeError ε n
  let loss := input.ratioConstant * sizeError ε n
  let survival := input.survivalConstant * (log n) ^ (-β)
  have htail : 0 ≤ tail := mul_nonneg input.tail_nonneg (rpow_nonneg (by positivity) _)
  have hloss : 0 ≤ loss := mul_nonneg input.ratio_nonneg (rpow_nonneg (by positivity) _)
  have hlog : 0 ≤ log (n : ℝ) := log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have hsurv : 0 ≤ survival := mul_nonneg input.survival_nonneg (rpow_nonneg hlog _)
  have hfactor : 0 ≤ 1 - loss := sub_nonneg.mpr hsmall.le

  have signed (positive : Bool) : signedMiss positive n ≤ survival + tail + loss := by
    let records := input.records positive n
    let hits := records.filter (fun r => ¬ r.directSidesMiss 0)
    let weight (r : SpineRecord positive) : ℝ := criticalRadius ^ r.sideSize
    have hparts := Finset.sum_filter_add_sum_filter_not records
      (fun r => r.directSidesMiss 0) weight
    have hhitWeight : 1 - tail - survival ≤ ∑ r ∈ hits, weight r := by
      have hcovered := hcoverage positive
      have hsafe := hsurvival positive
      change 1 - tail ≤ ∑ r ∈ records, weight r at hcovered
      change (∑ r ∈ records.filter (fun r => r.directSidesMiss 0), weight r) ≤
        survival at hsafe
      change (∑ r ∈ records.filter (fun r => r.directSidesMiss 0), weight r) +
        (∑ r ∈ hits, weight r) = ∑ r ∈ records, weight r at hparts
      linarith
    have hmember {r} (hr : r ∈ hits) : r ∈ records := (mem_filter.mp hr).1
    have hfinite := signedMiss_le_of_hit_records (by omega : 2 ≤ n) (input.depth n) hits
      (fun r hr => input.fixedDepth positive n r (hmember hr))
      (fun r hr => by have hs := input.eligible positive n r (hmember hr); omega)
      (fun _ hr => (mem_filter.mp hr).2)
    have hsum : (1 - loss) * (∑ r ∈ hits, weight r) ≤ ∑ r ∈ hits,
        (card (SignedPerm r.bottomSign (n - r.sideSize)) : ℝ) /
          (card (SignedPerm positive n) : ℝ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun r hr => hratio positive r (hmember hr)
    calc
      signedMiss positive n ≤ _ := hfinite
      _ ≤ 1 - (1 - loss) * (∑ r ∈ hits, weight r) := sub_le_sub_left hsum _
      _ ≤ 1 - (1 - loss) * (1 - tail - survival) :=
        sub_le_sub_left (mul_le_mul_of_nonneg_left hhitWeight hfactor) _
      _ ≤ survival + tail + loss := by
        nlinarith [mul_nonneg hloss htail, mul_nonneg hloss hsurv]

  have hd : directQ n 0 ≤ survival + tail + loss := signed true
  have hs : skewQ n 0 ≤ survival + tail + loss := signed false
  rw [signed_average (by omega : 2 ≤ n)]
  have havg : (directQ n 0 + skewQ n 0) / 2 ≤ survival + tail + loss := by linarith
  convert havg using 1
  dsimp [survival, tail, loss, sizeError]
  ring

private theorem log_mul_sizeError_tendsto {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => log n * sizeError ε n) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_atTop hε).tendsto_div_nhds_zero.comp (tendsto_natCast_atTop_atTop :
      Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  refine h.congr' (Eventually.of_forall fun n => ?_)
  change log (n : ℝ) / (n : ℝ) ^ ε = log n * sizeError ε n
  rw [sizeError, rpow_neg (by positivity), div_eq_mul_inv]

private theorem log_mul_survival_tendsto {β : ℝ} (hβ : 1 < β) :
    Tendsto (fun n : ℕ => log n * (log n) ^ (-β)) atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (sub_pos.mpr hβ)).comp log_nat_atTop
  refine h.congr' ?_
  filter_upwards [log_nat_atTop.eventually_gt_atTop 0] with n hn
  change (log n) ^ (-(β - 1)) = log n * (log n) ^ (-β)
  rw [show -(β - 1) = 1 + -β by ring, rpow_add hn, rpow_one]

theorem excludes_cowan_of_prefix_estimates {β ε : ℝ} (hβ : 1 < β) (hε : 0 < ε)
    (input : CowanUpperInputs β ε) :
    Tendsto (fun n : ℕ => log n * q n 0) atTop (𝓝 0) ∧
      ¬ PositiveLogLaw ∧ ¬ ExactLogLaw := by
  have hu := (log_mul_survival_tendsto hβ).const_mul input.survivalConstant
  have he := (log_mul_sizeError_tendsto hε).const_mul (input.tailConstant + input.ratioConstant)
  have hcombined : Tendsto (fun n : ℕ => log n *
      (input.survivalConstant * (log n) ^ (-β) +
        (input.tailConstant + input.ratioConstant) * sizeError ε n)) atTop (𝓝 0) := by
    have ha := hu.add he
    simp only [mul_zero, add_zero] at ha
    refine ha.congr (fun n => ?_)
    ring
  have hlim : Tendsto (fun n : ℕ => log n * q n 0) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hcombined
    · filter_upwards [log_nat_atTop.eventually_ge_atTop 0] with n hn
      exact mul_nonneg hn (q_mem_unit n 0).1
    · filter_upwards [log_nat_atTop.eventually_ge_atTop 0, actual_upper_of_prefix_estimates hε input]
        with n hn hq
      exact mul_le_mul_of_nonneg_left hq hn
  refine ⟨hlim, ?_, ?_⟩
  · rintro ⟨C, hC, hC'⟩
    exact hC.ne (tendsto_nhds_unique hlim hC')
  · intro hC
    exact cowanConstant_pos.ne (tendsto_nhds_unique hlim hC)

end SeparableSource.SchroederChildren

end
end Item38_SeparableUpper

section Item38_SchroederRecordCutoff

noncomputable section
open scoped BigOperators ENNReal
open Filter

namespace SeparableSource.SchroederChildren

def criticalWeight (n : ℕ) : ℝ≥0∞ := ofReal criticalRadius ^ n

def thirdPower (n : ℕ) : ℝ≥0∞ := ofReal ((n : ℝ) ^ (1 / 3 : ℝ))

private theorem radius_pos' : 0 < criticalRadius := SeparableSize.radius_bounds.1
private theorem radius_le_one' : criticalRadius ≤ 1 :=
  SeparableSize.radius_bounds.2.le.trans (by norm_num)

theorem thirdPower_add_le (a b : ℕ) :
    thirdPower (a + b) ≤ thirdPower a + thirdPower b := by
  unfold thirdPower
  rw [cast_add, ← ofReal_add (by positivity) (by positivity)]
  exact ofReal_le_ofReal (Real.rpow_add_le_add_rpow
    (by positivity) (by positivity) (by norm_num) (by norm_num))

theorem criticalWeight_add (a b : ℕ) :
    criticalWeight (a + b) = criticalWeight a * criticalWeight b :=
  pow_add _ _ _

private theorem criticalWeight_toReal (n : ℕ) :
    (criticalWeight n).toReal = criticalRadius ^ n := by
  simp [criticalWeight, toReal_ofReal radius_pos'.le]

private theorem tsum_prod_mul {α β : Type*} (f : α → ℝ≥0∞) (g : β → ℝ≥0∞) :
    (∑' p : α × β, f p.1 * g p.2) = (∑' a, f a) * ∑' b, g b := by
  rw [tsum_prod' (f := fun p : α × β => f p.1 * g p.2)]
  simp_rw [ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_mul_right]

abbrev Layer (s : Bool) (h : ℕ) := {r : SpineRecord s // r.depth = h}

def nextLayer (s : Bool) (h : ℕ) : RootRecord s × Layer (!s) h ≃ Layer s (h + 1) where
  toFun p := ⟨.step p.1 p.2.1, by simp [SpineRecord.depth, p.2.2]⟩
  invFun := fun ⟨r, hr⟩ => match r with
    | .stop _ => False.elim (by simp [SpineRecord.depth] at hr)
    | .step root tail => (root, ⟨tail, Nat.succ.inj hr⟩)
  left_inv := by rintro ⟨root, ⟨tail, ht⟩⟩; rfl
  right_inv := by
    rintro ⟨r, hr⟩
    cases r with
    | stop _ => simp [SpineRecord.depth] at hr
    | step root tail => rfl

private instance (s : Bool) : Unique (Layer s 0) where
  default := ⟨.stop s, rfl⟩
  uniq := by
    rintro ⟨r, hr⟩
    cases r with
    | stop _ => rfl
    | step root tail => simp [SpineRecord.depth] at hr

theorem layer_normalized
    (root : ∀ s : Bool, (∑' r : RootRecord s, criticalWeight r.sideSize) = 1)
    (s : Bool) (h : ℕ) : (∑' r : Layer s h, criticalWeight r.1.sideSize) = 1 := by
  induction h generalizing s with
  | zero =>
    rw [tsum_fintype, Fintype.sum_unique]
    change criticalWeight 0 = 1
    simp [criticalWeight]
  | succ h ih =>
    rw [← (nextLayer s h).tsum_eq]
    change (∑' p : RootRecord s × Layer (!s) h,
      criticalWeight (p.1.sideSize + p.2.1.sideSize)) = 1
    simp_rw [criticalWeight_add]
    rw [tsum_prod_mul (fun r : RootRecord s => criticalWeight r.sideSize)
      (fun r : Layer (!s) h => criticalWeight r.1.sideSize), root s, ih (!s), one_mul]

private theorem layer_moment
    (root : ∀ s : Bool, (∑' r : RootRecord s, criticalWeight r.sideSize) = 1)
    (M : ℝ≥0∞) (bound : ∀ s : Bool,
      (∑' r : RootRecord s, criticalWeight r.sideSize * thirdPower r.sideSize) ≤ M)
    (s : Bool) (h : ℕ) :
    (∑' r : Layer s h, criticalWeight r.1.sideSize * thirdPower r.1.sideSize) ≤ h * M := by
  induction h generalizing s with
  | zero =>
    rw [tsum_fintype, Fintype.sum_unique]
    have hd : (default : Layer s 0).1.sideSize = 0 := rfl
    rw [hd]
    norm_num [thirdPower]
  | succ h ih =>
    rw [← (nextLayer s h).tsum_eq]
    change (∑' p : RootRecord s × Layer (!s) h,
      criticalWeight (p.1.sideSize + p.2.1.sideSize) *
        thirdPower (p.1.sideSize + p.2.1.sideSize)) ≤ (↑(h + 1) : ℝ≥0∞) * M
    let f := fun p : RootRecord s × Layer (!s) h =>
      (criticalWeight p.1.sideSize * thirdPower p.1.sideSize) * criticalWeight p.2.1.sideSize
    let g := fun p : RootRecord s × Layer (!s) h =>
      criticalWeight p.1.sideSize * (criticalWeight p.2.1.sideSize * thirdPower p.2.1.sideSize)
    have hfirst : (∑' p, f p) ≤ M := by
      rw [show (∑' p, f p) = _ from tsum_prod_mul
        (fun r : RootRecord s => criticalWeight r.sideSize * thirdPower r.sideSize)
        (fun r : Layer (!s) h => criticalWeight r.1.sideSize), layer_normalized root (!s) h, mul_one]
      exact bound s
    have hsecond : (∑' p, g p) ≤ h * M := by
      rw [show (∑' p, g p) = _ from tsum_prod_mul
        (fun r : RootRecord s => criticalWeight r.sideSize)
        (fun r : Layer (!s) h => criticalWeight r.1.sideSize * thirdPower r.1.sideSize), root s, one_mul]
      exact ih (!s)
    refine (tsum_le_tsum (g := fun p => f p + g p) fun p => ?_).trans ?_
    · rw [criticalWeight_add]
      have hh := thirdPower_add_le p.1.sideSize p.2.1.sideSize
      calc
        _ ≤ (criticalWeight p.1.sideSize * criticalWeight p.2.1.sideSize) *
              (thirdPower p.1.sideSize + thirdPower p.2.1.sideSize) := by gcongr
        _ = _ := by dsimp [f, g]; ring
    · rw [tsum_add]
      simpa only [cast_add, cast_one, add_mul, one_mul, add_comm] using
        add_le_add hfirst hsecond

private theorem finite_layer_cutoff
    (root : ∀ s : Bool, (∑' r : RootRecord s, criticalWeight r.sideSize) = 1)
    (s : Bool) (h k : ℕ) : {r : Layer s h | r.1.sideSize ≤ k}.Finite := by
  refine (ENNReal.finite_const_le_of_tsum_ne_top (a := fun r : Layer s h =>
    criticalWeight r.1.sideSize) (by rw [layer_normalized root s h]; simp)
    (ε := criticalWeight k) (pow_ne_zero _ (ENNReal.ofReal_ne_zero_iff.mpr radius_pos'))).subset ?_
  intro r hr
  change (ofReal criticalRadius) ^ k ≤ (ofReal criticalRadius) ^ r.1.sideSize
  exact pow_le_pow_right_of_le_one' (ENNReal.ofReal_le_one.mpr radius_le_one') hr

private def cutoffLayer
    (root : ∀ s : Bool, (∑' r : RootRecord s, criticalWeight r.sideSize) = 1)
    (s : Bool) (h k : ℕ) : Finset (Layer s h) := (finite_layer_cutoff root s h k).toFinset

private theorem mem_cutoffLayer
    (root : ∀ s : Bool, (∑' r : RootRecord s, criticalWeight r.sideSize) = 1)
    (s : Bool) (h k : ℕ) (r : Layer s h) : r ∈ cutoffLayer root s h k ↔ r.1.sideSize ≤ k :=
  Set.Finite.mem_toFinset _

private theorem layer_discarded
    (root : ∀ s : Bool, (∑' r : RootRecord s, criticalWeight r.sideSize) = 1)
    {M : ℝ≥0∞} (hM : M ≠ ∞) (bound : ∀ s : Bool,
      (∑' r : RootRecord s, criticalWeight r.sideSize * thirdPower r.sideSize) ≤ M)
    (s : Bool) (h k : ℕ) :
    1 - (h : ℝ) * M.toReal / ((k + 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ) ≤
      ∑ r ∈ cutoffLayer root s h k, criticalRadius ^ r.1.sideSize := by
  let kept := cutoffLayer root s h k
  let bad := ∑' r : ↥((kept : Set (Layer s h))ᶜ), criticalWeight r.1.1.sideSize
  have hsplit : (∑ r ∈ kept, criticalWeight r.1.sideSize) + bad = 1 :=
    (ENNReal.sum_add_tsum_compl kept (fun r => criticalWeight r.1.sideSize)).trans
      (layer_normalized root s h)
  have hbad_le : bad ≤ 1 := hsplit ▸ le_add_self
  have hkeep_le : (∑ r ∈ kept, criticalWeight r.1.sideSize) ≤ 1 := hsplit ▸ le_self_add
  have hbad : bad ≠ ∞ := ne_top_of_le_ne_top one_ne_top hbad_le
  have hkeep : (∑ r ∈ kept, criticalWeight r.1.sideSize) ≠ ∞ :=
    ne_top_of_le_ne_top one_ne_top hkeep_le
  have hsplitR : (∑ r ∈ kept, criticalRadius ^ r.1.sideSize) + bad.toReal = 1 := by
    have he := congrArg toReal hsplit
    rw [toReal_add hkeep hbad, toReal_sum (fun r _ => by
      simp [criticalWeight])] at he
    simpa only [criticalWeight_toReal, toReal_one] using he
  have hmul : bad * thirdPower (k + 1) ≤ h * M := by
    refine le_trans ?_ (layer_moment root M bound s h)
    dsimp [bad]
    rw [← ENNReal.tsum_mul_right]
    apply summable.tsum_le_tsum_of_inj val val_injective
      (fun _ _ => zero_le) _ summable
    intro r
    have hr : ¬r.1.1.sideSize ≤ k := fun hk => r.2 ((mem_cutoffLayer root s h k r.1).2 hk)
    have he : (k + 1 : ℕ) ≤ r.1.1.sideSize := by omega
    have hthird : thirdPower (k + 1) ≤ thirdPower r.1.1.sideSize :=
      ofReal_le_ofReal (rpow_le_rpow (by positivity) (by exact_mod_cast he)
        (by norm_num : (0 : ℝ) ≤ 1 / 3))
    gcongr
  have hmR : bad.toReal * ((k + 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ) ≤ (h : ℝ) * M.toReal := by
    have he := (ENNReal.toReal_le_toReal (mul_ne_top hbad (by simp [thirdPower]))
      (mul_ne_top (by simp) hM)).2 hmul
    simpa only [toReal_mul, thirdPower, toReal_ofReal (by positivity :
      (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ)), toReal_natCast] using he
  have hpos : 0 < ((k + 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ) := by positivity
  have htail := (le_div_iff₀ hpos).2 hmR
  linarith

def cutoffRecords
    (root : ∀ s : Bool, (∑' r : RootRecord s, criticalWeight r.sideSize) = 1)
    (s : Bool) (h k : ℕ) : Finset (SpineRecord s) :=
  (cutoffLayer root s h k).map ⟨val, val_injective⟩

theorem mem_cutoffRecords
    (root : ∀ s : Bool, (∑' r : RootRecord s, criticalWeight r.sideSize) = 1)
    (s : Bool) (h k : ℕ) (r : SpineRecord s) :
    r ∈ cutoffRecords root s h k ↔ r.depth = h ∧ r.sideSize ≤ k := by
  rw [cutoffRecords, Finset.mem_map]
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact ⟨r.2, (mem_cutoffLayer root s h k r).1 hr⟩
  · rintro ⟨hh, hk⟩
    exact ⟨⟨r, hh⟩, (mem_cutoffLayer root s h k ⟨r, hh⟩).2 hk, rfl⟩

theorem cutoffRecords_coverage
    (root : ∀ s : Bool, (∑' r : RootRecord s, criticalWeight r.sideSize) = 1)
    {M : ℝ≥0∞} (hM : M ≠ ∞) (bound : ∀ s : Bool,
      (∑' r : RootRecord s, criticalWeight r.sideSize * thirdPower r.sideSize) ≤ M)
    (s : Bool) (h k : ℕ) :
    1 - (h : ℝ) * M.toReal / ((k + 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ) ≤
      ∑ r ∈ cutoffRecords root s h k, criticalRadius ^ r.sideSize := by
  rw [cutoffRecords, sum_map]
  exact layer_discarded root hM bound s h k

theorem summable_criticalSize_thirdMoment :
    Summable (fun n : ℕ => (smallSchroder n : ℝ) * criticalRadius ^ n * (n : ℝ) ^ (1 / 3 : ℝ)) := by
  rw [← summable_nat_add_iff 2]
  have hs : Summable (fun n : ℕ => (1 / 4 : ℝ) * (n : ℝ) ^ (-7 / 6 : ℝ)) :=
    (Real.summable_nat_rpow.mpr (by norm_num : (-7 / 6 : ℝ) < -1)).mul_left _
  apply ((summable_nat_add_iff 2).mpr hs).of_nonneg_of_le (fun _ => by positivity [radius_pos'])
  intro j
  let n := j + 2
  have hn : (0 : ℝ) < n := by positivity
  have hm : (n : ℝ) ^ (3 / 2 : ℝ) = (n : ℝ) * Real.sqrt n := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by ring, rpow_add hn, rpow_one, ← sqrt_eq_rpow]
  have hB := (SeparableSize.smallSchroder_size_bounds (n := n) (by dsimp [n]; omega)).2
  have hbound : (smallSchroder n : ℝ) * criticalRadius ^ n ≤ (1 / 4) * (n : ℝ) ^ (-3 / 2 : ℝ) := by
    rw [show (-3 / 2 : ℝ) = -(3 / 2) by ring, rpow_neg hn.le, ← div_eq_mul_inv,
      le_div_iff₀ (rpow_pos_of_pos hn _), hm, mul_comm]
    exact hB
  change (smallSchroder n : ℝ) * criticalRadius ^ n * (n : ℝ) ^ (1 / 3 : ℝ) ≤
    (1 / 4 : ℝ) * (n : ℝ) ^ (-7 / 6 : ℝ)
  refine (mul_le_mul_of_nonneg_right hbound (rpow_nonneg hn.le _)).trans_eq ?_
  rw [mul_assoc, ← rpow_add hn]
  norm_num

theorem cutoffRecords_polynomial_coverage
    (root : ∀ s : Bool, (∑' r : RootRecord s, criticalWeight r.sideSize) = 1)
    {M : ℝ≥0∞} (hM : M ≠ ∞) (bound : ∀ s : Bool,
      (∑' r : RootRecord s, criticalWeight r.sideSize * thirdPower r.sideSize) ≤ M)
    (s : Bool) {B : ℝ} {n h : ℕ} (hn : 0 < n) (hh : (h : ℝ) ≤ B * (n : ℝ) ^ (1 / 4 : ℝ)) :
    1 - (B * (4 : ℝ) ^ (1 / 3 : ℝ) * M.toReal) * sizeError (1 / 12) n ≤
      ∑ r ∈ cutoffRecords root s h (n / 4), criticalRadius ^ r.sideSize := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hcut : (n : ℝ) / 4 ≤ ((n / 4 + 1 : ℕ) : ℝ) := by
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 4)).2
    exact_mod_cast (by omega : n ≤ (n / 4 + 1) * 4)
  have hpos : (0 : ℝ) < (n : ℝ) / 4 := by positivity
  have hnum : 0 ≤ (B * (n : ℝ) ^ (1 / 4 : ℝ)) * M.toReal :=
    mul_nonneg ((cast_nonneg h).trans hh) toReal_nonneg
  have he : (h : ℝ) * M.toReal / ((n / 4 + 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ) ≤
      (B * (4 : ℝ) ^ (1 / 3 : ℝ) * M.toReal) * sizeError (1 / 12) n := by
    calc
      _ ≤ ((B * (n : ℝ) ^ (1 / 4 : ℝ)) * M.toReal) / ((n : ℝ) / 4) ^ (1 / 3 : ℝ) := by
        gcongr
      _ = _ := by
        rw [div_rpow hn'.le (by norm_num : (0 : ℝ) ≤ 4), div_div_eq_mul_div]
        have he' : (n : ℝ) ^ (1 / 4 : ℝ) / (n : ℝ) ^ (1 / 3 : ℝ) = sizeError (1 / 12) n := by
          rw [sizeError, ← Real.rpow_sub hn']
          norm_num
        rw [← he']
        ring
  exact (sub_le_sub_left he 1).trans (cutoffRecords_coverage root hM bound s h (n / 4))

end SeparableSource.SchroederChildren

end
end Item38_SchroederRecordCutoff

section Item38_SchroederUpperSurvival

noncomputable section
open scoped BigOperators Classical ENNReal

namespace SeparableSource.SchroederChildren

def logWeight (β constant : ℝ) (x : ℤ) : ℝ :=
  (log (2 + (x.natAbs : ℝ))) ^ β + constant

def prefixOffsetMass {positive : Bool} (records : Finset (SpineRecord positive))
    (start endpoint : ℤ) : ℝ :=
  ∑ r ∈ (records.filter (fun r => r.directSidesMiss start)).filter
      (fun r => r.bottomTarget start = endpoint), criticalRadius ^ r.sideSize

theorem prefix_survival_le_of_fourier_and_moment {positive : Bool}
    (records : Finset (SpineRecord positive)) (start : ℤ) (H : ℕ) (hH : 0 < H)
    (p : ℤ → ℂ) (hp : Summable (fun y => ‖p y‖))
    (hchar : ∀ t : ℝ, HasSum (fun y => p y * SchroederAtoms.mode y t)
      (SchroederWalk.stepCharacteristic t ^ H))
    (hdom : ∀ y, prefixOffsetMass records start y ≤ ‖p y‖)
    {β constant M : ℝ} (hβ : 0 ≤ β) (hconstant : 0 ≤ constant)
    (hmoment : (∑ r ∈ records.filter (fun r => r.directSidesMiss start),
      criticalRadius ^ r.sideSize * logWeight β constant (r.bottomTarget start)) ≤ M) :
    (∑ r ∈ records.filter (fun r => r.directSidesMiss start), criticalRadius ^ r.sideSize) ≤
      786432 / (H : ℝ) + M / (log (2 + (H : ℝ))) ^ β := by
  classical
  let safe := records.filter (fun r => r.directSidesMiss start)
  let endpoint (r : SpineRecord positive) := r.bottomTarget start
  let w (r : SpineRecord positive) := criticalRadius ^ r.sideSize
  let interval := Finset.Icc (-(H : ℤ)) (H : ℤ)
  let near := safe.filter (fun r => endpoint r ∈ interval)
  let far := safe.filter (fun r => endpoint r ∉ interval)
  have hr : 0 < criticalRadius := by
    unfold criticalRadius
    nlinarith [sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), sqrt_nonneg 2]
  have hcard : interval.card = 2 * H + 1 := by
    dsimp [interval]
    rw [Int.card_Icc]
    omega
  have hmaps : ∀ r ∈ near, endpoint r ∈ interval := fun _ h => (mem_filter.mp h).2
  have hfilters (y : ℤ) (hy : y ∈ interval) :
      near.filter (fun r => endpoint r = y) = safe.filter (fun r => endpoint r = y) := by
    ext r
    simp only [near, mem_filter]
    constructor
    · exact fun h => ⟨h.1.1, h.2⟩
    · rintro ⟨hs, he⟩
      exact ⟨⟨hs, he ▸ hy⟩, he⟩
  have hnear : (∑ r ∈ near, w r) ≤ 786432 / (H : ℝ) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps w]
    calc
      _ ≤ ∑ _ ∈ interval, (262144 : ℝ) / (H : ℝ) ^ 2 := by
        apply Finset.sum_le_sum
        intro y hy
        rw [hfilters y hy]
        exact (hdom y).trans (SchroederWalk.step_atom_le H hH y p hp hchar)
      _ = (2 * (H : ℝ) + 1) * (262144 / (H : ℝ) ^ 2) := by
        rw [sum_const, hcard, nsmul_eq_mul]
        push_cast
        ring
      _ ≤ (3 * (H : ℝ)) * (262144 / (H : ℝ) ^ 2) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have hp' : (1 : ℝ) ≤ H := by exact_mod_cast (show 1 ≤ H by omega)
        linarith
      _ = 786432 / (H : ℝ) := by
        have hp' : (H : ℝ) ≠ 0 := by exact_mod_cast hH.ne'
        field_simp
        ring
  let threshold := (log (2 + (H : ℝ))) ^ β
  have hone (m : ℕ) : (1 : ℝ) < 2 + (m : ℝ) := by linarith [cast_nonneg (α := ℝ) m]
  have hthreshold : 0 < threshold := by
    exact rpow_pos_of_pos (log_pos (hone H)) _
  have hweight_nonneg (r : SpineRecord positive) : 0 ≤ logWeight β constant (endpoint r) :=
    add_nonneg (rpow_nonneg (log_nonneg (hone (endpoint r).natAbs).le) _) hconstant
  have hfar : (∑ r ∈ far, w r) ≤ M / threshold := by
    apply (le_div_iff₀ hthreshold).2
    rw [Finset.sum_mul]
    refine (Finset.sum_le_sum (f := fun r => w r * threshold)
      (g := fun r => w r * logWeight β constant (endpoint r)) fun r hr' => ?_).trans
        ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun r _ _ => mul_nonneg (pow_nonneg hr.le _) (hweight_nonneg r)).trans hmoment)
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hr.le _)
    have hn : endpoint r ∉ interval := (mem_filter.mp hr').2
    have ha : H ≤ (endpoint r).natAbs := by
      simp only [interval, mem_Icc, not_and_or, not_le] at hn
      have habs := Int.natCast_natAbs (endpoint r)
      have ha₁ := le_abs_self (endpoint r)
      have ha₂ := neg_abs_le (endpoint r)
      omega
    have hlog : log (2 + (H : ℝ)) ≤ log (2 + ((endpoint r).natAbs : ℝ)) :=
      log_le_log (by positivity) (by exact_mod_cast (Nat.add_le_add_left ha 2))
    exact (rpow_le_rpow (log_nonneg (hone H).le) hlog hβ).trans
      (le_add_of_nonneg_right hconstant)
  have hsplit := Finset.sum_filter_add_sum_filter_not safe (fun r => endpoint r ∈ interval) w
  change (∑ r ∈ near, w r) + (∑ r ∈ far, w r) = ∑ r ∈ safe, w r at hsplit
  rw [← hsplit]
  exact add_le_add hnear hfar

end SeparableSource.SchroederChildren

end
end Item38_SchroederUpperSurvival

section Item38_SchroederPrefixLaw

noncomputable section
open scoped BigOperators Classical ENNReal

namespace SeparableSource.SchroederChildren

def directFactor (killed : Bool) (x : ℤ) : ℝ≥0∞ :=
  ∑' r : RootRecord true, if killed = true → r.directSideMiss x
    then criticalWeight r.sideSize else 0

def skewAverage (weight : ℤ → ℝ≥0∞) (x : ℤ) : ℝ≥0∞ :=
  ∑' r : RootRecord false, criticalWeight r.sideSize * weight (r.childTarget x)

def prefixMoment (killed positive : Bool) (depth : ℕ) (weight : ℤ → ℝ≥0∞) (x : ℤ) : ℝ≥0∞ :=
  ∑' r : Layer positive depth, if killed = true → r.1.directSidesMiss x
    then criticalWeight r.1.sideSize * weight (r.1.bottomTarget x) else 0

theorem prefixMoment_zero (killed positive : Bool) (weight : ℤ → ℝ≥0∞) (x : ℤ) :
    prefixMoment killed positive 0 weight x = weight x := by
  unfold prefixMoment
  rw [tsum_eq_single (⟨.stop positive, rfl⟩ : Layer positive 0)]
  · simp [SpineRecord.directSidesMiss, SpineRecord.bottomTarget, SpineRecord.sideSize, criticalWeight]
  · rintro ⟨r, hr⟩ hne
    cases r with
    | stop _ => exact False.elim (hne rfl)
    | step root tail => simp [SpineRecord.depth] at hr

theorem prefixMoment_direct (killed : Bool) (depth : ℕ) (weight : ℤ → ℝ≥0∞) (x : ℤ) :
    prefixMoment killed true (depth + 1) weight x =
      directFactor killed x * prefixMoment killed false depth weight x := by
  unfold prefixMoment directFactor
  rw [← (nextLayer true depth).tsum_eq, tsum_prod']
  have ht (r : RootRecord true) (tail : Layer false depth) :
      (if killed = true → (SpineRecord.step r tail.1).directSidesMiss x then
        criticalWeight (SpineRecord.step r tail.1).sideSize *
          weight ((SpineRecord.step r tail.1).bottomTarget x) else 0) =
      (if killed = true → r.directSideMiss x then criticalWeight r.sideSize else 0) *
        (if killed = true → tail.1.directSidesMiss x then
          criticalWeight tail.1.sideSize * weight (tail.1.bottomTarget x) else 0) := by
    cases killed <;> simp only [Bool.false_eq_true, false_implies, true_implies, if_true,
      SpineRecord.directSidesMiss, SpineRecord.sideSize, SpineRecord.bottomTarget,
      RootRecord.childTarget]
    · rw [criticalWeight, pow_add, mul_assoc]
      rfl
    · by_cases hr : r.directSideMiss x <;> by_cases ht : tail.1.directSidesMiss x <;>
        simp [hr, ht, criticalWeight, pow_add, mul_assoc]
  change (∑' r : RootRecord true, ∑' tail : Layer false depth,
    (if killed = true → (SpineRecord.step r tail.1).directSidesMiss x then
      criticalWeight (SpineRecord.step r tail.1).sideSize *
        weight ((SpineRecord.step r tail.1).bottomTarget x) else 0)) = _
  simp_rw [ht, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]

theorem prefixMoment_skew (killed : Bool) (depth : ℕ) (weight : ℤ → ℝ≥0∞) (x : ℤ) :
    prefixMoment killed false (depth + 1) weight x =
      skewAverage (prefixMoment killed true depth weight) x := by
  unfold prefixMoment skewAverage
  rw [← (nextLayer false depth).tsum_eq, tsum_prod']
  have ht (r : RootRecord false) (tail : Layer true depth) :
      (if killed = true → (SpineRecord.step r tail.1).directSidesMiss x then
        criticalWeight (SpineRecord.step r tail.1).sideSize *
          weight ((SpineRecord.step r tail.1).bottomTarget x) else 0) =
      criticalWeight r.sideSize *
        (if killed = true → tail.1.directSidesMiss (r.childTarget x) then
          criticalWeight tail.1.sideSize * weight (tail.1.bottomTarget (r.childTarget x)) else 0) := by
    simp only [SpineRecord.directSidesMiss, RootRecord.directSideMiss, Bool.false_eq_true,
      if_false, true_and, SpineRecord.sideSize, SpineRecord.bottomTarget]
    split_ifs <;> simp [criticalWeight, pow_add, mul_assoc]
  change (∑' r : RootRecord false, ∑' tail : Layer true depth,
    (if killed = true → (SpineRecord.step r tail.1).directSidesMiss x then
      criticalWeight (SpineRecord.step r tail.1).sideSize *
        weight ((SpineRecord.step r tail.1).bottomTarget x) else 0)) = _
  simp_rw [ht, ENNReal.tsum_mul_left]

theorem directFactor_le_one
    (hroot : (∑' r : RootRecord true, criticalWeight r.sideSize) = 1)
    (killed : Bool) (x : ℤ) : directFactor killed x ≤ 1 := by
  rw [← hroot]
  exact tsum_le_tsum fun r => by split_ifs <;> simp

theorem skewAverage_mono {f g : ℤ → ℝ≥0∞} (h : ∀ y, f y ≤ g y) (x : ℤ) :
    skewAverage f x ≤ skewAverage g x :=
  tsum_le_tsum fun r => by
    gcongr
    exact h (r.childTarget x)

theorem prefixMoment_odd_le (weight : ℤ → ℝ≥0∞)
    (hkill : ∀ x, directFactor true x ≤ 1)
    (hsuper : ∀ x, directFactor true x * skewAverage weight x ≤ weight x)
    (positive : Bool) (H : ℕ) (x : ℤ) :
    prefixMoment true positive (2 * H + 1) weight x ≤
      if positive then weight x else skewAverage weight x := by
  have hd (b : ℕ) (hb : b ≤ 1) (H : ℕ) (x : ℤ) :
      prefixMoment true true (2 * H + b) weight x ≤ weight x := by
    induction H generalizing x with
    | zero =>
      simp only [mul_zero, zero_add]
      have he : b = 0 ∨ b = 1 := by omega
      obtain h | h := he
      · rw [h, prefixMoment_zero]
      · rw [h, show (1 : ℕ) = 0 + 1 by rfl, prefixMoment_direct, prefixMoment_zero]
        calc
          _ ≤ 1 * weight x := by
            gcongr
            exact hkill x
          _ = _ := one_mul _
    | succ H ih =>
      rw [show 2 * (H + 1) + b = ((2 * H + b) + 1) + 1 by omega,
        prefixMoment_direct, prefixMoment_skew]
      exact (show _ ≤ directFactor true x * skewAverage weight x by
        gcongr
        exact skewAverage_mono ih x).trans (hsuper x)
  cases positive
  · rw [prefixMoment_skew]
    simpa only [add_zero, Bool.false_eq_true, if_false] using skewAverage_mono (hd 0 (by norm_num) H) x
  · exact hd 1 (by norm_num) H x

theorem finite_prefixMoment_le {positive : Bool} {depth : ℕ}
    (records : Finset (SpineRecord positive))
    (hdepth : ∀ r ∈ records, r.depth = depth) (weight : ℤ → ℝ≥0∞) (x : ℤ) :
    (∑ r ∈ records.filter (fun r => r.directSidesMiss x),
      criticalWeight r.sideSize * weight (r.bottomTarget x)) ≤
        prefixMoment true positive depth weight x := by
  let safe := records.filter (fun r => r.directSidesMiss x)
  let emb : {r // r ∈ safe} ↪ Layer positive depth :=
    ⟨fun r => ⟨r.1, hdepth r.1 (mem_filter.mp r.2).1⟩,
      fun _ _ h => Subtype.ext (congrArg (fun r : Layer positive depth => r.1) h)⟩
  let contribution (r : Layer positive depth) := if true = true → r.1.directSidesMiss x then
    criticalWeight r.1.sideSize * weight (r.1.bottomTarget x) else 0
  have he (r : {r // r ∈ safe}) : contribution (emb r) =
      criticalWeight r.1.sideSize * weight (r.1.bottomTarget x) := by
    change (if true = true → r.1.directSidesMiss x then
      criticalWeight r.1.sideSize * weight (r.1.bottomTarget x) else 0) = _
    simp [(mem_filter.mp r.2).2]
  have hd := ENNReal.sum_le_tsum (f := contribution) (safe.attach.map emb)
  rw [sum_map] at hd
  simp_rw [he] at hd
  rw [Finset.sum_attach safe (fun r => criticalWeight r.sideSize * weight (r.bottomTarget x))] at hd
  exact hd

theorem prefixMoment_le_raw {positive : Bool} (depth : ℕ) (weight : ℤ → ℝ≥0∞) (x : ℤ) :
    prefixMoment true positive depth weight x ≤ prefixMoment false positive depth weight x := by
  apply tsum_le_tsum
  intro r
  by_cases h : r.1.directSidesMiss x <;> simp [h]

def offsetWeight (endpoint offset : ℤ) : ℝ≥0∞ := if offset = endpoint then 1 else 0

def rawPrefixOffset (positive : Bool) (depth : ℕ) (start endpoint : ℤ) : ℝ≥0∞ :=
  prefixMoment false positive depth (offsetWeight endpoint) start

theorem rawPrefixOffset_le_one
    (hroot : ∀ s : Bool, (∑' r : RootRecord s, criticalWeight r.sideSize) = 1)
    (positive : Bool) (depth : ℕ) (start endpoint : ℤ) :
    rawPrefixOffset positive depth start endpoint ≤ 1 := by
  rw [← layer_normalized hroot positive depth]
  apply tsum_le_tsum
  intro r
  simp only [Bool.false_eq_true, false_implies, if_true, offsetWeight]
  split_ifs <;> simp

theorem rawPrefixOffset_normalized
    (hroot : ∀ s : Bool, (∑' r : RootRecord s, criticalWeight r.sideSize) = 1)
    (positive : Bool) (depth : ℕ) (start : ℤ) :
    (∑' endpoint, rawPrefixOffset positive depth start endpoint) = 1 := by
  simp only [rawPrefixOffset, prefixMoment, Bool.false_eq_true, false_implies, if_true]
  rw [tsum_comm]
  have hs (x : ℤ) : (∑' z : ℤ, offsetWeight z x) = 1 := by
    rw [tsum_eq_single x (fun z hz => by simp [offsetWeight, Ne.symm hz])]
    simp [offsetWeight]
  simp_rw [ENNReal.tsum_mul_left, hs, mul_one]
  exact layer_normalized hroot positive depth

private theorem criticalWeight_eq (n : ℕ) :
    criticalWeight n = ofReal (criticalRadius ^ n) := by
  unfold criticalWeight
  rw [ofReal_pow (by
    unfold criticalRadius
    nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sqrt_nonneg 2])]

theorem prefixOffsetMass_le_raw {positive : Bool} {depth : ℕ}
    (hroot : ∀ s : Bool, (∑' r : RootRecord s, criticalWeight r.sideSize) = 1)
    (records : Finset (SpineRecord positive)) (hdepth : ∀ r ∈ records, r.depth = depth)
    (start endpoint : ℤ) :
    prefixOffsetMass records start endpoint ≤ (rawPrefixOffset positive depth start endpoint).toReal := by
  let weight := offsetWeight endpoint
  have hb := (finite_prefixMoment_le records hdepth weight start).trans
    (prefixMoment_le_raw depth weight start)
  have hfinite := ne_top_of_le_ne_top one_ne_top (rawPrefixOffset_le_one hroot positive depth start endpoint)
  have hbR := toReal_mono hfinite hb
  have hterms (r : SpineRecord positive) : (criticalWeight r.sideSize * weight (r.bottomTarget start)).toReal =
      if r.bottomTarget start = endpoint then criticalRadius ^ r.sideSize else 0 := by
    simp only [weight, offsetWeight, criticalWeight_eq]
    split_ifs <;> simp only [mul_one, mul_zero, ENNReal.toReal_zero]
    exact toReal_ofReal (pow_nonneg (by
      unfold criticalRadius
      nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sqrt_nonneg 2]) _)
  rw [toReal_sum (fun r _ => by
    simp only [criticalWeight_eq, weight, offsetWeight]; split_ifs <;> simp)] at hbR
  simp_rw [hterms] at hbR
  rw [← Finset.sum_filter] at hbR
  exact hbR

def logBarrier (β constant : ℝ) (x : ℤ) : ℝ≥0∞ := ofReal (logWeight β constant x)

private theorem logWeight_nonneg {β constant : ℝ} (hC : 0 ≤ constant) (x : ℤ) :
    0 ≤ logWeight β constant x := by
  unfold logWeight
  exact add_nonneg (rpow_nonneg (log_nonneg (by
    linarith [cast_nonneg (α := ℝ) x.natAbs])) _) hC

theorem finite_logMoment_le_of_barrier {positive : Bool} {H : ℕ}
    (hroot : (∑' r : RootRecord true, criticalWeight r.sideSize) = 1)
    (records : Finset (SpineRecord positive)) (hdepth : ∀ r ∈ records, r.depth = 2 * H + 1)
    (start : ℤ) {β constant : ℝ} (hC : 0 ≤ constant)
    (hsuper : ∀ x, directFactor true x * skewAverage (logBarrier β constant) x ≤ logBarrier β constant x)
    (hfirst : skewAverage (logBarrier β constant) start ≠ ∞) :
    (∑ r ∈ records.filter (fun r => r.directSidesMiss start),
      criticalRadius ^ r.sideSize * logWeight β constant (r.bottomTarget start)) ≤
      logWeight β constant start + (skewAverage (logBarrier β constant) start).toReal := by
  have he := (finite_prefixMoment_le records hdepth (logBarrier β constant) start).trans
    (prefixMoment_odd_le (logBarrier β constant) (directFactor_le_one hroot true) hsuper positive H start)
  have hfinite : (if positive then logBarrier β constant start else skewAverage (logBarrier β constant) start) ≠ ∞ := by
    cases positive
    · exact hfirst
    · exact ofReal_ne_top
  have hR := toReal_mono hfinite he
  have hr (r : SpineRecord positive) : 0 ≤ criticalRadius ^ r.sideSize := by
    apply pow_nonneg
    unfold criticalRadius
    nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sqrt_nonneg 2]
  rw [toReal_sum (fun r _ => by
    rw [criticalWeight_eq, logBarrier]
    exact mul_ne_top ofReal_ne_top ofReal_ne_top)] at hR
  simp_rw [toReal_mul, criticalWeight_eq, toReal_ofReal (hr _), logBarrier,
    toReal_ofReal (logWeight_nonneg (β := β) hC _)] at hR
  cases positive
  · simp only [Bool.false_eq_true, if_false] at hR
    exact hR.trans (le_add_of_nonneg_left (logWeight_nonneg (β := β) hC start))
  · simp only [if_true, toReal_ofReal (logWeight_nonneg (β := β) hC start)] at hR
    exact hR.trans (le_add_of_nonneg_right toReal_nonneg)

def prefixSkewSteps (positive : Bool) (H : ℕ) : ℕ := if positive then H else H + 1

theorem actual_prefix_survival_of_logBarrier {positive : Bool} {H : ℕ} (hH : 0 < H)
    (hroot : ∀ s : Bool, (∑' r : RootRecord s, criticalWeight r.sideSize) = 1)
    (records : Finset (SpineRecord positive)) (hdepth : ∀ r ∈ records, r.depth = 2 * H + 1)
    {β constant : ℝ} (hβ : 0 ≤ β) (hC : 0 ≤ constant)
    (hsuper : ∀ x, directFactor true x * skewAverage (logBarrier β constant) x ≤ logBarrier β constant x)
    (hfirst : skewAverage (logBarrier β constant) 0 ≠ ∞)
    (hchar : ∀ t : ℝ, HasSum (fun y : ℤ =>
      ((rawPrefixOffset positive (2 * H + 1) 0 y).toReal : ℂ) * SchroederAtoms.mode y t)
        (SchroederWalk.stepCharacteristic t ^ prefixSkewSteps positive H)) :
    (∑ r ∈ records.filter (fun r => r.directSidesMiss 0), criticalRadius ^ r.sideSize) ≤
      786432 / (prefixSkewSteps positive H : ℝ) +
        (logWeight β constant 0 + (skewAverage (logBarrier β constant) 0).toReal) /
          (log (2 + (prefixSkewSteps positive H : ℝ))) ^ β := by
  have hsteps : 0 < prefixSkewSteps positive H := by cases positive <;> simp [prefixSkewSteps, hH]
  let p (y : ℤ) : ℂ := (rawPrefixOffset positive (2 * H + 1) 0 y).toReal
  have he (y : ℤ) : ‖p y‖ = (rawPrefixOffset positive (2 * H + 1) 0 y).toReal := by
    simp [p, norm_real, norm_eq_abs, abs_of_nonneg toReal_nonneg]
  have hp : Summable (fun y => ‖p y‖) := by
    simp_rw [he]
    exact summable_toReal (by rw [rawPrefixOffset_normalized hroot]; exact one_ne_top)
  refine prefix_survival_le_of_fourier_and_moment records 0 (prefixSkewSteps positive H)
    hsteps p hp hchar (fun y => ?_) hβ hC ?_
  · rw [he]
    exact prefixOffsetMass_le_raw hroot records hdepth 0 y
  · exact finite_logMoment_le_of_barrier (hroot true) records hdepth 0 hC hsuper hfirst

end SeparableSource.SchroederChildren

end
end Item38_SchroederPrefixLaw

section Item38_SchroederPrefixFourier

noncomputable section
open scoped ENNReal

namespace SeparableSource.SchroederChildren

open SchroederAtoms (mode)

private theorem mode_add (x y : ℤ) (t : ℝ) : mode (x + y) t = mode x t * mode y t := by
  unfold mode
  rw [← exp_add]
  push_cast
  ring_nf

private theorem bottomTarget_add {s : Bool} (r : SpineRecord s) (x y : ℤ) :
    r.bottomTarget (x + y) = x + r.bottomTarget y := by
  induction r generalizing y with
  | stop => rfl
  | @step s root tail ih =>
    have hr : root.childTarget (x + y) = x + root.childTarget y := by
      cases s
      · simp only [RootRecord.skew_childTarget_eq_add_displacement, add_assoc]
      · rfl
    simp only [SpineRecord.bottomTarget, hr, ih]

private def layerTerm {s : Bool} {h : ℕ} (x : ℤ) (t : ℝ) (r : Layer s h) : ℂ :=
  ((criticalWeight r.1.sideSize).toReal : ℂ) * mode (r.1.bottomTarget x) t

private theorem layerTerm_summable (s : Bool) (h : ℕ) (x : ℤ) (t : ℝ) :
    Summable (layerTerm (s := s) (h := h) x t) := by
  have hs := summable_toReal (f := fun r : Layer s h => criticalWeight r.1.sideSize)
    (by rw [layer_normalized rootRecord_weight_normalized]; exact one_ne_top)
  have hn : Summable (fun r : Layer s h => ‖layerTerm x t r‖) := by
    simpa only [layerTerm, norm_mul, SchroederAtoms.norm_mode, mul_one, norm_real,
      norm_eq_abs, abs_of_nonneg toReal_nonneg] using hs
  exact hn.of_norm

private def prefixChar (s : Bool) (h : ℕ) (x : ℤ) (t : ℝ) : ℂ := ∑' r : Layer s h, layerTerm x t r

private theorem criticalWeight_power (n : ℕ) :
    ((criticalWeight n).toReal : ℂ) = (SchroederAtoms.radius : ℂ) ^ n := by
  have hr : 0 ≤ SchroederAtoms.radius := SeparableSize.radius_bounds.1.le
  rw [criticalWeight, show criticalRadius = SchroederAtoms.radius from rfl,
    toReal_pow, toReal_ofReal hr, Complex.ofReal_pow]

private theorem root_mass (s : Bool) : (∑' r : RootRecord s,
    (SchroederAtoms.radius : ℂ) ^ r.sideSize) = 1 := by
  simp_rw [← criticalWeight_power]
  have h : (∑' r : RootRecord s, criticalWeight r.sideSize) = 1 := rootRecord_weight_normalized s
  rw [← ofReal_tsum, ← tsum_toReal_eq (fun r => by simp [criticalWeight]),
    h, toReal_one, ofReal_one]

private theorem prefixChar_zero (s : Bool) (x : ℤ) (t : ℝ) :
    prefixChar s 0 x t = mode x t := by
  unfold prefixChar
  rw [tsum_eq_single (⟨.stop s, rfl⟩ : Layer s 0)]
  · simp [layerTerm, SpineRecord.bottomTarget, SpineRecord.sideSize, criticalWeight]
  · rintro ⟨r, hr⟩ hne
    cases r with
    | stop _ => exact False.elim (hne rfl)
    | step root tail => simp [SpineRecord.depth] at hr

private theorem prefixChar_direct (h : ℕ) (x : ℤ) (t : ℝ) :
    prefixChar true (h + 1) x t = prefixChar false h x t := by
  let e := nextLayer true h
  have hs : Summable (fun p : RootRecord true × Layer false h => layerTerm x t (e p)) :=
    (layerTerm_summable true (h + 1) x t).comp_injective e.injective
  unfold prefixChar
  rw [← e.tsum_eq]
  change (∑' p : RootRecord true × Layer false h, layerTerm x t (e p)) = _
  rw [hs.tsum_prod]
  have hp (r : RootRecord true) (v : Layer false h) :
      layerTerm x t (e (r, v)) = (SchroederAtoms.radius : ℂ) ^ r.sideSize * layerTerm x t v := by
    change ((criticalWeight (r.sideSize + v.1.sideSize)).toReal : ℂ) * mode (v.1.bottomTarget x) t = _
    rw [layerTerm, criticalWeight_power, criticalWeight_power, pow_add, mul_assoc]
  simp_rw [hp, tsum_mul_left, tsum_mul_right, root_mass, one_mul]

private theorem prefixChar_skew (h : ℕ) (x : ℤ) (t : ℝ) :
    prefixChar false (h + 1) x t = SchroederWalk.stepCharacteristic t * prefixChar true h x t := by
  let e := nextLayer false h
  have hs : Summable (fun p : RootRecord false × Layer true h => layerTerm x t (e p)) :=
    (layerTerm_summable false (h + 1) x t).comp_injective e.injective
  unfold prefixChar
  rw [← e.tsum_eq]
  change (∑' p : RootRecord false × Layer true h, layerTerm x t (e p)) = _
  rw [hs.tsum_prod]
  have hp (r : RootRecord false) (v : Layer true h) :
      layerTerm x t (e (r, v)) = ((SchroederAtoms.radius : ℂ) ^ r.sideSize * mode r.displacement t) *
        layerTerm x t v := by
    change ((criticalWeight (r.sideSize + v.1.sideSize)).toReal : ℂ) *
      mode (v.1.bottomTarget (r.childTarget x)) t = _
    rw [r.skew_childTarget_eq_add_displacement, add_comm x, bottomTarget_add, mode_add,
      layerTerm, criticalWeight_power, criticalWeight_power, pow_add]
    ring
  simp_rw [hp, tsum_mul_left, tsum_mul_right, (rootRecord_displacement_characteristic false t).tsum_eq]

private theorem prefixChar_odd (s : Bool) (H : ℕ) (t : ℝ) :
    prefixChar s (2 * H + 1) 0 t = SchroederWalk.stepCharacteristic t ^ prefixSkewSteps s H := by
  have hh (b : ℕ) (hb : b ≤ 1) (H : ℕ) :
      prefixChar true (2 * H + b) 0 t = SchroederWalk.stepCharacteristic t ^ H := by
    induction H with
    | zero =>
      simp only [mul_zero, zero_add, pow_zero]
      have he : b = 0 ∨ b = 1 := by omega
      obtain rfl | rfl := he
      · simp [prefixChar_zero, mode]
      · rw [show (1 : ℕ) = 0 + 1 by rfl, prefixChar_direct, prefixChar_zero]
        simp [mode]
    | succ H ih =>
      rw [show 2 * (H + 1) + b = (2 * H + b + 1) + 1 by omega, prefixChar_direct,
        prefixChar_skew, ih, pow_succ']
  cases s
  · rw [prefixChar_skew, prefixSkewSteps, if_neg (by decide), pow_succ']
    simpa only [add_zero] using congrArg (SchroederWalk.stepCharacteristic t * ·) (hh 0 (by decide) H)
  · exact hh 1 (by decide) H

private theorem rawPrefixOffset_fiber (s : Bool) (h : ℕ) (x y : ℤ) :
    rawPrefixOffset s h x y = ∑' r : {r : Layer s h // r.1.bottomTarget x = y},
      criticalWeight r.1.1.sideSize := by
  rw [rawPrefixOffset, prefixMoment]
  let A : Set (Layer s h) := {r | r.1.bottomTarget x = y}
  change _ = ∑' r : A, (fun (v : Layer s h) => criticalWeight v.1.sideSize) r.1
  rw [tsum_subtype A (fun v : Layer s h => criticalWeight v.1.sideSize)]
  apply tsum_congr
  intro r
  by_cases hr : r.1.bottomTarget x = y <;> simp [A, offsetWeight, Set.indicator, hr]

theorem rawPrefixOffset_characteristic (positive : Bool) (H : ℕ) (t : ℝ) :
    HasSum (fun y : ℤ => ((rawPrefixOffset positive (2 * H + 1) 0 y).toReal : ℂ) * mode y t)
      (SchroederWalk.stepCharacteristic t ^ prefixSkewSteps positive H) := by
  let layer := Layer positive (2 * H + 1)
  let target (r : layer) := r.1.bottomTarget 0
  have hs := (layerTerm_summable positive (2 * H + 1) 0 t).hasSum.tsum_fiberwise target
  have he (y : ℤ) : (∑' r : target ⁻¹' {y}, layerTerm 0 t r.1) =
      ((rawPrefixOffset positive (2 * H + 1) 0 y).toReal : ℂ) * mode y t := by
    have ht (r : target ⁻¹' {y}) : r.1.1.bottomTarget 0 = y := r.2
    simp_rw [layerTerm, ht, tsum_mul_right]
    rw [rawPrefixOffset_fiber, tsum_toReal_eq (fun r => by simp [criticalWeight]),
      ofReal_tsum]
    rfl
  simp_rw [he] at hs
  rw [← prefixChar_odd]
  exact hs

end SeparableSource.SchroederChildren

end
end Item38_SchroederPrefixFourier

section Item38_SchroederGreenFourier

noncomputable section
open Filter Set MeasureTheory
open scoped BigOperators Interval Topology

namespace SchroederWalk
open SchroederAtoms

private theorem norm_step_lt_one {t : ℝ} (ht : |t| ≤ Real.pi) (ht₀ : t ≠ 0) :
    ‖stepCharacteristic t‖ < 1 := by
  have h := stepCharacteristic_norm ht
  have hs : 0 < Real.sqrt |t| := sqrt_pos.2 (abs_pos.2 ht₀)
  linarith

private def greenDominant (t : ℝ) : ℝ := 256 * |t| ^ (-1 / 2 : ℝ)

private theorem greenDominant_integrable : IntervalIntegrable greenDominant volume (-Real.pi) Real.pi := by
  refine intervalIntegrable_of_even (fun t => by simp [greenDominant]) (fun u hu => ?_)
  have hr : IntervalIntegrable (fun t : ℝ => t ^ (-1 / 2 : ℝ)) volume 0 u :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  refine (hr.const_mul 256).congr_ae ?_
  rw [uIoc_of_le hu.le]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  simp [greenDominant, abs_of_pos ht.1]

private theorem norm_greenPartial_le (H : ℕ) {t : ℝ} (ht : |t| ≤ Real.pi) (ht₀ : t ≠ 0) :
    ‖∑ j ∈ Finset.range H, stepCharacteristic t ^ j‖ ≤ greenDominant t := by
  have hs : 0 < Real.sqrt |t| := sqrt_pos.2 (abs_pos.2 ht₀)
  have hφ := stepCharacteristic_norm ht
  let q := ‖stepCharacteristic t‖
  have hq : q < 1 := norm_step_lt_one ht ht₀
  have hq₀ : 0 ≤ q := norm_nonneg _
  have hb := hasSum_geometric_of_lt_one hq₀ hq
  calc
    _ ≤ ∑ j ∈ Finset.range H, ‖stepCharacteristic t ^ j‖ := norm_sum_le _ _
    _ = ∑ j ∈ Finset.range H, q ^ j := by simp [q, norm_pow]
    _ ≤ (1 - q)⁻¹ := by
      rw [← hb.tsum_eq]
      exact hb.summable.sum_le_tsum _ (fun j _ => pow_nonneg hq₀ j)
    _ ≤ (Real.sqrt |t| / 256)⁻¹ := by
      apply inv_anti₀ (by positivity)
      dsimp [q]
      linarith
    _ = _ := by
      rw [greenDominant, show (-1 / 2 : ℝ) = -(1 / 2) by ring,
        rpow_neg (abs_nonneg _), ← sqrt_eq_rpow]
      field_simp [hs.ne']

theorem greenCoefficients_summable (k : ℤ) :
    Summable (fun H : ℕ => ‖SchroederAtoms.fourierCoeff (fun t => stepCharacteristic t ^ H) k‖) := by
  rw [← summable_nat_add_iff 1]
  have h := (Real.summable_nat_pow_inv.mpr (by decide : 1 < 2)).mul_left (4 * (256 : ℝ) ^ 2)
  refine ((summable_nat_add_iff 1).mpr h).of_nonneg_of_le (fun _ => norm_nonneg _) (fun H => ?_)
  simpa only [div_eq_mul_inv] using fourierCoeff_norm_le 256 (by norm_num) stepCharacteristic
    continuous_stepCharacteristic (fun _ ht => stepCharacteristic_norm ht) (H + 1) (by omega) k

def greenCoefficient (k : ℤ) : ℂ :=
  ∑' H : ℕ, SchroederAtoms.fourierCoeff (fun t => stepCharacteristic t ^ H) k

theorem greenCoefficient_eq_fourierCoeff (k : ℤ) :
    greenCoefficient k = SchroederAtoms.fourierCoeff (fun t => (1 - stepCharacteristic t)⁻¹) k := by
  let phase := fun t : ℝ => exp (Complex.I * (-(k : ℂ) * t))
  let integrand := fun H t => (∑ j ∈ Finset.range H, stepCharacteristic t ^ j) * phase t
  have hphase (t : ℝ) : ‖phase t‖ = 1 := by
    simpa [phase, mode] using norm_mode (-k) t
  have hcont (j : ℕ) : Continuous (fun t => stepCharacteristic t ^ j * phase t) :=
    (continuous_stepCharacteristic.pow _).mul (by dsimp [phase]; fun_prop)
  have himp : Tendsto (fun H => ∫ t in -Real.pi..Real.pi, integrand H t) atTop
      (𝓝 (∫ t in -Real.pi..Real.pi, (1 - stepCharacteristic t)⁻¹ * phase t)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence greenDominant ?_ ?_
      greenDominant_integrable ?_
    · refine Eventually.of_forall fun H => Continuous.aestronglyMeasurable ?_
      have he : integrand H = fun t => ∑ j ∈ Finset.range H, stepCharacteristic t ^ j * phase t := by
        funext t
        exact Finset.sum_mul ..
      rw [he]
      exact continuous_finsetSum _ (fun j _ => hcont j)
    · refine Eventually.of_forall fun H => ?_
      filter_upwards [volume.ae_ne (0 : ℝ)] with t ht₀ ht
      have ht' : |t| ≤ Real.pi := by
        rw [uIoc_of_le (by linarith [pi_pos])] at ht
        exact abs_le.mpr ⟨ht.1.le, ht.2⟩
      change ‖(∑ j ∈ Finset.range H, stepCharacteristic t ^ j) * phase t‖ ≤ greenDominant t
      rw [norm_mul, hphase, mul_one]
      exact norm_greenPartial_le H ht' ht₀
    · filter_upwards [volume.ae_ne (0 : ℝ)] with t ht₀ ht
      have ht' : |t| ≤ Real.pi := by
        rw [uIoc_of_le (by linarith [pi_pos])] at ht
        exact abs_le.mpr ⟨ht.1.le, ht.2⟩
      exact (hasSum_geometric_of_norm_lt_one (norm_step_lt_one ht' ht₀)).tendsto_sum_nat.mul_const _
  have hsum := himp.div_const (2 * (Real.pi : ℂ))
  have hpartial (H : ℕ) :
      (∫ t in -Real.pi..Real.pi, integrand H t) / (2 * (Real.pi : ℂ)) =
        ∑ j ∈ Finset.range H, SchroederAtoms.fourierCoeff (fun t => stepCharacteristic t ^ j) k := by
    simp only [integrand, Finset.sum_mul]
    rw [intervalIntegral.integral_finsetSum (fun j _ => (hcont j).intervalIntegrable _ _)]
    simp [SchroederAtoms.fourierCoeff, phase, sum_div]
  simp_rw [hpartial] at hsum
  exact tendsto_nhds_unique (greenCoefficients_summable k).of_norm.hasSum.tendsto_sum_nat hsum

theorem integral_inv_sqrt_mul_cexp {b : ℂ} (hb : 0 < b.re) :
    (∫ t : ℝ in Ioi 0, ((Real.sqrt t)⁻¹ : ℝ) • exp (-b * t)) =
      ((Real.pi : ℂ) / b) ^ (1 / 2 : ℂ) := by
  let g := fun t : ℝ => ((Real.sqrt t)⁻¹ : ℝ) • exp (-b * t)
  rw [show (∫ t : ℝ in Ioi 0, ((Real.sqrt t)⁻¹ : ℝ) • exp (-b * t)) = _ from
    (integral_comp_rpow_Ioi_of_pos (g := g) (by norm_num : (0 : ℝ) < 2)).symm]
  have h : (∫ t : ℝ in Ioi 0, ((2 : ℝ) * t ^ ((2 : ℝ) - 1)) • g (t ^ (2 : ℝ))) =
      ∫ t : ℝ in Ioi 0, (2 : ℂ) * exp (-b * (t : ℂ) ^ 2) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have ht₀ : 0 < t := ht
    change ((2 : ℝ) * t ^ ((2 : ℝ) - 1)) • g (t ^ (2 : ℝ)) = _
    rw [show (2 : ℝ) - 1 = 1 by norm_num, rpow_one,
      show t ^ (2 : ℝ) = t ^ (2 : ℕ) from rpow_natCast t 2]
    dsimp [g]
    rw [sqrt_sq ht₀.le]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr ht₀.ne']
  rw [h, integral_const_mul, integral_gaussian_complex_Ioi hb]
  ring

theorem damped_model_scale_tendsto :
    Tendsto (fun x : ℝ => Real.sqrt x *
      (((Real.pi : ℂ) / (1 + Complex.I * (x : ℂ))) ^ (2⁻¹ : ℂ)).re)
      atTop (𝓝 (Real.sqrt (Real.pi / 2))) := by
  let f := fun x : ℝ => Real.sqrt ((Real.pi / Real.sqrt (1 + x⁻¹ ^ 2) +
    Real.pi * x⁻¹ / (1 + x⁻¹ ^ 2)) / 2)
  have hi : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hs := (hi.pow 2).const_add 1
  have hs' : Tendsto (fun x : ℝ => 1 + x⁻¹ ^ 2) atTop (𝓝 1) := by simpa using hs
  have hlim : Tendsto f atTop (𝓝 (Real.sqrt (Real.pi / 2))) := by
    have hp : Tendsto (fun _ : ℝ => Real.pi) atTop (𝓝 Real.pi) := tendsto_const_nhds
    have h := ((hp.div hs'.sqrt (by simp : Real.sqrt 1 ≠ 0)).add
      ((hi.const_mul Real.pi).div hs' (by norm_num : (1 : ℝ) ≠ 0))).div_const 2
    simpa [f] using h.sqrt
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hx₀ := hx.ne'
  have hnorm : ‖1 + Complex.I * (x : ℂ)‖ = Real.sqrt (1 + x ^ 2) := by
    simp [Complex.norm_def, normSq_apply, mul_re, mul_im, pow_two]
  have hrad : Real.sqrt (1 + x ^ 2) = x * Real.sqrt (1 + x⁻¹ ^ 2) := by
    rw [show 1 + x ^ 2 = x ^ 2 * (1 + x⁻¹ ^ 2) by field_simp [hx₀]; ring,
      sqrt_mul (sq_nonneg _), sqrt_sq hx.le]
  have hre : ((Real.pi : ℂ) / (1 + Complex.I * (x : ℂ))).re = Real.pi / (1 + x ^ 2) := by
    rw [Complex.div_re, normSq_apply]
    simp [mul_re, mul_im, pow_two]
  rw [Complex.cpow_inv_two_re, norm_div, hnorm, hre, norm_real,
    norm_eq_abs, abs_of_pos pi_pos, ← sqrt_mul hx.le, hrad]
  unfold f
  congr 1
  have hh : 0 < Real.sqrt (1 + x⁻¹ ^ 2) := by positivity
  field_simp [hx₀, hh.ne']
  ring

theorem analytic_first_order_factor {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [CharZero 𝕜] {f : 𝕜 → 𝕜} (hf : AnalyticAt 𝕜 f 0) :
    ∃ g : 𝕜 → 𝕜, AnalyticAt 𝕜 g 0 ∧ g 0 = deriv f 0 ∧
      ∀ᶠ u in 𝓝 (0 : 𝕜), f u = f 0 + u * g u := by
  obtain ⟨g, hg, h⟩ := hf.exists_eventuallyEq_sum_add_pow_mul 1
  have he : ∀ᶠ u in 𝓝 (0 : 𝕜), f u = f 0 + u * g u := by
    simpa [smul_eq_mul] using h
  refine ⟨g, hg, ?_, he⟩
  have hd : HasDerivAt (fun u => f 0 + u * g u) (g 0) 0 := by
    simpa [add_comm] using (((hasDerivAt_id (0 : 𝕜)).mul
      hg.differentiableAt.hasDerivAt).const_add (f 0))
  exact (hd.congr_of_eventuallyEq he).deriv.symm

theorem green_resolvent_remainder_analytic {F : ℝ → ℝ} {c : ℝ}
    (hF : AnalyticAt ℝ F 0) (hF₀ : F 0 = 0) (hderiv : HasDerivAt F c 0) (hc : c ≠ 0) :
    ∃ remainder : ℝ → ℝ, AnalyticAt ℝ remainder 0 ∧
      ∀ᶠ u : ℝ in 𝓝[>] 0,
        (F u)⁻¹ - c⁻¹ * u⁻¹ * Real.exp (-u ^ 2) = remainder u := by
  obtain ⟨g, hg, hg₀, he⟩ := analytic_first_order_factor hF
  have he₀ : g 0 = c := hg₀.trans hderiv.deriv
  let q := fun u : ℝ => (g u)⁻¹ - c⁻¹ * Real.exp (-u ^ 2)
  have hq : AnalyticAt ℝ q 0 := by
    exact (hg.inv (he₀.symm ▸ hc)).sub (by fun_prop)
  have hq₀ : q 0 = 0 := by simp [q, he₀]
  obtain ⟨remainder, hrem, _, he'⟩ := analytic_first_order_factor hq
  refine ⟨remainder, hrem, ?_⟩
  filter_upwards [he.filter_mono nhdsWithin_le_nhds, he'.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with u hu hu' hu₀
  have hu_ne : u ≠ 0 := (show 0 < u from hu₀).ne'
  rw [hF₀, zero_add] at hu
  rw [hq₀, zero_add] at hu'
  calc
    _ = u⁻¹ * q u := by rw [hu, mul_inv]; dsimp [q]; ring
    _ = _ := by rw [hu', ← mul_assoc, inv_mul_cancel₀ hu_ne, one_mul]

theorem oscillatoryIntegral_le_inv {a b k : ℝ} (hab : a ≤ b) (hk : k ≠ 0)
    {w w' : ℝ → ℂ} (hcont : ContinuousOn w [[a, b]])
    (hderiv : ∀ x ∈ Ioo a b, HasDerivAt w (w' x) x)
    (hint : IntervalIntegrable w' volume a b) :
    ‖∫ t in a..b, w t * exp (Complex.I * ((k * t : ℝ) : ℂ))‖ ≤
      (‖w a‖ + ‖w b‖ + ∫ t in a..b, ‖w' t‖) / |k| := by
  let omega := Complex.I * (k : ℂ)
  let phase := fun t : ℝ => exp (omega * t)
  have harg (t : ℝ) : omega * (t : ℂ) = Complex.I * ((k * t : ℝ) : ℂ) := by
    simp only [omega, Complex.ofReal_mul, mul_assoc]
  have hp (t : ℝ) : ‖phase t‖ = 1 := by
    change ‖exp (omega * (t : ℂ))‖ = 1
    rw [harg, norm_exp_I_mul_ofReal]
  have hpnorm : ‖omega‖ = |k| := by
    simp [omega, norm_real, norm_eq_abs]
  have hpd (t : ℝ) : HasDerivAt phase (omega * phase t) t := by
    have h := (Complex.hasDerivAt_exp (omega * (t : ℂ))).comp (t : ℂ)
      ((hasDerivAt_id (t : ℂ)).const_mul omega)
    simpa [phase, comp_def, mul_comm] using h.comp_ofReal
  have hphase : Continuous phase := by unfold phase; fun_prop
  have hint' : IntervalIntegrable (fun t => omega * phase t) volume a b :=
    (continuous_const.mul hphase).intervalIntegrable _ _
  have he := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt hcont hphase.continuousOn
    (by simpa [min_eq_left hab, max_eq_right hab] using hderiv) (fun t _ => hpd t) hint hint'
  simp_rw [show ∀ t, w t * (omega * phase t) = omega * (w t * phase t) by intro t; ring] at he
  rw [intervalIntegral.integral_const_mul] at he
  simp_rw [← harg]
  apply (le_div_iff₀ (abs_pos.mpr hk)).2
  have hnorm : ‖∫ x in a..b, w' x * phase x‖ ≤ ∫ x in a..b, ‖w' x‖ := by
    simpa only [norm_mul, hp, mul_one] using
      (intervalIntegral.norm_integral_le_integral_norm (f := fun x => w' x * phase x) hab)
  calc
    _ = ‖omega * (∫ t in a..b, w t * phase t)‖ := by rw [norm_mul, hpnorm, mul_comm]
    _ = ‖w b * phase b - w a * phase a - ∫ t in a..b, w' t * phase t‖ := by rw [he]
    _ ≤ ‖w b * phase b - w a * phase a‖ + ‖∫ t in a..b, w' t * phase t‖ := norm_sub_le _ _
    _ ≤ _ := by
      have hn := norm_sub_le (w b * phase b) (w a * phase a)
      simp only [norm_mul, hp, mul_one] at hn
      linarith

end SchroederWalk

namespace SeparableSource.SchroederChildren

def actualSkewGreen (k : ℤ) : ℝ :=
  ∑' H : ℕ, (rawPrefixOffset true (2 * H + 1) 0 k).toReal

theorem rawSkewOffset_eq_fourier (H : ℕ) (k : ℤ) :
    ((rawPrefixOffset true (2 * H + 1) 0 k).toReal : ℂ) =
      SchroederAtoms.fourierCoeff (fun t => SchroederWalk.stepCharacteristic t ^ H) k := by
  have hroot : ∀ s : Bool, (∑' r : RootRecord s, criticalWeight r.sideSize) = 1 :=
    rootRecord_weight_normalized
  have hs := summable_toReal (f := rawPrefixOffset true (2 * H + 1) 0)
    (by rw [rawPrefixOffset_normalized hroot]; exact one_ne_top)
  have hnorm : Summable (fun y : ℤ => ‖((rawPrefixOffset true (2 * H + 1) 0 y).toReal : ℂ)‖) := by
    simpa only [norm_real, norm_eq_abs, abs_of_nonneg toReal_nonneg] using hs
  apply (SchroederAtoms.fourierCoeff_eq_of_hasSum _ _ _ hnorm ?_).symm
  intro t
  simpa [prefixSkewSteps] using rawPrefixOffset_characteristic true H t

theorem actualSkewGreen_summable (k : ℤ) :
    Summable (fun H : ℕ => (rawPrefixOffset true (2 * H + 1) 0 k).toReal) := by
  have h := SchroederWalk.greenCoefficients_summable k
  simp_rw [← rawSkewOffset_eq_fourier, norm_real, norm_eq_abs,
    abs_of_nonneg toReal_nonneg] at h
  exact h

theorem actualSkewGreen_eq_fourier (k : ℤ) :
    (actualSkewGreen k : ℂ) =
      SchroederAtoms.fourierCoeff (fun t => (1 - SchroederWalk.stepCharacteristic t)⁻¹) k := by
  unfold actualSkewGreen
  rw [ofReal_tsum]
  simp_rw [rawSkewOffset_eq_fourier]
  exact SchroederWalk.greenCoefficient_eq_fourierCoeff k

end SeparableSource.SchroederChildren

end
end Item38_SchroederGreenFourier

section Item38_SchroederTail

noncomputable section
open Filter Finset
open scoped Topology

namespace SeparableSize

def tailScale (n : ℕ) : ℝ := (n : ℝ) * Real.sqrt n

def singularCoefficient : ℝ := Real.sqrt (1 - radius ^ 2) / 4

private def scaledCentral (n : ℕ) : ℝ := (n.centralBinom : ℝ) / (4 : ℝ) ^ n

private theorem centralFactorial (n : ℕ) :
    (((2 * n).factorial : ℕ) : ℝ) =
      (n.centralBinom : ℝ) * (n.factorial : ℝ) ^ 2 := by
  rw [Nat.centralBinom_eq_two_mul_choose, pow_two, ← mul_assoc]
  exact_mod_cast (by
    simpa [Nat.two_mul, Nat.add_sub_cancel_left] using
      (Nat.choose_mul_factorial_mul_factorial (n := 2 * n) (k := n) (by omega)).symm)

private theorem wallis_central (n : ℕ) :
    Real.Wallis.W n * (2 * (n : ℝ) + 1) * (scaledCentral n) ^ 2 = 1 := by
  rw [Real.Wallis.W_eq_factorial_ratio, centralFactorial]
  have hc : (0 : ℝ) < n.centralBinom := by exact_mod_cast Nat.centralBinom_pos n
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hp : (2 : ℝ) ^ (4 * n) = ((4 : ℝ) ^ n) ^ 2 := by
    rw [← pow_mul, show 4 * n = 2 * (n * 2) by omega, pow_mul]
    norm_num
  rw [hp]
  unfold scaledCentral
  field_simp

private theorem atom_from_central (n : ℕ) :
    atom (n + 1) = scaledCentral n / (2 * (n + 1 : ℝ)) := by
  have h : (n + 1 : ℝ) * (catalan n : ℝ) = n.centralBinom := by
    exact_mod_cast succ_mul_catalan_eq_centralBinom n
  simp only [atom, scaledCentral]
  field_simp
  linear_combination h

private theorem atom_scale_square (n : ℕ) :
    (tailScale (n + 1) * atom (n + 1)) ^ 2 =
      (((n : ℝ) + 1) / (2 * (n : ℝ) + 1)) / (4 * Real.Wallis.W n) := by
  have hW := wallis_central n
  have hWp := Real.Wallis.W_pos n
  have hn : (0 : ℝ) ≤ n := cast_nonneg _
  have hc : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [atom_from_central]
  unfold tailScale
  push_cast
  rw [show ((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1) *
      (scaledCentral n / (2 * ((n : ℝ) + 1))) =
        Real.sqrt ((n : ℝ) + 1) * scaledCentral n / 2 by field_simp]
  rw [div_pow, mul_pow, sq_sqrt (by positivity)]
  field_simp
  nlinarith only [mul_left_cancel₀ (by norm_num : (4 : ℝ) ≠ 0)
    (congrArg (fun x : ℝ => 4 * x) hW), hW,
    congrArg (fun x : ℝ => (n + 1 : ℝ) * x) hW]

theorem atom_scale_tendsto :
    Tendsto (fun n => tailScale n * atom n) atTop (𝓝 (1 / (2 * Real.sqrt Real.pi))) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  have ht := Stirling.tendsto_self_div_two_mul_self_add_one.const_sub (1 : ℝ)
  have hratio : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / (2 * (n : ℝ) + 1))
      atTop (𝓝 (1 / 2 : ℝ)) := by
    have he (n : ℕ) : 1 - (n : ℝ) / (2 * (n : ℝ) + 1) =
        ((n : ℝ) + 1) / (2 * (n : ℝ) + 1) := by
      field_simp
      ring
    simpa only [he, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] using ht
  have hsq : Tendsto (fun n => (tailScale (n + 1) * atom (n + 1)) ^ 2)
      atTop (𝓝 (1 / (4 * Real.pi))) := by
    have h := hratio.div (Real.Wallis.tendsto_W_nhds_pi_div_two.const_mul (4 : ℝ))
      (by positivity : 4 * (Real.pi / 2) ≠ 0)
    change Tendsto (fun n : ℕ => (((n : ℝ) + 1) / (2 * (n : ℝ) + 1)) / (4 * Real.Wallis.W n))
      atTop _ at h
    simpa only [atom_scale_square, show (1 / 2 : ℝ) / (4 * (Real.pi / 2)) = 1 / (4 * Real.pi) by ring]
      using h
  have hc : ContinuousAt Real.sqrt (1 / (4 * Real.pi)) := Real.continuous_sqrt.continuousAt
  have hs := hc.tendsto.comp hsq
  change Tendsto (fun n : ℕ => Real.sqrt ((tailScale (n + 1) * atom (n + 1)) ^ 2))
    atTop (𝓝 (Real.sqrt (1 / (4 * Real.pi)))) at hs
  have he (n : ℕ) : Real.sqrt ((tailScale (n + 1) * atom (n + 1)) ^ 2) =
      tailScale (n + 1) * atom (n + 1) :=
    sqrt_sq (mul_nonneg (by unfold tailScale; positivity) (atom_nonneg _))
  have hlim : Real.sqrt (1 / (4 * Real.pi)) = 1 / (2 * Real.sqrt Real.pi) := by
    rw [Real.sqrt_div (by norm_num), Real.sqrt_one, sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num]
  simpa only [he, hlim] using hs

open PowerSeries in
private theorem atom_convolution (n : ℕ) :
    (∑ j ∈ range (n + 1), atom j * atom (n - j)) = 2 * atom n - (if n = 1 then 1 else 0) := by
  let a : PowerSeries ℝ := PowerSeries.mk atom
  have he : a ^ 2 = C (2 : ℝ) * a - X := by
    have hs : (1 - a) ^ 2 = 1 - X := atomSeries_square_root
    have htwo : (2 : PowerSeries ℝ) = C (2 : ℝ) := (map_ofNat (C (R := ℝ)) 2).symm
    rw [← htwo]
    linear_combination hs
  have h := congrArg (coeff n) he
  rw [pow_two, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk (fun p => coeff p.1 a * coeff p.2 a) n,
    map_sub, coeff_C_mul, coeff_X] at h
  simpa [a] using h

private theorem radius_sq_lt_half : radius ^ 2 < 1 / 2 := by
  obtain ⟨hr₀, hr₁⟩ := radius_bounds
  have hr₂ := (sq_le_sq₀ hr₀.le (show (0 : ℝ) ≤ 1 / 5 by norm_num)).mpr hr₁.le
  linarith

theorem atom_weight_tsum :
    (∑' j : ℕ, (radius ^ 2) ^ j * atom j) = 1 - Real.sqrt (1 - radius ^ 2) := by
  let r := radius ^ 2
  let a := fun n : ℕ => r ^ n * atom n
  have hr₀ : 0 ≤ r := sq_nonneg _
  have hr₁ : r < 1 / 2 := radius_sq_lt_half
  have hr : r < 1 := by linarith
  have hs₀ := (summable_geometric_of_lt_one hr₀ hr).mul_right (1 / 2 : ℝ)
  have ha (n : ℕ) : 0 ≤ a n := mul_nonneg (pow_nonneg hr₀ _) (atom_nonneg _)
  have hb (n : ℕ) : a n ≤ r ^ n * (1 / 2 : ℝ) :=
    mul_le_mul_of_nonneg_left (atom_le_half n) (pow_nonneg hr₀ _)
  have hs : Summable a := hs₀.of_nonneg_of_le ha hb
  have hnorm : Summable (fun n => ‖a n‖) := by
    simp_rw [norm_eq_abs, abs_of_nonneg (ha _)]
    exact hs
  let A := ∑' n, a n
  have hA : A ≤ 1 := by
    have h := hs.tsum_le_tsum hb hs₀
    rw [tsum_mul_right, tsum_geometric_of_lt_one hr₀ hr] at h
    have hr' : 0 < 1 - r := sub_pos.mpr hr
    have hg : (1 - r)⁻¹ ≤ 2 := by
      rw [← one_div, div_le_iff₀ hr']
      linarith
    exact h.trans (by linarith)
  have hp := hasSum_sum_range_mul_of_summable_norm hnorm hnorm
  have he (n : ℕ) :
      (∑ j ∈ range (n + 1), a j * a (n - j)) = 2 * a n - (if n = 1 then r else 0) := by
    have hsum : (∑ j ∈ range (n + 1), a j * a (n - j)) =
        r ^ n * ∑ j ∈ range (n + 1), atom j * atom (n - j) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j hj
      unfold a
      rw [mul_mul_mul_comm, ← pow_add, Nat.add_sub_of_le (by simpa using hj)]
    rw [hsum, atom_convolution, mul_sub]
    by_cases h : n = 1
    · subst n
      simp [a]
      ring
    · simp [h, a]
      ring
  simp_rw [he] at hp
  have hh : A * A = 2 * A - r :=
    hp.unique ((hs.hasSum.mul_left 2).sub (hasSum_ite_eq 1 r))
  have hsq : (1 - A) ^ 2 = 1 - r := by nlinarith only [hh]
  have heq : Real.sqrt (1 - r) = 1 - A := by
    rw [← hsq, sqrt_sq (by linarith)]
  change A = 1 - Real.sqrt (1 - r)
  linarith

private theorem cast_div_shift_tendsto (j : ℕ) :
    Tendsto (fun n : ℕ => (n : ℝ) / ((n - j : ℕ) : ℝ)) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds.div_atTop
    (tendsto_natCast_atTop_atTop.comp (tendsto_sub_atTop_nat j)) :
      Tendsto (fun n : ℕ => (j : ℝ) / ((n - j : ℕ) : ℝ)) atTop (𝓝 0)).const_add 1
  have h' : Tendsto (fun n : ℕ => 1 + (j : ℝ) / ((n - j : ℕ) : ℝ)) atTop (𝓝 1) := by
    simpa only [add_zero] using h
  refine h'.congr' (eventually_atTop.mpr ⟨j + 1, fun n hn => ?_⟩)
  have hn' : j ≤ n := by omega
  have hj : ((n - j : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : n - j ≠ 0)
  have hnj : (n : ℝ) = ((n - j : ℕ) : ℝ) + (j : ℝ) := by
    exact_mod_cast (Nat.sub_add_cancel hn').symm
  field_simp
  linarith only [hnj]

private theorem scale_shift_tendsto (j : ℕ) :
    Tendsto (fun n : ℕ => tailScale n / tailScale (n - j)) atTop (𝓝 1) := by
  have hq := cast_div_shift_tendsto j
  have hc : ContinuousAt Real.sqrt (1 : ℝ) := Real.continuous_sqrt.continuousAt
  have hs := hq.mul (hc.tendsto.comp hq)
  have h' : Tendsto (fun n : ℕ => ((n : ℝ) / ((n - j : ℕ) : ℝ)) *
      Real.sqrt ((n : ℝ) / ((n - j : ℕ) : ℝ))) atTop (𝓝 1) := by
    simpa only [Real.sqrt_one, mul_one, comp_apply] using hs
  refine h'.congr' (Eventually.of_forall (fun n => ?_))
  unfold tailScale
  change (n : ℝ) / (↑(n - j : ℕ) : ℝ) * Real.sqrt ((n : ℝ) / (↑(n - j : ℕ) : ℝ)) =
    ((n : ℝ) * Real.sqrt n) / ((↑(n - j : ℕ) : ℝ) * Real.sqrt (n - j : ℕ))
  rw [Real.sqrt_div (cast_nonneg n), mul_div_mul_comm]

theorem tailScale_add_ratio_tendsto (j : ℕ) :
    Tendsto (fun n => tailScale n / tailScale (n + j)) atTop (𝓝 1) := by
  have ht : Tendsto (fun n : ℕ => n + j) atTop atTop := (tendsto_add_atTop_iff_nat j).2 tendsto_id
  have h := ((scale_shift_tendsto j).comp ht).inv₀ (by norm_num)
  simpa only [comp_apply, Nat.add_sub_cancel, inv_div, inv_one] using h

private theorem atom_shift_scaled_tendsto (j : ℕ) :
    Tendsto (fun n => tailScale n * atom (n - j)) atTop (𝓝 (1 / (2 * Real.sqrt Real.pi))) := by
  have h := (scale_shift_tendsto j).mul (atom_scale_tendsto.comp (tendsto_sub_atTop_nat j))
  have h' : Tendsto (fun n => (tailScale n / tailScale (n - j)) *
      (tailScale (n - j) * atom (n - j))) atTop (𝓝 (1 / (2 * Real.sqrt Real.pi))) := by
    simpa only [one_mul, comp_apply] using h
  refine h'.congr' (eventually_atTop.mpr ⟨j + 1, fun n hn => ?_⟩)
  have hn' : 0 < n - j := by omega
  have hz : tailScale (n - j) ≠ 0 := by unfold tailScale; positivity
  rw [← mul_assoc, div_mul_cancel₀ _ hz]

private def scaledConvTerm (n j : ℕ) : ℝ :=
  if j ∈ Ioo 0 n then (radius ^ 2) ^ j * atom j * (tailScale n * atom (n - j)) else 0

private theorem scaledConvTerm_tendsto (j : ℕ) :
    Tendsto (fun n => scaledConvTerm n j) atTop
      (𝓝 ((radius ^ 2) ^ j * atom j * (1 / (2 * Real.sqrt Real.pi)))) := by
  by_cases hj : j = 0
  · subst j
    simp [scaledConvTerm, atom]
  refine ((atom_shift_scaled_tendsto j).const_mul ((radius ^ 2) ^ j * atom j)).congr'
    (eventually_atTop.mpr ⟨j + 1, fun n hn => ?_⟩)
  simp [scaledConvTerm, Finset.mem_Ioo, Nat.pos_of_ne_zero hj, show j < n by omega]

private theorem scaledConvTerm_bound (n j : ℕ) :
    ‖scaledConvTerm n j‖ ≤ (4 * radius ^ 2) ^ j * (1 / 4) := by
  unfold scaledConvTerm
  split_ifs with hj
  · obtain ⟨hj₀, hj₁⟩ := Finset.mem_Ioo.mp hj
    have hscale : 0 ≤ tailScale n := by unfold tailScale; positivity
    have hshift := atom_shift_bound (n - j) j
    rw [Nat.sub_add_cancel hj₁.le] at hshift
    have ha := (atom_size_bounds (by omega : 0 < n)).2
    change tailScale n * atom n ≤ 1 / 2 at ha
    have hmul : tailScale n * atom (n - j) ≤ 4 ^ j * (1 / 2 : ℝ) := by
      calc
        _ ≤ tailScale n * (4 ^ j * atom n) := mul_le_mul_of_nonneg_left hshift hscale
        _ = 4 ^ j * (tailScale n * atom n) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left ha (by positivity)
    have hnon : 0 ≤ (radius ^ 2) ^ j * atom j * (tailScale n * atom (n - j)) :=
      mul_nonneg (mul_nonneg (by positivity) (atom_nonneg _)) (mul_nonneg hscale (atom_nonneg _))
    rw [norm_eq_abs, abs_of_nonneg hnon]
    calc
      _ ≤ (radius ^ 2) ^ j * (1 / 2) * (4 ^ j * (1 / 2 : ℝ)) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left (atom_le_half _) (by positivity))
          hmul (mul_nonneg hscale (atom_nonneg _)) (by positivity)
      _ = _ := by rw [mul_pow]; ring
  · simp
    positivity

private theorem scaledConvolution_tendsto :
    Tendsto (fun n => tailScale n * ∑ j ∈ Ioo 0 n, (radius ^ 2) ^ j * atom j * atom (n - j)) atTop
      (𝓝 ((1 - Real.sqrt (1 - radius ^ 2)) * (1 / (2 * Real.sqrt Real.pi)))) := by
  have hr₀ : 0 ≤ 4 * radius ^ 2 := by positivity
  have hr : 4 * radius ^ 2 < 1 := by
    have hs := (sq_le_sq₀ radius_bounds.1.le (show (0 : ℝ) ≤ 1 / 5 by norm_num)).mpr radius_bounds.2.le
    linarith
  have hbound := (summable_geometric_of_lt_one hr₀ hr).mul_right (1 / 4 : ℝ)
  have he (n : ℕ) : (∑' j, scaledConvTerm n j) =
      tailScale n * ∑ j ∈ Ioo 0 n, (radius ^ 2) ^ j * atom j * atom (n - j) := by
    simp_rw [scaledConvTerm]
    rw [tsum_eq_sum (s := Ioo 0 n) (fun j hj => if_neg hj), mul_sum]
    exact sum_congr rfl (fun j hj => by rw [if_pos hj]; ring)
  have h := tendsto_tsum_of_dominated_convergence hbound scaledConvTerm_tendsto
    (Eventually.of_forall scaledConvTerm_bound)
  simpa only [he, tsum_mul_right, atom_weight_tsum] using h

theorem smallSchroder_scale_tendsto :
    Tendsto (fun n => tailScale n * ((smallSchroder n : ℝ) * radius ^ n)) atTop
      (𝓝 (singularCoefficient / (2 * Real.sqrt Real.pi))) := by
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg radius)
    (show radius ^ 2 < 1 by linarith [radius_sq_lt_half])
  have hproduct := hp.mul atom_scale_tendsto
  have h := ((atom_scale_tendsto.add hproduct).sub scaledConvolution_tendsto).const_mul (1 / 4 : ℝ)
  have ht : Tendsto (fun n => (1 / 4 : ℝ) * (tailScale n * atom n +
      (radius ^ 2) ^ n * (tailScale n * atom n) -
      tailScale n * ∑ j ∈ Ioo 0 n, (radius ^ 2) ^ j * atom j * atom (n - j))) atTop
        (𝓝 (singularCoefficient / (2 * Real.sqrt Real.pi))) := by
    have he : (1 / 4 : ℝ) * (1 / (2 * Real.sqrt Real.pi) + 0 * (1 / (2 * Real.sqrt Real.pi)) -
        (1 - Real.sqrt (1 - radius ^ 2)) * (1 / (2 * Real.sqrt Real.pi))) =
        singularCoefficient / (2 * Real.sqrt Real.pi) := by unfold singularCoefficient; ring
    simpa only [he, Pi.add_apply, Pi.mul_apply, Pi.sub_apply] using h
  refine ht.congr' (eventually_atTop.mpr ⟨2, fun n hn => ?_⟩)
  linear_combination -(tailScale n / 4) * smallSchroder_size_convolution hn

end SeparableSize

end
end Item38_SchroederTail

section Item38_SchroederSkewTail

noncomputable section
open Filter
open scoped Topology

namespace SchroederSkewTail

open SeparableSize (radius radius_bounds tailScale singularCoefficient)
open SchroederAtoms (criticalMass)

def listCoefficient : ℕ → ℝ
  | 0 => 1
  | 1 => radius
  | n + 2 => 2 * ((smallSchroder (n + 2) : ℝ) * radius ^ (n + 2))

theorem listCoefficient_eq {n : ℕ} (hn : 2 ≤ n) :
    listCoefficient n = 2 * ((smallSchroder n : ℝ) * radius ^ n) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  rfl

theorem listCoefficient_nonneg (n : ℕ) : 0 ≤ listCoefficient n := by
  match n with
  | 0 => norm_num [listCoefficient]
  | 1 => exact radius_bounds.1.le
  | n + 2 =>
    rw [listCoefficient_eq (by omega)]
    exact mul_nonneg (by norm_num) (mul_nonneg (cast_nonneg _) (pow_nonneg radius_bounds.1.le _))

private theorem mass_ne_zero : criticalMass ≠ 0 := by
  unfold criticalMass
  have : 0 < 1 - Real.sqrt 2 / 2 := by
    nlinarith [sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), sqrt_nonneg 2]
  exact this.ne'

theorem listCoefficient_singleMass (n : ℕ) :
    listCoefficient n = 2 * criticalMass * SchroederLaw.singleMass n +
      (if n = 0 then 1 else 0) - (if n = 1 then radius else 0) := by
  have h :
      2 * criticalMass * SchroederLaw.singleMass n =
      2 * ((SchroederLaw.leafCount n : ℝ) * radius ^ n) := by
    change 2 * criticalMass * (((SchroederLaw.leafCount n : ℝ) * radius ^ n) / criticalMass) = _
    field_simp [mass_ne_zero]
  rw [h]
  match n with
  | 0 => norm_num [listCoefficient, SchroederLaw.leafCount]
  | 1 => simp [listCoefficient, SchroederLaw.leafCount]; ring
  | n + 2 => simp [listCoefficient, SchroederLaw.leafCount]

theorem listCoefficient_hasSum : HasSum listCoefficient (Real.sqrt 2) := by
  have h := ((SchroederLaw.singleMass_normalized.mul_left (2 * criticalMass)).add
    (hasSum_ite_eq (0 : ℕ) (1 : ℝ))).sub (hasSum_ite_eq (1 : ℕ) radius)
  have hval : 2 * criticalMass * 1 + 1 - radius = Real.sqrt 2 := by
    unfold radius criticalMass
    ring
  rw [hval] at h
  exact h.congr_fun listCoefficient_singleMass

theorem listCoefficient_scale_tendsto :
    Tendsto (fun n => tailScale n * listCoefficient n) atTop
      (𝓝 (singularCoefficient / Real.sqrt Real.pi)) := by
  have h := SeparableSize.smallSchroder_scale_tendsto.const_mul (2 : ℝ)
  have hval : 2 * (singularCoefficient / (2 * Real.sqrt Real.pi)) =
      singularCoefficient / Real.sqrt Real.pi := by ring
  rw [hval] at h
  refine h.congr' (eventually_atTop.mpr ⟨2, fun n hn => ?_⟩)
  change 2 * (tailScale n * ((smallSchroder n : ℝ) * radius ^ n)) =
    tailScale n * listCoefficient n
  rw [listCoefficient_eq hn]
  ring

private theorem listCoefficient_shift_tendsto (j : ℕ) :
    Tendsto (fun k => tailScale k * listCoefficient (k + j)) atTop
      (𝓝 (singularCoefficient / Real.sqrt Real.pi)) := by
  have ht : Tendsto (fun n : ℕ => n + j) atTop atTop := (tendsto_add_atTop_iff_nat j).2 tendsto_id
  have h := (SeparableSize.tailScale_add_ratio_tendsto j).mul (listCoefficient_scale_tendsto.comp ht)
  have h' : Tendsto (fun k => (tailScale k / tailScale (k + j)) *
      (tailScale (k + j) * listCoefficient (k + j))) atTop
        (𝓝 (singularCoefficient / Real.sqrt Real.pi)) := by
    simpa only [one_mul, comp_apply] using h
  refine h'.congr' (eventually_atTop.mpr ⟨1, fun n hn => ?_⟩)
  have hn' : 0 < n + j := by omega
  have hne : tailScale (n + j) ≠ 0 := by unfold tailScale; positivity
  rw [← mul_assoc, div_mul_cancel₀ _ hne]

private theorem listCoefficient_scale_bound {n : ℕ} (hn : 2 ≤ n) :
    tailScale n * listCoefficient n ≤ 1 / 2 := by
  have h := (SeparableSize.smallSchroder_size_bounds hn).2
  change tailScale n * ((smallSchroder n : ℝ) * radius ^ n) ≤ 1 / 4 at h
  rw [listCoefficient_eq hn]
  linarith only [h]

def correlation (k : ℕ) : ℝ := ∑' j : ℕ, listCoefficient j * listCoefficient (j + k)

def skewTailCoefficient : ℝ := Real.sqrt (2 / Real.pi) * singularCoefficient

theorem correlation_scale_tendsto :
    Tendsto (fun k => tailScale k * correlation k) atTop (𝓝 skewTailCoefficient) := by
  let f := fun k j : ℕ => listCoefficient j * (tailScale k * listCoefficient (k + j))
  have hf (j : ℕ) : Tendsto (fun k => f k j) atTop
      (𝓝 (listCoefficient j * (singularCoefficient / Real.sqrt Real.pi))) :=
    (listCoefficient_shift_tendsto j).const_mul (listCoefficient j)
  have hbound : ∀ᶠ k in atTop, ∀ j : ℕ, ‖f k j‖ ≤ listCoefficient j * (1 / 2 : ℝ) := by
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with k hk j
    have hs : tailScale k ≤ tailScale (k + j) := by
      unfold tailScale
      gcongr <;> omega
    have hk' : 2 ≤ k + j := by omega
    have hn : 0 ≤ f k j := mul_nonneg (listCoefficient_nonneg _) (mul_nonneg
      (by unfold tailScale; positivity) (listCoefficient_nonneg _))
    rw [norm_eq_abs, abs_of_nonneg hn]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right hs (listCoefficient_nonneg _)).trans (listCoefficient_scale_bound hk'))
      (listCoefficient_nonneg _)
  have h := tendsto_tsum_of_dominated_convergence (listCoefficient_hasSum.summable.mul_right (1 / 2 : ℝ)) hf hbound
  have he (k : ℕ) : (∑' j, f k j) = tailScale k * correlation k := by
    rw [correlation, ← tsum_mul_left]
    apply tsum_congr
    intro j
    unfold f
    rw [Nat.add_comm k j]
    ring
  have hval : Real.sqrt 2 * (singularCoefficient / Real.sqrt Real.pi) = skewTailCoefficient := by
    unfold skewTailCoefficient
    rw [Real.sqrt_div (by norm_num)]
    ring
  simpa only [he, tsum_mul_right, listCoefficient_hasSum.tsum_eq, hval] using h

end SchroederSkewTail

end
end Item38_SchroederSkewTail

section Item38_SchroederSkewLaw

noncomputable section
open Filter
open scoped ComplexConjugate Topology

namespace SchroederSkewTail

open SchroederAtoms (sideSeries characteristic mode)
open SeparableSize (radius radius_bounds tailScale)

private theorem sideSeries_product (z : ℂ) :
    (1 + 2 * sideSeries z - z) * (1 - sideSeries z) = 1 := by
  have hd : (SchroederAtoms.discriminant z ^ (1 / 2 : ℂ)) ^ (2 : ℕ) =
      SchroederAtoms.discriminant z := by
    rw [← Complex.cpow_nat_mul]
    norm_num
  unfold sideSeries SchroederAtoms.discriminant
  unfold SchroederAtoms.discriminant at hd
  linear_combination -hd / 8

private theorem mode_zero (t : ℝ) : mode 0 t = 1 := by simp [mode]

private theorem mode_one (t : ℝ) : mode 1 t = exp (Complex.I * t) := by
  simp [mode]

private theorem listCoefficient_characteristic (t : ℝ) :
    HasSum (fun n : ℕ => (listCoefficient n : ℂ) * mode (n : ℤ) t)
      ((1 - sideSeries ((radius : ℂ) * exp (Complex.I * t)))⁻¹) := by
  let z := (radius : ℂ) * exp (Complex.I * t)
  let q := sideSeries z
  have hc := (SchroederLaw.singleMass_characteristic t).mul_left (2 * (SchroederAtoms.criticalMass : ℂ))
  have hp := (hc.add (hasSum_ite_eq (0 : ℕ) (1 : ℂ))).sub (hasSum_ite_eq (1 : ℕ) z)
  have hne : (SchroederAtoms.criticalMass : ℂ) ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    unfold SchroederAtoms.criticalMass
    have : 0 < 1 - Real.sqrt 2 / 2 := by
      nlinarith [sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), sqrt_nonneg 2]
    exact this.ne'
  have hv : 2 * (SchroederAtoms.criticalMass : ℂ) * characteristic t + 1 - z =
      (1 - q)⁻¹ := by
    have hM : 2 * (SchroederAtoms.criticalMass : ℂ) * characteristic t = 2 * q := by
      change 2 * (SchroederAtoms.criticalMass : ℂ) * (q / (SchroederAtoms.criticalMass : ℂ)) = _
      field_simp [hne]
    rw [hM, ← one_div, eq_div_iff]
    · linear_combination sideSeries_product z
    · intro h
      have h' := sideSeries_product z
      change (1 + 2 * q - z) * (1 - q) = 1 at h'
      simp [h] at h'
  rw [hv] at hp
  refine hp.congr_fun (fun n => ?_)
  rw [listCoefficient_singleMass]
  push_cast
  by_cases h0 : n = 0
  · subst n
    simp [mode_zero]
  by_cases h1 : n = 1
  · subst n
    simp [mode_one, z]
    ring
  simp [h0, h1]
  ring

private def signedIndex (p : ℕ × ℕ) : ℤ := (p.1 : ℤ) - p.2

private def pairWeight (p : ℕ × ℕ) : ℝ :=
  if p = (0, 0) then 0 else listCoefficient p.1 * listCoefficient p.2

private theorem pairWeight_nonneg (p : ℕ × ℕ) : 0 ≤ pairWeight p := by
  unfold pairWeight
  split
  · exact le_rfl
  · exact mul_nonneg (listCoefficient_nonneg _) (listCoefficient_nonneg _)

private theorem pairWeight_summable : Summable pairWeight := by
  have hs := listCoefficient_hasSum.summable
  have h := hs.mul_of_nonneg hs listCoefficient_nonneg listCoefficient_nonneg
  apply h.of_nonneg_of_le pairWeight_nonneg
  intro p
  unfold pairWeight
  split
  · exact mul_nonneg (listCoefficient_nonneg _) (listCoefficient_nonneg _)
  · exact le_rfl

private theorem pairWeight_mode (t : ℝ) (p : ℕ × ℕ) :
    (pairWeight p : ℂ) * mode (signedIndex p) t =
      ((listCoefficient p.1 : ℂ) * mode (p.1 : ℤ) t) *
        conj ((listCoefficient p.2 : ℂ) * mode (p.2 : ℤ) t) -
      (if p = (0, 0) then 1 else 0) := by
  by_cases h : p = (0, 0)
  · subst p
    simp [pairWeight, listCoefficient, mode_zero]
  have he : mode (p.1 : ℤ) t * conj (mode (p.2 : ℤ) t) = mode (signedIndex p) t := by
    unfold mode signedIndex
    rw [← exp_conj, ← exp_add]
    simp only [map_mul, Complex.conj_I, conj_ofReal, Int.cast_natCast, map_natCast]
    push_cast
    congr 1
    ring
  simp only [pairWeight, if_neg h, Complex.ofReal_mul, map_mul, conj_ofReal, sub_zero]
  rw [mul_mul_mul_comm, he]

private theorem pairWeight_characteristic (t : ℝ) :
    HasSum (fun p => (pairWeight p : ℂ) * mode (signedIndex p) t)
      (SchroederWalk.stepCharacteristic t) := by
  let z := (radius : ℂ) * exp (Complex.I * t)
  let q := sideSeries z
  let a := fun n : ℕ => (listCoefficient n : ℂ) * mode (n : ℤ) t
  let b := fun n : ℕ => conj (a n)
  have ha : Summable (fun n => ‖a n‖) := by
    simpa only [a, norm_mul, SchroederAtoms.norm_mode, mul_one, norm_real,
      norm_eq_abs, abs_of_nonneg (listCoefficient_nonneg _)] using listCoefficient_hasSum.summable
  have hb : Summable (fun n => ‖b n‖) := by simpa only [b, Complex.norm_conj] using ha
  have hprod := tsum_mul_tsum_of_summable_norm ha hb
  have hA : (∑' n, a n) = (1 - q)⁻¹ := (listCoefficient_characteristic t).tsum_eq
  have hB : (∑' n, b n) = conj ((1 - q)⁻¹) := by
    unfold b
    rw [← Complex.conj_tsum, hA]
  rw [hA, hB] at hprod
  have hs : HasSum (fun p : ℕ × ℕ => a p.1 * b p.2)
      ((1 - q)⁻¹ * conj ((1 - q)⁻¹)) := by
    rw [hprod]
    exact (summable_mul_of_summable_norm ha hb).hasSum
  have h := hs.sub (hasSum_ite_eq ((0, 0) : ℕ × ℕ) (1 : ℂ))
  have hv : (1 - q)⁻¹ * conj ((1 - q)⁻¹) - 1 = SchroederWalk.stepCharacteristic t := by
    rw [map_inv₀, ← mul_inv, Complex.mul_conj', ← Complex.ofReal_pow]
    have he : (SchroederAtoms.criticalMass : ℂ) * characteristic t = q := by
      change (SchroederAtoms.criticalMass : ℂ) * (q / (SchroederAtoms.criticalMass : ℂ)) = _
      have hne : (SchroederAtoms.criticalMass : ℂ) ≠ 0 := by
        apply Complex.ofReal_ne_zero.mpr
        unfold SchroederAtoms.criticalMass
        have : 0 < 1 - Real.sqrt 2 / 2 := by
          nlinarith [sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), sqrt_nonneg 2]
        exact this.ne'
      field_simp [hne]
    change ((‖1 - q‖ ^ 2 : ℝ) : ℂ)⁻¹ - 1 =
      ((1 / ‖1 - (SchroederAtoms.criticalMass : ℂ) * characteristic t‖ ^ 2 - 1 : ℝ) : ℂ)
    rw [he]
    simp only [one_div, ofReal_sub, Complex.ofReal_inv, ofReal_one]
  rw [hv] at h
  exact h.congr_fun (pairWeight_mode t)

def stepCoefficient (k : ℤ) : ℝ :=
  ∑' p : {p : ℕ × ℕ // signedIndex p = k}, pairWeight p

theorem stepCoefficient_nonneg (k : ℤ) : 0 ≤ stepCoefficient k :=
  tsum_nonneg (fun _ => pairWeight_nonneg _)

private theorem signedIndex_swap (p : ℕ × ℕ) : signedIndex p.swap = -signedIndex p := by
  change (p.2 : ℤ) - p.1 = -((p.1 : ℤ) - p.2)
  ring

private theorem pairWeight_swap (p : ℕ × ℕ) : pairWeight p.swap = pairWeight p := by
  obtain ⟨a, b⟩ := p
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [pairWeight, ha, hb, mul_comm]

theorem stepCoefficient_neg (k : ℤ) : stepCoefficient (-k) = stepCoefficient k := by
  let e : {p : ℕ × ℕ // signedIndex p = k} ≃ {p : ℕ × ℕ // signedIndex p = -k} :=
    { toFun := fun p => ⟨p.1.swap, by rw [signedIndex_swap, p.2]⟩
      invFun := fun p => ⟨p.1.swap, by rw [signedIndex_swap, p.2, neg_neg]⟩
      left_inv := fun p => Subtype.ext (Prod.swap_swap p.1)
      right_inv := fun p => Subtype.ext (Prod.swap_swap p.1) }
  unfold stepCoefficient
  rw [← e.tsum_eq]
  exact tsum_congr fun p => pairWeight_swap p.1

theorem stepCoefficient_summable : Summable stepCoefficient := by
  let e := sigmaFiberEquiv signedIndex
  have h : Summable (fun p => pairWeight (e p)) := pairWeight_summable.comp_injective e.injective
  exact h.sigma

theorem stepCoefficient_characteristic (t : ℝ) :
    HasSum (fun k : ℤ => (stepCoefficient k : ℂ) * mode k t)
      (SchroederWalk.stepCharacteristic t) := by
  let f := fun p => (pairWeight p : ℂ) * mode (signedIndex p) t
  have hf : HasSum f (SchroederWalk.stepCharacteristic t) := pairWeight_characteristic t
  refine (hf.tsum_fiberwise signedIndex).congr_fun (fun k => ?_)
  change (stepCoefficient k : ℂ) * mode k t = ∑' p : {p : ℕ × ℕ // signedIndex p = k}, f p.1
  have hk (p : {p : ℕ × ℕ // signedIndex p = k}) : f p.1 = (pairWeight p.1 : ℂ) * mode k t := by
    simp only [f, p.2]
  simp_rw [hk, tsum_mul_right, ← ofReal_tsum]
  rfl

theorem stepCoefficient_eq_correlation {k : ℕ} (hk : 0 < k) :
    stepCoefficient (k : ℤ) = correlation k := by
  let e : ℕ ≃ {p : ℕ × ℕ // signedIndex p = (k : ℤ)} :=
    { toFun := fun j => ⟨(j + k, j), by unfold signedIndex; push_cast; ring⟩
      invFun := fun p => p.1.2
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨⟨a, b⟩, hp⟩
        change (a : ℤ) - b = k at hp
        apply Subtype.ext
        apply Prod.ext
        · change b + k = a
          omega
        · rfl }
  unfold stepCoefficient correlation
  rw [← e.tsum_eq]
  apply tsum_congr
  intro j
  change pairWeight (j + k, j) = listCoefficient j * listCoefficient (j + k)
  have hne : (j + k, j) ≠ ((0, 0) : ℕ × ℕ) := fun h => by
    have hfst := congrArg Prod.fst h
    change j + k = 0 at hfst
    omega
  simp [pairWeight, hne, mul_comm]

theorem stepCoefficient_scale_tendsto :
    Tendsto (fun k : ℕ => tailScale k * stepCoefficient (k : ℤ)) atTop
      (𝓝 skewTailCoefficient) := by
  refine correlation_scale_tendsto.congr' (eventually_atTop.mpr ⟨1, fun k hk => ?_⟩)
  change tailScale k * correlation k = tailScale k * stepCoefficient (k : ℤ)
  rw [stepCoefficient_eq_correlation (by omega)]

theorem eq_stepCoefficient_of_characteristic (k : ℤ) (p : ℤ → ℂ)
    (hp : Summable (fun j => ‖p j‖))
    (hc : ∀ t : ℝ, HasSum (fun j => p j * mode j t) (SchroederWalk.stepCharacteristic t)) :
    p k = (stepCoefficient k : ℂ) := by
  have hs : Summable (fun k : ℤ => ‖(stepCoefficient k : ℂ)‖) := by
    simpa only [norm_real, norm_eq_abs, abs_of_nonneg (stepCoefficient_nonneg _)] using
      stepCoefficient_summable
  exact (SchroederAtoms.fourierCoeff_eq_of_hasSum _ k p hp hc).symm.trans
    (SchroederAtoms.fourierCoeff_eq_of_hasSum _ k (fun k => (stepCoefficient k : ℂ)) hs
      stepCoefficient_characteristic)

end SchroederSkewTail

namespace SeparableSource.SchroederChildren

theorem actualSkewStep_eq_stepCoefficient (k : ℤ) :
    (rawPrefixOffset false 1 0 k).toReal = SchroederSkewTail.stepCoefficient k := by
  have hroot : ∀ s : Bool, (∑' r : RootRecord s, criticalWeight r.sideSize) = 1 :=
    rootRecord_weight_normalized
  have hs := summable_toReal (f := rawPrefixOffset false 1 0)
    (by rw [rawPrefixOffset_normalized hroot]; exact one_ne_top)
  have hnorm : Summable (fun y : ℤ => ‖((rawPrefixOffset false 1 0 y).toReal : ℂ)‖) := by
    simpa only [norm_real, norm_eq_abs, abs_of_nonneg toReal_nonneg] using hs
  apply Complex.ofReal_injective
  apply SchroederSkewTail.eq_stepCoefficient_of_characteristic k _ hnorm
  intro t
  simpa [prefixSkewSteps] using rawPrefixOffset_characteristic false 0 t

theorem actualSkewStep_scale_tendsto :
    Filter.Tendsto (fun k : ℕ => SeparableSize.tailScale k * (rawPrefixOffset false 1 0 (k : ℤ)).toReal)
      Filter.atTop (nhds SchroederSkewTail.skewTailCoefficient) := by
  simp_rw [actualSkewStep_eq_stepCoefficient]
  exact SchroederSkewTail.stepCoefficient_scale_tendsto

theorem actualSkewStep_symmetric (k : ℤ) :
    (rawPrefixOffset false 1 0 (-k)).toReal = (rawPrefixOffset false 1 0 k).toReal := by
  simp_rw [actualSkewStep_eq_stepCoefficient]
  exact SchroederSkewTail.stepCoefficient_neg k

end SeparableSource.SchroederChildren

end
end Item38_SchroederSkewLaw

section Item38_SchroederRecordCoverage

noncomputable section
open scoped BigOperators ENNReal
open Filter

namespace SeparableSource.SchroederChildren

private def sizeMoment : ℝ≥0∞ := ∑' n : ℕ,
  ofReal ((smallSchroder n : ℝ) * criticalRadius ^ n * (n : ℝ) ^ (1 / 3 : ℝ))

private theorem sizeMoment_ne_top : sizeMoment ≠ ∞ :=
  summable_criticalSize_thirdMoment.tsum_ofReal_ne_top

private theorem fittingTree_moment (s : Bool) :
    (∑' t : FittingTree s, criticalWeight t.1.1 * thirdPower t.1.1) = sizeMoment := by
  let size := fun t : FittingTree s => t.1.1
  rw [← (sigmaFiberEquiv size).tsum_eq, tsum_sigma']
  apply tsum_congr
  intro n
  have ht : ∀ t : {t : FittingTree s // size t = n},
      thirdPower t.1.1.1 = thirdPower n := fun t => congrArg thirdPower t.2
  change (∑' t : {t : FittingTree s // size t = n},
      criticalWeight t.1.1.1 * thirdPower t.1.1.1) = _
  simp_rw [ht]
  have hweight : (∑' t : {t : FittingTree s // size t = n}, criticalWeight t.1.1.1) =
      ofReal (SchroederLaw.singleMass n * SchroederAtoms.criticalMass) :=
    tsum_fittingTree_weight_by_size s n
  rw [ENNReal.tsum_mul_right, hweight]
  obtain rfl | hn := Nat.eq_zero_or_pos n
  · norm_num [thirdPower, Real.zero_rpow]
  · rw [SchroederLaw.singleMass_eq_fittingTrees s hn, card_fittingTrees_eq_smallSchroder s hn]
    have hm : SchroederAtoms.criticalMass ≠ 0 := by
      unfold SchroederAtoms.criticalMass
      nlinarith [sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), sqrt_nonneg 2]
    rw [div_mul_cancel₀ _ hm, thirdPower, ← ENNReal.ofReal_mul' (rpow_nonneg (by positivity) _)]
    rfl

private def tilt : ℝ≥0∞ := (4 : ℝ≥0∞)⁻¹ * (1 + sizeMoment)⁻¹

private theorem tilt_ne_zero : tilt ≠ 0 := by
  unfold tilt
  apply mul_ne_zero
  · norm_num
  · exact ENNReal.inv_ne_zero.mpr (add_ne_top.mpr ⟨one_ne_top, sizeMoment_ne_top⟩)

private theorem tilt_moment_le : tilt * sizeMoment ≤ (4 : ℝ≥0∞)⁻¹ := by
  have hfin : 1 + sizeMoment ≠ ∞ := add_ne_top.mpr ⟨one_ne_top, sizeMoment_ne_top⟩
  have hpos : 1 + sizeMoment ≠ 0 := by positivity
  have hm : sizeMoment ≤ 1 + sizeMoment := le_add_self
  calc
    _ ≤ tilt * (1 + sizeMoment) := by gcongr
    _ = _ := by rw [tilt, mul_assoc, ENNReal.inv_mul_cancel hpos hfin, mul_one]

private def tiltedTreeWeight {s : Bool} (t : FittingTree s) : ℝ≥0∞ :=
  criticalWeight t.1.1 * (1 + tilt * thirdPower t.1.1)

private theorem tilted_tree_mass_lt_one (s : Bool) :
    (∑' t : FittingTree s, tiltedTreeWeight t) < 1 := by
  have hterm (t : FittingTree s) : tiltedTreeWeight t =
      criticalWeight t.1.1 + tilt * (criticalWeight t.1.1 * thirdPower t.1.1) := by
    unfold tiltedTreeWeight
    ring
  simp_rw [hterm]
  rw [tsum_add, ENNReal.tsum_mul_left, fittingTree_moment]
  have hw : (∑' t : FittingTree s, criticalWeight t.1.1) = ofReal SchroederAtoms.criticalMass :=
    tsum_fittingTree_weight s
  rw [hw]
  have hm : ofReal SchroederAtoms.criticalMass ≤ (2 : ℝ≥0∞)⁻¹ := by
    have h : SchroederAtoms.criticalMass ≤ (2 : ℝ)⁻¹ := by
      unfold SchroederAtoms.criticalMass
      nlinarith [sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), sqrt_nonneg 2]
    simpa [ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)] using ofReal_le_ofReal h
  refine (add_le_add hm tilt_moment_le).trans_lt ?_
  have htwo : (2 : ℝ≥0∞)⁻¹ = ofReal ((2 : ℝ)⁻¹) := by
    rw [ofReal_inv_of_pos (by norm_num)]
    norm_num
  have hfour : (4 : ℝ≥0∞)⁻¹ = ofReal ((4 : ℝ)⁻¹) := by
    rw [ofReal_inv_of_pos (by norm_num)]
    norm_num
  rw [htwo, hfour, ← ofReal_add (by norm_num) (by norm_num), ENNReal.ofReal_lt_one]
  norm_num

private theorem forest_score_le {s : Bool} (l : List (FittingTree s)) :
    thirdPower (l.map (fun t => t.1.1)).sum ≤ (l.map (fun t => thirdPower t.1.1)).sum := by
  induction l with
  | nil => norm_num [thirdPower, Real.zero_rpow]
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (thirdPower_add_le _ _).trans (add_le_add le_rfl ih)

private theorem forest_tilt_le {s : Bool} (l : List (FittingTree s)) :
    (l.map (fun t => criticalWeight t.1.1)).prod *
        (1 + tilt * (l.map (fun t => thirdPower t.1.1)).sum) ≤ (l.map tiltedTreeWeight).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, tiltedTreeWeight] at ⊢
    let u := thirdPower a.1.1
    let v := (l.map (fun t => thirdPower t.1.1)).sum
    have hsub : 1 + tilt * (u + v) ≤ (1 + tilt * u) * (1 + tilt * v) := by
      have h : (1 + tilt * u) * (1 + tilt * v) =
          (1 + tilt * (u + v)) + (tilt * u) * (tilt * v) := by ring
      rw [h]
      exact le_self_add
    calc
      _ ≤ (criticalWeight a.1.1 * (l.map (fun t => criticalWeight t.1.1)).prod) *
            ((1 + tilt * u) * (1 + tilt * v)) := by gcongr
      _ = (criticalWeight a.1.1 * (1 + tilt * u)) *
            ((l.map (fun t => criticalWeight t.1.1)).prod * (1 + tilt * v)) := by ac_rfl
      _ ≤ _ := by gcongr

private theorem root_tilt_le (s : Bool) (r : RootRecord s) :
    let p := rootRecordPairsEquiv s r
    tilt * (criticalWeight r.sideSize * thirdPower r.sideSize) ≤
      (p.1.1.map tiltedTreeWeight).prod * (p.1.2.map tiltedTreeWeight).prod := by
  dsimp only
  let p := rootRecordPairsEquiv s r
  let l := p.1.1 ++ p.1.2
  have hs : r.sideSize = (l.map (fun t => t.1.1)).sum := by
    simpa only [l, List.map_append, List.sum_append] using rootRecordPairsEquiv_sideSize s r
  have hw : criticalWeight r.sideSize = (l.map (fun t => criticalWeight t.1.1)).prod := by
    rw [hs]
    exact list_pow_sideSize (ofReal criticalRadius) (fun t => t.1.1) l
  have hscore : thirdPower r.sideSize ≤ (l.map (fun t => thirdPower t.1.1)).sum :=
    hs.symm ▸ forest_score_le l
  calc
    _ = criticalWeight r.sideSize * (tilt * thirdPower r.sideSize) := by ac_rfl
    _ ≤ (l.map (fun t => criticalWeight t.1.1)).prod *
          (1 + tilt * (l.map (fun t => thirdPower t.1.1)).sum) := by
      rw [hw]
      have hscaled : tilt * thirdPower r.sideSize ≤
          tilt * (l.map (fun t => thirdPower t.1.1)).sum := by gcongr
      have hcharge := hscaled.trans (le_add_self (b := (1 : ℝ≥0∞)))
      gcongr
    _ ≤ (l.map tiltedTreeWeight).prod := forest_tilt_le l
    _ = _ := by simp [l, p, List.map_append, List.prod_append]

theorem root_record_moment_ne_top (s : Bool) :
    (∑' r : RootRecord s, criticalWeight r.sideSize * thirdPower r.sideSize) ≠ ∞ := by
  let w := fun t : FittingTree (!s) => tiltedTreeWeight t
  let v := ∑' l : List (FittingTree (!s)), (l.map w).prod
  have hv : v ≠ ∞ := by
    change (∑' l : List (FittingTree (!s)), (l.map w).prod) ≠ ∞
    rw [tsum_list_weight, ENNReal.inv_ne_top]
    exact (tsub_pos_iff_lt.mpr (tilted_tree_mass_lt_one (!s))).ne'
  have hsum : tilt * (∑' r : RootRecord s, criticalWeight r.sideSize * thirdPower r.sideSize) ≤ v * v := by
    rw [← ENNReal.tsum_mul_left]
    calc
      _ ≤ ∑' r : RootRecord s, (((rootRecordPairsEquiv s r).1.1.map w).prod *
          ((rootRecordPairsEquiv s r).1.2.map w).prod) := tsum_le_tsum (root_tilt_le s)
      _ ≤ ∑' p : List (FittingTree (!s)) × List (FittingTree (!s)),
          (p.1.map w).prod * (p.2.map w).prod := ENNReal.tsum_comp_le_tsum_of_injective
            (val_injective.comp (rootRecordPairsEquiv s).injective) _
      _ = _ := tsum_pair_weight (fun l : List (FittingTree (!s)) => (l.map w).prod)
        (fun l : List (FittingTree (!s)) => (l.map w).prod)
  intro htop
  rw [htop, ENNReal.mul_top tilt_ne_zero] at hsum
  exact mul_ne_top hv hv (top_unique hsum)

private def recordMomentBound : ℝ≥0∞ :=
  (∑' r : RootRecord false, criticalWeight r.sideSize * thirdPower r.sideSize) +
    (∑' r : RootRecord true, criticalWeight r.sideSize * thirdPower r.sideSize)

private theorem recordMomentBound_ne_top : recordMomentBound ≠ ∞ :=
  add_ne_top.mpr ⟨root_record_moment_ne_top false, root_record_moment_ne_top true⟩

private theorem recordMomentBound_ge (s : Bool) :
    (∑' r : RootRecord s, criticalWeight r.sideSize * thirdPower r.sideSize) ≤ recordMomentBound := by
  cases s
  · exact le_self_add
  · exact le_add_self

def criticalPrefixDepth (n : ℕ) : ℕ := 2 * floor ((n : ℝ) ^ (1 / 4 : ℝ)) + 1

def criticalCutoffRecords (s : Bool) (n : ℕ) : Finset (SpineRecord s) :=
  cutoffRecords rootRecord_weight_normalized s (criticalPrefixDepth n) (n / 4)

def criticalCutoffConstant : ℝ := 3 * (4 : ℝ) ^ (1 / 3 : ℝ) * recordMomentBound.toReal

theorem criticalCutoffConstant_nonneg : 0 ≤ criticalCutoffConstant := by
  unfold criticalCutoffConstant
  positivity

theorem mem_criticalCutoffRecords (s : Bool) (n : ℕ) (r : SpineRecord s) :
    r ∈ criticalCutoffRecords s n ↔ r.depth = criticalPrefixDepth n ∧ r.sideSize ≤ n / 4 :=
  mem_cutoffRecords rootRecord_weight_normalized s (criticalPrefixDepth n) (n / 4) r

theorem criticalCutoffRecords_coverage : ∀ᶠ n : ℕ in atTop, ∀ s : Bool,
    1 - criticalCutoffConstant * sizeError (1 / 12) n ≤
      ∑ r ∈ criticalCutoffRecords s n, criticalRadius ^ r.sideSize := by
  filter_upwards [eventually_gt_atTop 0] with n hn
  intro s
  have hle : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
  have hf := Nat.floor_le (rpow_nonneg (cast_nonneg n) (1 / 4 : ℝ))
  have hh : (criticalPrefixDepth n : ℝ) ≤ 3 * (n : ℝ) ^ (1 / 4 : ℝ) := by
    unfold criticalPrefixDepth
    push_cast
    linarith
  exact cutoffRecords_polynomial_coverage rootRecord_weight_normalized recordMomentBound_ne_top
    recordMomentBound_ge s hn hh

end SeparableSource.SchroederChildren

end
end Item38_SchroederRecordCoverage

section Item38_SchroederSizeRatio

noncomputable section
namespace SeparableSize
open PowerSeries

private abbrev item38_SchroederSizeRatio_PS := PowerSeries ℝ
private def root : item38_SchroederSizeRatio_PS := 1-X-2*((PowerSeries.mk fun n => (largeSchroder n : ℝ))*X)
private theorem root_sq : root^2 = (1:item38_SchroederSizeRatio_PS) - 6*X + X^2 := largeSchroder_discriminant

private theorem root_coeff (n : ℕ) :
    coeff (n+2) root = -4*(smallSchroder (n+2):ℝ) := by
  have h : 2*(smallSchroder (n+2):ℝ) = (largeSchroder (n+1):ℝ) := by
    exact_mod_cast Nat.two_mul_smallSchroder_succ (Nat.succ_ne_zero n)
  unfold root
  rw [show (2:item38_SchroederSizeRatio_PS) = C (2:ℝ) from (map_ofNat C 2).symm, map_sub, map_sub, coeff_one, coeff_X,
    if_neg (by omega), if_neg (by omega), coeff_C_mul, coeff_succ_mul_X, coeff_mk]
  linarith

private theorem root_diffeq :
    derivative ℝ root - 6*((derivative ℝ root)*X) + ((derivative ℝ root)*X)*X =
      root*X - 3*root := by
  have h := congrArg (derivative ℝ) root_sq
  have h6 : (6:item38_SchroederSizeRatio_PS) = C (6:ℝ) := (map_ofNat C 6).symm
  simp only [derivative_pow, map_add, map_sub, derivative_one, h6, Derivation.leibniz,
    derivative_C, derivative_X, smul_eq_mul, mul_one, mul_zero, add_zero] at h
  calc
    _ = (derivative ℝ root) * root^2 := by rw [root_sq]; ring
    _ = _ := by
      apply mul_left_cancel₀ (show (2:item38_SchroederSizeRatio_PS) ≠ 0 by
        intro hz
        have h₀ : C (2:ℝ) = C (0:ℝ) := by simpa only [map_ofNat, map_zero] using hz
        exact (by norm_num : (2:ℝ) ≠ 0) (C_injective h₀))
      rw [← h6] at h
      norm_num at h
      linear_combination root * h

private theorem three_term (n : ℕ) :
    (n+4:ℝ)*(smallSchroder (n+4):ℝ) =
      (6*n+15:ℝ)*(smallSchroder (n+3):ℝ) - (n+1:ℝ)*(smallSchroder (n+2):ℝ) := by
  have h := congrArg (coeff (n+3)) root_diffeq
  simp only [map_add, map_sub, show (6:item38_SchroederSizeRatio_PS)=C (6:ℝ) from (map_ofNat C 6).symm,
    show (3:item38_SchroederSizeRatio_PS)=C (3:ℝ) from (map_ofNat C 3).symm, coeff_C_mul, coeff_succ_mul_X, coeff_derivative,
    root_coeff, cast_add, cast_ofNat, cast_one] at h
  linarith

def sizeWeight (n : ℕ) : ℝ := (smallSchroder n : ℝ) * radius ^ n

private theorem sizeWeight_nonneg (n : ℕ) : 0 ≤ sizeWeight n :=
  mul_nonneg (cast_nonneg _) (pow_nonneg radius_bounds.1.le _)

private theorem scaled_three_term (n : ℕ) :
    (n+4:ℝ)*sizeWeight (n+4) =
      (6*n+15:ℝ)*radius*sizeWeight (n+3) - (n+1:ℝ)*radius^2*sizeWeight (n+2) := by
  unfold sizeWeight
  have h := congrArg (· * radius^(n+4)) (three_term n)
  simpa only [pow_add] using (by convert h using 1 <;> simp only [pow_add] <;> ring)

private theorem radius_quadratic : radius^2 = 6*radius-1 := by
  unfold radius
  nlinarith [sq_sqrt (by norm_num : 0 ≤ (2:ℝ))]

theorem sizeWeight_step (n : ℕ) :
    sizeWeight (n+3) ≤ sizeWeight (n+2) ∧
    (n+1:ℝ)*sizeWeight (n+2) ≤ (n+3:ℝ)*sizeWeight (n+3) := by
  induction n with
  | zero =>
    have s2 : smallSchroder 2 = 1 := by
      have h := Nat.two_mul_smallSchroder_succ (n := 1) (by decide)
      simp at h
      omega
    have s3 : smallSchroder 3 = 3 := by
      have h := Nat.two_mul_smallSchroder_succ (n := 2) (by decide)
      simp at h
      omega
    have hr : 1/9 < radius := by
      unfold radius
      nlinarith [sq_sqrt (by norm_num : 0 ≤ (2:ℝ)), sqrt_nonneg 2]
    norm_num [sizeWeight,s2,s3]
    constructor
    · nlinarith [mul_nonneg (sq_nonneg radius) (sub_nonneg.mpr radius_bounds.2.le)]
    · nlinarith [mul_nonneg (sq_nonneg radius) (sub_nonneg.mpr hr.le)]
  | succ n ih =>
    have e := scaled_three_term n
    have h₀ := sizeWeight_nonneg (n+3)
    have he : (6*n+15:ℝ)*radius - (n+1:ℝ)*radius^2 = n+1+9*radius := by
      rw [radius_quadratic]; ring
    have he' : (6*n+15:ℝ)*radius - (n+3:ℝ)*radius^2 = n+1+9*radius-2*radius^2 := by
      rw [radius_quadratic]; ring
    push_cast
    change sizeWeight (n+4) ≤ sizeWeight (n+3) ∧
      ((n:ℝ)+1+1)*sizeWeight (n+3) ≤ ((n:ℝ)+1+3)*sizeWeight (n+4)
    rw [show (n:ℝ)+1+3=n+4 by ring]
    constructor
    · apply le_of_mul_le_mul_left (a := (n+4:ℝ)) _ (by positivity)
      calc
        _ = _ := e
        _ ≤ ((6*n+15:ℝ)*radius - (n+1:ℝ)*radius^2)*sizeWeight (n+3) := by
          nlinarith only [mul_le_mul_of_nonneg_left ih.1 (show 0 ≤ (n+1:ℝ)*radius^2 by positivity)]
        _ ≤ _ := by rw [he]; exact mul_le_mul_of_nonneg_right (by linarith [radius_bounds.2]) h₀
    · have hd := mul_le_mul_of_nonneg_left ih.2 (sq_nonneg radius)
      have hc : 1 ≤ 9*radius-2*radius^2 := by rw [radius_quadratic]; linarith [radius_bounds.2]
      calc
        _ ≤ ((6*n+15:ℝ)*radius - (n+3:ℝ)*radius^2)*sizeWeight (n+3) := by
          rw [he']; exact mul_le_mul_of_nonneg_right (by linarith) h₀
        _ ≤ _ := by rw [e]; nlinarith only [hd]

theorem sizeWeight_compare {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    sizeWeight n ≤ sizeWeight m ∧
    (m:ℝ)*(m-1:ℝ)*sizeWeight m ≤ (n:ℝ)*(n-1:ℝ)*sizeWeight n := by
  have hdown : Antitone (fun k : ℕ => sizeWeight (k+2)) :=
    antitone_nat_of_succ_le (fun k => (sizeWeight_step k).1)
  have hup : Monotone (fun k : ℕ => (k+2:ℝ)*(k+1:ℝ)*sizeWeight (k+2)) := by
    apply monotone_nat_of_le_succ
    intro k
    have hs := mul_le_mul_of_nonneg_left (sizeWeight_step k).2 (by positivity : 0 ≤ (k+2:ℝ))
    push_cast
    nlinarith only [hs]
  obtain ⟨a, ha⟩ : ∃ a : ℕ, m = a+2 := ⟨m-2, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℕ, n = b+2 := ⟨n-2, by omega⟩
  subst m; subst n
  have hab : a ≤ b := by omega
  refine ⟨hdown hab, ?_⟩
  have h := hup hab
  dsimp only at h
  push_cast
  linarith only [h]

theorem sizeWeight_pos {n : ℕ} (hn : 2 ≤ n) : 0 < sizeWeight n := by
  have h := (smallSchroder_size_bounds hn).1
  change 1/48 ≤ (n:ℝ)*Real.sqrt n*sizeWeight n at h
  by_contra! neg
  linarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (n:ℝ)*Real.sqrt n by positivity) neg]

theorem sizeWeight_ratio {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    1 ≤ sizeWeight m / sizeWeight n ∧
    sizeWeight m / sizeWeight n ≤ (n:ℝ)*(n-1:ℝ)/((m:ℝ)*(m-1:ℝ)) := by
  have h := sizeWeight_compare hm hmn
  have hpos := sizeWeight_pos (hm.trans hmn)
  have hm' : (1:ℝ) < m := by exact_mod_cast (by omega : 1 < m)
  have hmp : 0 < (m:ℝ)*(m-1:ℝ) := mul_pos (by linarith) (by linarith)
  refine ⟨(le_div_iff₀ hpos).2 (by simpa using h.1), (div_le_div_iff₀ hpos hmp).2 ?_⟩
  linarith only [h.2]

end SeparableSize

end
end Item38_SchroederSizeRatio

section Item38_SeparableUpperConcrete

noncomputable section
open Filter
open scoped Topology

namespace SeparableSource.SchroederChildren

theorem critical_weight_le_count_ratio {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n)
    (positive terminal : Bool) :
    criticalRadius ^ (n - m) ≤ (card (SignedPerm terminal m) : ℝ) /
      (card (SignedPerm positive n) : ℝ) := by
  have hn := hm.trans hmn
  rw [card_signed_permutations_eq_smallSchroder terminal hm,
    card_signed_permutations_eq_smallSchroder positive hn]
  have hr := SeparableSize.radius_bounds.1
  have hsize := (le_div_iff₀ (SeparableSize.sizeWeight_pos hn)).1
    (SeparableSize.sizeWeight_ratio hm hmn).1
  have hpow : SeparableSize.radius ^ n =
      SeparableSize.radius ^ (n - m) * SeparableSize.radius ^ m := by
    rw [← pow_add, Nat.sub_add_cancel hmn]
  have hpos : (0 : ℝ) < smallSchroder n := by
    have hp := SeparableSize.sizeWeight_pos hn
    unfold SeparableSize.sizeWeight at hp
    exact pos_of_mul_pos_left hp (pow_nonneg hr.le _)
  apply (le_div_iff₀ hpos).2
  apply le_of_mul_le_mul_right ?_ (pow_pos hr m)
  simp only [one_mul, SeparableSize.sizeWeight, hpow] at hsize
  calc
    criticalRadius ^ (n - m) * (smallSchroder n : ℝ) * SeparableSize.radius ^ m =
        (smallSchroder n : ℝ) *
          (SeparableSize.radius ^ (n - m) * SeparableSize.radius ^ m) := by
      change SeparableSize.radius ^ (n - m) * (smallSchroder n : ℝ) *
        SeparableSize.radius ^ m = _
      ring
    _ ≤ _ := hsize

def CowanPrefixInputs.withSizeRatio {β ε : ℝ} (input : CowanPrefixInputs β ε) :
    CowanUpperInputs β ε where
  toCowanPrefixInputs := input
  ratioConstant := 0
  ratio_nonneg := le_rfl
  countRatio := by
    filter_upwards [eventually_ge_atTop (4 : ℕ)] with n hn positive r hr
    have hs := input.eligible positive n r hr
    have hm : 2 ≤ n - r.sideSize := by omega
    have hdiff : n - (n - r.sideSize) = r.sideSize := by omega
    simpa only [zero_mul, sub_zero, one_mul, hdiff] using
      critical_weight_le_count_ratio hm (Nat.sub_le n r.sideSize) positive r.bottomSign

theorem excludes_cowan_of_actual_prefixes {β ε : ℝ} (hβ : 1 < β) (hε : 0 < ε)
    (input : CowanPrefixInputs β ε) :
    Tendsto (fun n : ℕ => log n * q n 0) atTop (𝓝 0) ∧
      ¬ PositiveLogLaw ∧ ¬ ExactLogLaw :=
  excludes_cowan_of_prefix_estimates hβ hε input.withSizeRatio

end SeparableSource.SchroederChildren

end
end Item38_SeparableUpperConcrete

section Item38_SchroederThreeHalves

noncomputable section
open Filter
open scoped BigOperators Classical Topology

namespace SeparableSource.SchroederChildren

theorem excludes_cowan_of_critical_cutoff_survival {β C : ℝ} (hβ : 1 < β) (hC : 0 ≤ C)
    (survival : ∀ᶠ n : ℕ in atTop, ∀ positive,
      (∑ r ∈ (criticalCutoffRecords positive n).filter (fun r => r.directSidesMiss 0),
        criticalRadius ^ r.sideSize) ≤ C * (log n) ^ (-β)) :
    Tendsto (fun n : ℕ => log n * q n 0) atTop (𝓝 0) ∧
      ¬ PositiveLogLaw ∧ ¬ ExactLogLaw := by
  let input : CowanPrefixInputs β (1 / 12) :=
    { tailConstant := criticalCutoffConstant
      survivalConstant := C
      tail_nonneg := criticalCutoffConstant_nonneg
      survival_nonneg := hC
      depth := criticalPrefixDepth
      records := criticalCutoffRecords
      fixedDepth := fun sign n r h => ((mem_criticalCutoffRecords sign n r).1 h).1
      eligible := fun sign n r h => ((mem_criticalCutoffRecords sign n r).1 h).2
      coverage := criticalCutoffRecords_coverage
      survival := survival }
  exact excludes_cowan_of_actual_prefixes hβ (by norm_num) input

end SeparableSource.SchroederChildren

end
end Item38_SchroederThreeHalves

section Item38_SchroederBarrierEndpoint

noncomputable section
open Filter
open scoped BigOperators Classical ENNReal Topology

namespace SeparableSource.SchroederChildren

theorem excludes_cowan_of_logBarrier {β constant : ℝ} (hβ : 1 < β) (hC : 0 ≤ constant)
    (hsuper : ∀ x, directFactor true x * skewAverage (logBarrier β constant) x ≤ logBarrier β constant x)
    (hfirst : skewAverage (logBarrier β constant) 0 ≠ ∞)
    (hchar : ∀ (positive : Bool) (H : ℕ) (t : ℝ), HasSum (fun y : ℤ =>
      ((rawPrefixOffset positive (2 * H + 1) 0 y).toReal : ℂ) * SchroederAtoms.mode y t)
        (SchroederWalk.stepCharacteristic t ^ prefixSkewSteps positive H)) :
    Tendsto (fun n : ℕ => log n * q n 0) atTop (𝓝 0) ∧
      ¬ PositiveLogLaw ∧ ¬ ExactLogLaw := by
  let M := logWeight β constant 0 + (skewAverage (logBarrier β constant) 0).toReal
  have hM : 0 ≤ M := by
    exact add_nonneg (add_nonneg (rpow_nonneg (log_nonneg (by norm_num)) _) hC)
      toReal_nonneg
  let C := (1572864 : ℝ) + M * (4 : ℝ) ^ β
  have hC' : 0 ≤ C := by dsimp [C]; positivity
  apply excludes_cowan_of_critical_cutoff_survival hβ hC'
  have hrlog := (isLittleO_log_rpow_rpow_atTop β (by norm_num : (0 : ℝ) < 1 / 4))
    |>.tendsto_div_nhds_zero |>.comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  have hevent := hrlog.eventually_lt_const (by norm_num : (0 : ℝ) < 1)
  filter_upwards [eventually_ge_atTop (2 : ℕ), hevent] with n hn hsmall
  intro positive
  let H := floor ((n : ℝ) ^ (1 / 4 : ℝ))
  let k := prefixSkewSteps positive H
  have hlogn : 0 < log (n : ℝ) := log_pos (by exact_mod_cast (show 1 < n by omega))
  have hnreal : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hpowOne : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow hnreal (by norm_num)
  have hH : 0 < H := Nat.le_floor (by simpa only [cast_one] using hpowOne)
  have hHk : H ≤ k := by cases positive <;> simp [k, prefixSkewSteps]
  have hk : 0 < k := hH.trans_le hHk
  have hHreal : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hHkreal : (H : ℝ) ≤ k := by exact_mod_cast hHk
  have hradius : 0 < (n : ℝ) ^ (1 / 4 : ℝ) := rpow_pos_of_pos (by positivity) _
  have hfloor : (n : ℝ) ^ (1 / 4 : ℝ) < (H : ℝ) + 1 := Nat.lt_floor_add_one _
  have hsmall' : (log (n : ℝ)) ^ β ≤ 2 * (k : ℝ) := by
    have hmul := (div_lt_iff₀ hradius).1 hsmall
    linarith
  have hcard := actual_prefix_survival_of_logBarrier hH rootRecord_weight_normalized
    (criticalCutoffRecords positive n) (fun r hr => ((mem_criticalCutoffRecords positive n r).1 hr).1)
    (by linarith) hC hsuper hfirst (hchar positive H)
  have hden : 0 < (log (n : ℝ)) ^ β := rpow_pos_of_pos hlogn _
  have hfirstTerm : (786432 : ℝ) / k ≤ 1572864 / (log (n : ℝ)) ^ β := by
    apply (div_le_div_iff₀ (by positivity) hden).2
    linarith
  have hlog : log (n : ℝ) / 4 ≤ log (2 + (k : ℝ)) := by
    calc
      _ = log ((n : ℝ) ^ (1 / 4 : ℝ)) := by rw [Real.log_rpow (by positivity)]; ring
      _ ≤ _ := log_le_log hradius (by linarith)
  have hpow := rpow_le_rpow (div_nonneg hlogn.le (by norm_num : (0 : ℝ) ≤ 4)) hlog
    (show (0 : ℝ) ≤ β by linarith)
  have hsecondTerm : M / (log (2 + (k : ℝ))) ^ β ≤
      M * (4 : ℝ) ^ β / (log (n : ℝ)) ^ β := by
    calc
      _ ≤ M / (log (n : ℝ) / 4) ^ β :=
        div_le_div_of_nonneg_left hM (rpow_pos_of_pos (by positivity) _) hpow
      _ = _ := by rw [div_rpow hlogn.le (by norm_num), div_div_eq_mul_div]
  calc
    _ ≤ 786432 / (k : ℝ) + M / (log (2 + (k : ℝ))) ^ β := hcard
    _ ≤ _ := add_le_add hfirstTerm hsecondTerm
    _ = C * (log (n : ℝ)) ^ (-β) := by
      dsimp only [C]
      rw [rpow_neg hlogn.le, ← div_eq_mul_inv, add_div]

end SeparableSource.SchroederChildren

end
end Item38_SchroederBarrierEndpoint

section Item38_SchroederCowanBarrier

noncomputable section
open Filter
open scoped ENNReal Topology

namespace SeparableSource.SchroederChildren

private theorem logPower_le_thirdPower {β constant : ℝ} (hβ : 0 ≤ β) (hC : 0 ≤ constant) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ,
      (log (2 + (n : ℝ))) ^ β + constant ≤ B + (n : ℝ) ^ (1 / 3 : ℝ) := by
  have ht := (isLittleO_log_rpow_rpow_atTop β (by norm_num : (0 : ℝ) < 1 / 3)).tendsto_div_nhds_zero
  obtain ⟨X, hX⟩ := (ht.eventually_lt_const (by norm_num : (0 : ℝ) < 1)).exists_forall_of_atTop
  let Y := max X 2
  have hY : (2 : ℝ) ≤ Y := le_max_right _ _
  let B := (log Y) ^ β + (2 : ℝ) ^ (1 / 3 : ℝ) + constant
  have hB : 0 ≤ B := by
    dsimp [B]
    exact add_nonneg (add_nonneg (rpow_nonneg (log_nonneg (by linarith)) _)
      (rpow_nonneg (by norm_num) _)) hC
  refine ⟨B, hB, fun n => ?_⟩
  by_cases hn : Y ≤ 2 + (n : ℝ)
  · have hrate := hX (2 + (n : ℝ)) ((le_max_left X 2).trans hn)
    have hlt := (div_lt_iff₀ (rpow_pos_of_pos (by positivity) _)).1 hrate
    have hsub := Real.rpow_add_le_add_rpow (by norm_num : (0 : ℝ) ≤ 2)
      (cast_nonneg n : (0 : ℝ) ≤ n) (by norm_num : (0 : ℝ) ≤ 1 / 3)
      (by norm_num : (1 / 3 : ℝ) ≤ 1)
    dsimp [B]
    linarith [rpow_nonneg (log_nonneg (show 1 ≤ Y by linarith)) β]
  · have hlog := log_le_log (show (0 : ℝ) < 2 + n by positivity) (not_le.mp hn).le
    have hle := rpow_le_rpow (log_nonneg (show 1 ≤ (2 : ℝ) + n by linarith)) hlog hβ
    dsimp [B]
    linarith [rpow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) (1 / 3 : ℝ),
      rpow_nonneg (cast_nonneg n) (1 / 3 : ℝ)]

theorem skew_logBarrier_moment_ne_top_at {β constant : ℝ} (hβ : 0 ≤ β) (hC : 0 ≤ constant)
    (x : ℤ) : skewAverage (logBarrier β constant) x ≠ ∞ := by
  obtain ⟨B, hB, hlog⟩ := logPower_le_thirdPower hβ hC
  let B' := B + (x.natAbs : ℝ) ^ (1 / 3 : ℝ)
  have hB' : 0 ≤ B' := add_nonneg hB (rpow_nonneg (cast_nonneg _) _)
  let moment := ∑' r : RootRecord false, criticalWeight r.sideSize * thirdPower r.sideSize
  have hfinite : ofReal B' + moment ≠ ∞ :=
    add_ne_top.mpr ⟨ofReal_ne_top, root_record_moment_ne_top false⟩
  refine ne_top_of_le_ne_top hfinite ?_
  unfold skewAverage
  calc
    _ ≤ ∑' r : RootRecord false, criticalWeight r.sideSize * (ofReal B' + thirdPower r.sideSize) := by
      refine tsum_le_tsum fun r => ?_
      gcongr
      rw [logBarrier, thirdPower, ← ofReal_add hB' (by positivity)]
      apply ofReal_le_ofReal
      unfold logWeight
      refine (hlog (r.childTarget x).natAbs).trans ?_
      have hsize := r.abs_childTarget_le x
      simp only [← Int.natCast_natAbs] at hsize
      have hs : ((r.childTarget x).natAbs : ℝ) ≤ (x.natAbs : ℝ) + (r.sideSize : ℝ) := by
        exact_mod_cast (show (r.childTarget x).natAbs ≤ x.natAbs + r.sideSize by exact_mod_cast hsize)
      have hle := rpow_le_rpow (by positivity) hs (show (0 : ℝ) ≤ 1 / 3 by norm_num)
      have hadd := Real.rpow_add_le_add_rpow (cast_nonneg x.natAbs : (0 : ℝ) ≤ x.natAbs)
        (cast_nonneg r.sideSize : (0 : ℝ) ≤ r.sideSize) (by norm_num : (0 : ℝ) ≤ 1 / 3)
        (by norm_num : (1 / 3 : ℝ) ≤ 1)
      dsimp only [B']
      linarith
    _ = _ := by
      have hroot : (∑' r : RootRecord false, criticalWeight r.sideSize) = 1 :=
        rootRecord_weight_normalized false
      simp_rw [mul_add, tsum_add, ENNReal.tsum_mul_right, hroot, one_mul, moment]

theorem skew_logBarrier_moment_ne_top {β constant : ℝ} (hβ : 0 ≤ β) (hC : 0 ≤ constant) :
    skewAverage (logBarrier β constant) 0 ≠ ∞ :=
  skew_logBarrier_moment_ne_top_at hβ hC 0

theorem excludes_cowan_of_actual_logBarrier {β constant : ℝ} (hβ : 1 < β) (hC : 0 ≤ constant)
    (hsuper : ∀ x, directFactor true x * skewAverage (logBarrier β constant) x ≤ logBarrier β constant x) :
    Tendsto (fun n : ℕ => log n * q n 0) atTop (𝓝 0) ∧
      ¬ PositiveLogLaw ∧ ¬ ExactLogLaw :=
  excludes_cowan_of_logBarrier hβ hC hsuper (skew_logBarrier_moment_ne_top (by linarith) hC)
    rawPrefixOffset_characteristic

end SeparableSource.SchroederChildren

end
end Item38_SchroederCowanBarrier

section Item38_SchroederConcaveDrift

noncomputable section
open Set Finset Filter

namespace SchroederConcaveDrift

def logPower (β u : ℝ) : ℝ := (log u)^β

private theorem first_deriv {β u:ℝ} (hu : 1<u) :
    HasDerivAt (logPower β) (β*(log u)^(β-1)/u) u := by
  unfold logPower
  apply ((hasDerivAt_log (by linarith : u≠0)).rpow_const (Or.inl (log_pos hu).ne')).congr_deriv
  ring

theorem logPower_concave {β : ℝ} (hβ : 0≤β) (hm : β-1 ≤ log 2) :
    ConcaveOn ℝ (Ici 2) (logPower β) := by
  let p := fun x:ℝ => β*(log x)^(β-1)/x
  let q := fun x:ℝ => β*(log x)^(β-2)/x^2*(β-1-log x)
  have gx (x:ℝ) (hx : x ∈ interior (Ici (2:ℝ))) : 2 ≤ x := interior_subset hx
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Ici _) ?_ (f' := p) (f'' := q) ?_ ?_ ?_
  · intro x hx
    exact (first_deriv (β:=β) (by have : (2:ℝ)≤x := hx; linarith)).continuousAt.continuousWithinAt
  · intro x hx
    exact (first_deriv (by linarith [gx x hx])).hasDerivWithinAt
  · intro x hx
    have hx' : 1<x := by linarith [gx x hx]
    have h0 : x≠0 := by linarith
    have hL := log_pos hx'
    have h := (hasDerivAt_log h0).rpow_const (p := β-1) (Or.inl hL.ne')
    apply ((h.const_mul β).div (hasDerivAt_id x) h0).hasDerivWithinAt.congr_deriv
    have he : (log x)^(β-1) = (log x)^(β-2) * log x := by
      rw [← Real.rpow_add_one hL.ne', show β-2+1=β-1 by ring]
    simp only [id_eq,q, he, show β-1-1=β-2 by ring]
    field_simp
  · intro x hx
    apply mul_nonpos_of_nonneg_of_nonpos
    · exact div_nonneg (mul_nonneg hβ (rpow_nonneg (log_nonneg (by linarith [gx x hx])) _)) (sq_nonneg _)
    · have h := log_le_log (by norm_num : (0:ℝ)<2) (gx x hx)
      linarith

theorem paired_drift {β x k : ℝ} (hβ : 0≤β) (hm : β-1 ≤ log 2)
    (hx : 0≤x) (hk : 0≤k) :
    logPower β (2+x+k) + logPower β (2+|x-k|) - 2*logPower β (2+x) ≤
      2*(logPower β (2+max x k)-logPower β (2+x)) := by
  have hconc := logPower_concave hβ hm
  have h := hconc.2
    (show (2:ℝ) ≤ 2+x+k by linarith)
    (show (2:ℝ) ≤ 2+|x-k| by linarith [abs_nonneg (x-k)])
    (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)
  have he : (1/2:ℝ)*(2+x+k)+(1/2)*(2+|x-k|) = 2+max x k := by
    rcases le_total x k with hxk|hkx
    · rw [max_eq_right hxk, abs_of_nonpos (sub_nonpos.mpr hxk)]; ring
    · rw [max_eq_left hkx, abs_of_nonneg (sub_nonneg.mpr hkx)]; ring
  simp only [smul_eq_mul,he] at h
  linarith

theorem logPower_increment {β η x y : ℝ} (hβ : 0 < β) (hη : 0 < η)
    (hx : 0 < x) (hxy : x ≤ y) (hscale : β ≤ η*log (2+x)) :
    logPower β (2+y) - logPower β (2+x) ≤
      β * (log (2+x))^(β-1) / η * ((y/x)^η - 1) := by
  let L := log (2+x)
  let u := log (y/x)
  let θ := β/(η*L)
  have hL : 0 < L := log_pos (by linarith)
  have hy : 0 < y := hx.trans_le hxy
  have ht : 0 ≤ θ := by dsimp [θ]; positivity
  have ht' : θ ≤ 1 := (div_le_one (mul_pos hη hL)).2 hscale
  have hyx : 0<y/x := div_pos hy hx
  have hu : 0 ≤ u := log_nonneg ((one_le_div hx).2 hxy)
  have hlog : log (2+y) ≤ L+u := by
    dsimp [L,u]
    rw [← log_mul (by linarith : 2+x≠0) hyx.ne']
    apply log_le_log (by linarith)
    rw [← mul_div_assoc, le_div_iff₀ hx]
    nlinarith
  have vlin : log (2+y)/L ≤ Real.exp (u/L) := by
    calc
      _ ≤ (L+u)/L := div_le_div_of_nonneg_right hlog hL.le
      _ = u/L+1 := by field_simp; ring
      _ ≤ _ := Real.add_one_le_exp _
  have hconv : Real.exp (θ*(η*u)) ≤ (1-θ) + θ * Real.exp (η*u) := by
    have h := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ (η*u)) (sub_nonneg.mpr ht') ht
      (show 1-θ+θ=1 by ring)
    simpa only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] using h
  have hr (z:ℝ) : Real.exp z ^ β = Real.exp (z*β) := Real.exp_mul z β |>.symm
  have hε : Real.exp (η*u) = (y/x)^η := by rw [Real.rpow_def_of_pos hyx]; dsimp [u]; ring_nf
  have hpow : (log (2+y)/L)^β ≤ 1 + θ*((y/x)^η-1) := by
    calc
      _ ≤ Real.exp (u/L)^β := rpow_le_rpow
        (div_nonneg (log_nonneg (by linarith)) hL.le) vlin hβ.le
      _ = Real.exp (θ*(η*u)) := by rw [hr]; congr 1; dsimp [θ]; field_simp
      _ ≤ _ := by rw [hε] at hconv; linarith
  rw [div_rpow (log_nonneg (by linarith)) hL.le] at hpow
  have hh := (div_le_iff₀ (rpow_pos_of_pos hL β)).mp hpow
  have he : θ*L^β = β*L^(β-1)/η := by
    rw [Real.rpow_sub_one hL.ne']
    dsimp [θ]
    ring
  change (log (2+y))^β - L^β ≤ β*L^(β-1)/η*((y/x)^η-1)
  rw [← he]
  linarith only [hh]

end SchroederConcaveDrift

end
end Item38_SchroederConcaveDrift

section Item38_SchroederAveragePair

noncomputable section
open scoped ENNReal

namespace SeparableSource.SchroederChildren

open SchroederConcaveDrift (logPower)

private theorem raw_skew_fiber (k : ℤ) :
    rawPrefixOffset false 1 0 k =
      ∑' r : RootRecord false, criticalWeight r.sideSize * offsetWeight k r.displacement := by
  rw [rawPrefixOffset, show (1 : ℕ) = 0 + 1 by rfl, prefixMoment_skew]
  simp_rw [skewAverage, prefixMoment_zero, RootRecord.skew_childTarget_eq_add_displacement, zero_add]

theorem skewAverage_eq_tsum_offset (weight : ℤ → ℝ≥0∞) (x : ℤ) :
    skewAverage weight x = ∑' k : ℤ, rawPrefixOffset false 1 0 k * weight (x + k) := by
  let a := fun (r : RootRecord false) (k : ℤ) =>
    criticalWeight r.sideSize * offsetWeight k r.displacement
  have he (r : RootRecord false) :
      (∑' k : ℤ, a r k * weight (x + k)) =
        criticalWeight r.sideSize * weight (r.childTarget x) := by
    rw [tsum_eq_single r.displacement]
    · simp [a, offsetWeight, RootRecord.skew_childTarget_eq_add_displacement]
    · intro k hk
      simp [a, offsetWeight, Ne.symm hk]
  calc
    _ = ∑' r : RootRecord false, ∑' k : ℤ, a r k * weight (x + k) := by
      simp_rw [he]
      rfl
    _ = ∑' k : ℤ, ∑' r : RootRecord false, a r k * weight (x + k) := tsum_comm
    _ = _ := by simp_rw [ENNReal.tsum_mul_right, a, ← raw_skew_fiber]

def actualSkewMass (k : ℤ) : ℝ := (rawPrefixOffset false 1 0 k).toReal

theorem actualSkewMass_nonneg (k : ℤ) : 0 ≤ actualSkewMass k := toReal_nonneg

theorem actualSkewMass_neg (k : ℤ) : actualSkewMass (-k) = actualSkewMass k :=
  actualSkewStep_symmetric k

private theorem skew_offset_ne_top (k : ℤ) : rawPrefixOffset false 1 0 k ≠ ∞ :=
  ne_top_of_le_ne_top one_ne_top
    (rawPrefixOffset_le_one rootRecord_weight_normalized false 1 0 k)

theorem actualSkewMass_hasSum : HasSum actualSkewMass 1 := by
  have hnorm : (∑' k, rawPrefixOffset false 1 0 k) = 1 :=
    rawPrefixOffset_normalized rootRecord_weight_normalized false 1 0
  have hfinite : (∑' k, rawPrefixOffset false 1 0 k) ≠ ∞ := hnorm ▸ one_ne_top
  have hs := summable_toReal hfinite
  have he := tsum_toReal_eq skew_offset_ne_top
  rw [hnorm, toReal_one] at he
  have ht : (∑' k, actualSkewMass k) = 1 := he.symm
  rw [← ht]
  exact hs.hasSum

private theorem item38_SchroederAveragePair_logWeight_zero_nonneg (β : ℝ) (x : ℤ) : 0 ≤ logWeight β 0 x := by
  unfold logWeight
  apply add_nonneg _ le_rfl
  apply rpow_nonneg _ _
  apply log_nonneg
  linarith [cast_nonneg (α := ℝ) x.natAbs]

private theorem log_weighted_average (β : ℝ) (hβ : 0 ≤ β) (x : ℤ) :
    let f := fun k : ℤ => actualSkewMass k * logWeight β 0 (x + k)
    Summable f ∧ (skewAverage (logBarrier β 0) x).toReal = ∑' k, f k := by
  let g := fun k : ℤ => rawPrefixOffset false 1 0 k * logBarrier β 0 (x + k)
  have hsum : skewAverage (logBarrier β 0) x = ∑' k, g k := skewAverage_eq_tsum_offset _ _
  have hf : (∑' k, g k) ≠ ∞ := hsum ▸ skew_logBarrier_moment_ne_top_at hβ le_rfl x
  have hterm (k : ℤ) : (g k).toReal = actualSkewMass k * logWeight β 0 (x + k) := by
    unfold g actualSkewMass logBarrier
    rw [toReal_mul, toReal_ofReal (item38_SchroederAveragePair_logWeight_zero_nonneg β (x + k))]
  constructor
  · simpa only [hterm] using summable_toReal hf
  · rw [hsum, tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top hf)]
    simp_rw [hterm]

private def unpairedLogTerm (β : ℝ) (x k : ℤ) : ℝ :=
  actualSkewMass k * (logWeight β 0 (x + k) - logWeight β 0 x)

private theorem summable_unpairedLogTerm (β : ℝ) (hβ : 0 ≤ β) (x : ℤ) :
    Summable (unpairedLogTerm β x) := by
  have h := (log_weighted_average β hβ x).1.sub (actualSkewMass_hasSum.summable.mul_right (logWeight β 0 x))
  exact h.congr (fun _ => (mul_sub _ _ _).symm)

private theorem skewAverage_log_drift_eq_unpaired (β : ℝ) (hβ : 0 ≤ β) (x : ℤ) :
    (skewAverage (logBarrier β 0) x).toReal - logWeight β 0 x = ∑' k, unpairedLogTerm β x k := by
  rw [(log_weighted_average β hβ x).2]
  simp_rw [unpairedLogTerm, mul_sub]
  rw [(log_weighted_average β hβ x).1.tsum_sub (actualSkewMass_hasSum.summable.mul_right _),
    tsum_mul_right, actualSkewMass_hasSum.tsum_eq, one_mul]

def pairedLogTerm (β : ℝ) (x j : ℕ) : ℝ :=
  let k := (j : ℝ) + 1
  actualSkewMass ((j : ℤ) + 1) *
    (logPower β (2 + x + k) + logPower β (2 + |(x : ℝ) - k|) - 2 * logPower β (2 + x))

private theorem logWeight_eq_logPower (β : ℝ) (x : ℤ) :
    logWeight β 0 x = logPower β (2 + |(x : ℝ)|) := by
  simp only [logWeight, logPower, add_zero, Nat.cast_natAbs, Int.cast_abs]

private theorem unpairedLogTerm_pair (β : ℝ) (x j : ℕ) :
    unpairedLogTerm β (x : ℤ) ((j : ℤ) + 1) +
        unpairedLogTerm β (x : ℤ) (-((j : ℤ) + 1)) = pairedLogTerm β x j := by
  unfold unpairedLogTerm pairedLogTerm
  have hx : 0 ≤ (x : ℝ) := cast_nonneg x
  have hpos : 0 ≤ (x : ℝ) + ((j : ℝ) + 1) := by positivity
  simp only [actualSkewMass_neg, logWeight_eq_logPower, Int.cast_add, Int.cast_neg,
    Int.cast_natCast, Int.cast_one, abs_of_nonneg hx, abs_of_nonneg hpos, sub_eq_add_neg]
  rw [← add_assoc (2 : ℝ) (x : ℝ) ((j : ℝ) + 1)]
  ring

private theorem unpairedLogTerm_pos_summable (β : ℝ) (hβ : 0 ≤ β) (x : ℤ) :
    Summable (fun j : ℕ => unpairedLogTerm β x ((j : ℤ) + 1)) := by
  exact (summable_unpairedLogTerm β hβ x).comp_injective (fun a b h => by omega)

private theorem unpairedLogTerm_neg_summable (β : ℝ) (hβ : 0 ≤ β) (x : ℤ) :
    Summable (fun j : ℕ => unpairedLogTerm β x (-((j : ℤ) + 1))) := by
  exact (summable_unpairedLogTerm β hβ x).comp_injective (fun a b h => by omega)

theorem pairedLogTerm_summable (β : ℝ) (hβ : 0 ≤ β) (x : ℕ) :
    Summable (pairedLogTerm β x) := by
  have h := (unpairedLogTerm_pos_summable β hβ x).add (unpairedLogTerm_neg_summable β hβ x)
  simpa only [unpairedLogTerm_pair] using h

theorem skewAverage_log_drift_eq_paired (β : ℝ) (hβ : 0 ≤ β) (x : ℕ) :
    (skewAverage (logBarrier β 0) (x : ℤ)).toReal - logWeight β 0 (x : ℤ) =
      ∑' j : ℕ, pairedLogTerm β x j := by
  rw [skewAverage_log_drift_eq_unpaired β hβ]
  have hnat : Summable (fun j : ℕ => unpairedLogTerm β (x : ℤ) (j : ℤ)) :=
    (summable_unpairedLogTerm β hβ x).comp_injective Nat.cast_injective
  have hneg := unpairedLogTerm_neg_summable β hβ x
  rw [tsum_of_nat_of_neg_add_one hnat hneg, hnat.tsum_eq_zero_add]
  have hz : unpairedLogTerm β (x : ℤ) (0 : ℤ) = 0 := by simp [unpairedLogTerm]
  simp only [Nat.cast_zero, hz, zero_add, cast_add, cast_one]
  rw [← (unpairedLogTerm_pos_summable β hβ x).tsum_add hneg]
  exact tsum_congr (unpairedLogTerm_pair β x)

theorem skewAverage_log_drift_even (β : ℝ) (hβ : 0 ≤ β) (x : ℤ) :
    (skewAverage (logBarrier β 0) (-x)).toReal - logWeight β 0 (-x) =
      (skewAverage (logBarrier β 0) x).toReal - logWeight β 0 x := by
  rw [skewAverage_log_drift_eq_unpaired β hβ, skewAverage_log_drift_eq_unpaired β hβ]
  rw [← (Equiv.neg ℤ).tsum_eq]
  apply tsum_congr
  intro k
  change unpairedLogTerm β (-x) (-k) = unpairedLogTerm β x k
  have he : -x + -k = -(x + k) := by ring
  simp only [unpairedLogTerm, actualSkewMass_neg, he, logWeight, Int.natAbs_neg]

theorem skewAverage_log_drift_eq_paired_int (β : ℝ) (hβ : 0 ≤ β) (x : ℤ) :
    (skewAverage (logBarrier β 0) x).toReal - logWeight β 0 x =
      ∑' j : ℕ, pairedLogTerm β x.natAbs j := by
  have h := skewAverage_log_drift_eq_paired β hβ x.natAbs
  rw [Int.natCast_natAbs] at h
  by_cases hx : 0 ≤ x
  · rwa [abs_of_nonneg hx] at h
  · rw [abs_of_nonpos (le_of_not_ge hx), skewAverage_log_drift_even β hβ x] at h
    exact h

end SeparableSource.SchroederChildren

end
end Item38_SchroederAveragePair

section Item38_SchroederFirstMoment

noncomputable section
open scoped Classical ENNReal

namespace SeparableSource.SchroederChildren

open SchroederAtoms (radius criticalMass)

def pointLeafProbability : ℝ := radius / criticalMass

private theorem pointLeafProbability_nonneg : 0 ≤ pointLeafProbability := by
  have hs : 0 < criticalMass := by
    unfold criticalMass
    nlinarith [sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), sqrt_nonneg 2]
  exact div_nonneg SeparableSize.radius_bounds.1.le hs.le

private def pointedTreesByTree (s : Bool) :
    (Σ t : FittingTree s, Fin t.1.1) ≃ PointedFittingTree s where
  toFun p := ⟨(p.1, p.2.1), p.2.2⟩
  invFun p := ⟨p.1.1, ⟨p.1.2, p.2⟩⟩
  left_inv := by rintro ⟨t, i⟩; rfl
  right_inv := by rintro ⟨⟨t, i⟩, hi⟩; rfl

def boltzmannPointMass (s : Bool) (x : ℤ) : ℝ≥0∞ :=
  ∑' t : FittingTree s, ofReal (boltzmannTreeWeight t) *
    (diagonalPointCount t.1.2.toPerm x : ℝ≥0∞)

private def markedPointContribution {s : Bool} (x : ℤ) (p : PointedFittingTree s) : ℝ≥0∞ :=
  if p.displacement = x then ofReal (boltzmannTreeWeight p.1.1) else 0

private theorem pointedFiberContribution (s : Bool) (x : ℤ) (t : FittingTree s) :
    (∑' i : Fin t.1.1, markedPointContribution x (pointedTreesByTree s ⟨t, i⟩)) =
      ofReal (boltzmannTreeWeight t) * (diagonalPointCount t.1.2.toPerm x : ℝ≥0∞) := by
  let P := fun i : Fin t.1.1 => (t.1.2.toPerm i : ℤ) - (i : ℤ) = x
  let w := ofReal (boltzmannTreeWeight t)
  change (∑' i : Fin t.1.1, if P i then w else 0) = w * (card {i // P i} : ℝ≥0∞)
  rw [tsum_fintype, ← Finset.sum_filter, sum_const, nsmul_eq_mul,
    Nat.card_eq_fintype_card, Fintype.card_subtype, mul_comm]

private theorem boltzmannPointMass_eq_marked (s : Bool) (x : ℤ) :
    boltzmannPointMass s x = ∑' p : PointedFittingTree s, markedPointContribution x p := by
  rw [← (pointedTreesByTree s).tsum_eq, tsum_sigma']
  simp only [pointedFiberContribution, boltzmannPointMass]

private theorem pointedTree_weight {s : Bool} (r : SpineRecord s) :
    ofReal (boltzmannTreeWeight (pointedFittingTreeEquiv s r).1.1) =
      ofReal pointLeafProbability * criticalWeight r.sideSize := by
  have hr : 0 ≤ radius := SeparableSize.radius_bounds.1.le
  rw [boltzmannTreeWeight, pointedFittingTreeEquiv_size, pow_add, pow_one, mul_comm radius,
    mul_div_assoc, mul_comm (radius ^ r.sideSize), ← pointLeafProbability,
    ofReal_mul pointLeafProbability_nonneg, ofReal_pow hr]
  rfl

private theorem markedPointContribution_spine {s : Bool} (x : ℤ) (r : SpineRecord s) :
    markedPointContribution x (pointedFittingTreeEquiv s r) =
      ofReal pointLeafProbability * (if r.bottomTarget x = 0 then criticalWeight r.sideSize else 0) := by
  have h : (pointedFittingTreeEquiv s r).displacement = x ↔ r.bottomTarget x = 0 := by
    rw [pointedFittingTreeEquiv_bottomTarget, sub_eq_zero, eq_comm]
  unfold markedPointContribution
  rw [pointedTree_weight]
  simp only [h]
  split_ifs <;> simp

theorem boltzmannPointMass_eq_depths (s : Bool) (x : ℤ) :
    boltzmannPointMass s x =
      ofReal pointLeafProbability * ∑' h : ℕ, rawPrefixOffset s h x 0 := by
  rw [boltzmannPointMass_eq_marked, ← (pointedFittingTreeEquiv s).tsum_eq]
  simp_rw [markedPointContribution_spine, ENNReal.tsum_mul_left]
  let e := sigmaFiberEquiv (SpineRecord.depth (positive := s))
  rw [← e.tsum_eq, tsum_sigma']
  congr 1
  apply tsum_congr
  intro h
  change (∑' r : Layer s h, if r.1.bottomTarget x = 0 then criticalWeight r.1.sideSize else 0) =
    rawPrefixOffset s h x 0
  unfold rawPrefixOffset prefixMoment
  apply tsum_congr
  intro r
  by_cases h : r.1.bottomTarget x = 0 <;> simp [h, offsetWeight]

private theorem directFactor_unkilled (x : ℤ) : directFactor false x = 1 := by
  simp only [directFactor, Bool.false_eq_true, false_implies, if_true]
  exact rootRecord_weight_normalized true

theorem prefixMoment_direct_unkilled (h : ℕ) (weight : ℤ → ℝ≥0∞) (x : ℤ) :
    prefixMoment false true (h + 1) weight x = prefixMoment false false h weight x := by
  rw [prefixMoment_direct, directFactor_unkilled, one_mul]

theorem prefixMoment_even_odd (H : ℕ) (weight : ℤ → ℝ≥0∞) (x : ℤ) :
    prefixMoment false true (2 * H) weight x = prefixMoment false true (2 * H + 1) weight x := by
  induction H generalizing x with
  | zero =>
    simp only [mul_zero, zero_add]
    rw [show (1 : ℕ) = 0 + 1 by rfl, prefixMoment_direct_unkilled,
      prefixMoment_zero, prefixMoment_zero]
  | succ H ih =>
    rw [show 2 * (H + 1) = (2 * H + 1) + 1 by omega,
      prefixMoment_direct_unkilled, prefixMoment_direct_unkilled, prefixMoment_skew, prefixMoment_skew]
    exact congrArg (fun f => skewAverage f x) (funext ih)

private theorem pointMoment_bottomTarget_add {s : Bool} (r : SpineRecord s) (x y : ℤ) :
    r.bottomTarget (x + y) = x + r.bottomTarget y := by
  rw [pointedFittingTreeEquiv_bottomTarget, pointedFittingTreeEquiv_bottomTarget]
  ring

theorem rawPrefixOffset_from_zero (s : Bool) (h : ℕ) (x y : ℤ) :
    rawPrefixOffset s h x y = rawPrefixOffset s h 0 (y - x) := by
  unfold rawPrefixOffset prefixMoment
  apply tsum_congr
  intro r
  have he : r.1.bottomTarget x = x + r.1.bottomTarget 0 := by
    simpa only [add_zero] using pointMoment_bottomTarget_add r.1 x 0
  have h : x + r.1.bottomTarget 0 = y ↔ r.1.bottomTarget 0 = y - x := by omega
  simp only [he, offsetWeight, h, Bool.false_eq_true, false_implies, if_true]

private theorem rawPrefixOffset_ne_top (s : Bool) (h : ℕ) (x y : ℤ) :
    rawPrefixOffset s h x y ≠ ∞ :=
  ne_top_of_le_ne_top one_ne_top
    (rawPrefixOffset_le_one rootRecord_weight_normalized s h x y)

private theorem rawSkew_symmetric (k : ℤ) :
    rawPrefixOffset false 1 0 (-k) = rawPrefixOffset false 1 0 k :=
  (ENNReal.toReal_eq_toReal_iff' (rawPrefixOffset_ne_top _ _ _ _) (rawPrefixOffset_ne_top _ _ _ _)).1
    (actualSkewStep_symmetric k)

private theorem prefixMoment_reflect (s : Bool) (h : ℕ) (w : ℤ → ℝ≥0∞) (x : ℤ) :
    prefixMoment false s h (fun y => w (-y)) (-x) = prefixMoment false s h w x := by
  induction h generalizing s x with
  | zero => simp [prefixMoment_zero]
  | succ h ih =>
    cases s with
    | true =>
      rw [prefixMoment_direct_unkilled, prefixMoment_direct_unkilled]
      exact ih false x
    | false =>
      rw [prefixMoment_skew, prefixMoment_skew, skewAverage_eq_tsum_offset,
        skewAverage_eq_tsum_offset, ← (Equiv.neg ℤ).tsum_eq]
      apply tsum_congr
      intro k
      change rawPrefixOffset false 1 0 (-k) *
        prefixMoment false true h (fun y => w (-y)) (-x + -k) =
        rawPrefixOffset false 1 0 k * prefixMoment false true h w (x + k)
      rw [rawSkew_symmetric, show -x + -k = -(x + k) by ring, ih true (x + k)]

private theorem rawPrefixOffset_zero_symmetric (s : Bool) (h : ℕ) (k : ℤ) :
    rawPrefixOffset s h 0 (-k) = rawPrefixOffset s h 0 k := by
  have hw : offsetWeight (-k) = fun y => offsetWeight k (-y) := by
    funext y
    unfold offsetWeight
    have he : y = -k ↔ -y = k := by omega
    simp only [he]
  simpa only [rawPrefixOffset, hw, neg_zero] using prefixMoment_reflect s h (offsetWeight k) 0

theorem rawOdd_tsum_eq_green (x : ℤ) :
    (∑' H : ℕ, rawPrefixOffset true (2 * H + 1) 0 x) = ofReal (actualSkewGreen x) := by
  unfold actualSkewGreen
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => toReal_nonneg) (actualSkewGreen_summable x)]
  exact tsum_congr (fun H => (ofReal_toReal (rawPrefixOffset_ne_top _ _ _ _)).symm)

private theorem rawDepth_tsum_direct (x : ℤ) :
    (∑' h : ℕ, rawPrefixOffset true h x 0) = 2 * ofReal (actualSkewGreen x) := by
  rw [← tsum_even_add_odd summable summable]
  have he (H : ℕ) : rawPrefixOffset true (2 * H) x 0 = rawPrefixOffset true (2 * H + 1) x 0 :=
    prefixMoment_even_odd H (offsetWeight 0) x
  simp_rw [he, rawPrefixOffset_from_zero true (2 * _ + 1) x 0, zero_sub,
    rawPrefixOffset_zero_symmetric, rawOdd_tsum_eq_green, two_mul]

private theorem rawDepth_tsum_skew (x : ℤ) :
    offsetWeight 0 x + (∑' h : ℕ, rawPrefixOffset false h x 0) =
      2 * ofReal (actualSkewGreen x) := by
  rw [← rawDepth_tsum_direct]
  have he (h : ℕ) : rawPrefixOffset true (h + 1) x 0 = rawPrefixOffset false h x 0 :=
    prefixMoment_direct_unkilled h (offsetWeight 0) x
  have hz : rawPrefixOffset true 0 x 0 = offsetWeight 0 x :=
    prefixMoment_zero false true (offsetWeight 0) x
  rw [tsum_eq_zero_add' (f := fun h : ℕ => rawPrefixOffset true h x 0) summable, hz]
  simp_rw [he]

theorem boltzmannPointMass_ne_top (s : Bool) (x : ℤ) :
    boltzmannPointMass s x ≠ ∞ := by
  rw [boltzmannPointMass_eq_depths]
  apply mul_ne_top ofReal_ne_top
  have hf : 2 * ofReal (actualSkewGreen x) ≠ ∞ :=
    mul_ne_top (by norm_num) ofReal_ne_top
  cases s with
  | true => rwa [rawDepth_tsum_direct]
  | false =>
    apply ne_top_of_le_ne_top hf
    rw [← rawDepth_tsum_skew]
    exact le_add_self

private theorem boltzmannPointMass_toReal (s : Bool) (x : ℤ) :
    (boltzmannPointMass s x).toReal = boltzmannPointMoment s x 1 1 := by
  unfold boltzmannPointMass boltzmannPointMoment
  rw [tsum_toReal_eq (fun _ => mul_ne_top ofReal_ne_top (by simp))]
  simp_rw [toReal_mul, toReal_ofReal (boltzmannTreeWeight_nonneg _),
    toReal_natCast, weightedPointPower, normalizedPointCount, div_one, pow_one]

theorem summable_weightedPointPower_one (s : Bool) (x : ℤ) :
    Summable (weightedPointPower (s := s) x 1 1) := by
  have h := summable_toReal (boltzmannPointMass_ne_top s x)
  apply h.congr
  intro t
  simp only [toReal_mul,
    toReal_ofReal (boltzmannTreeWeight_nonneg _), toReal_natCast,
    weightedPointPower, normalizedPointCount, div_one, pow_one]

private theorem actualSkewGreen_nonneg' (x : ℤ) : 0 ≤ actualSkewGreen x :=
  tsum_nonneg fun _ => toReal_nonneg

theorem boltzmannPointMoment_one_direct (x : ℤ) :
    boltzmannPointMoment true x 1 1 = 2 * pointLeafProbability * actualSkewGreen x := by
  rw [← boltzmannPointMass_toReal, boltzmannPointMass_eq_depths,
    rawDepth_tsum_direct, toReal_mul, toReal_mul, toReal_ofReal pointLeafProbability_nonneg,
    toReal_ofReal (actualSkewGreen_nonneg' x), ENNReal.toReal_ofNat]
  ring

theorem boltzmannPointMoment_one_skew (x : ℤ) :
    boltzmannPointMoment false x 1 1 =
      2 * pointLeafProbability * actualSkewGreen x - pointLeafProbability * (if x = 0 then 1 else 0) := by
  let a : ℝ≥0∞ := ∑' h : ℕ, rawPrefixOffset false h x 0
  have ha : a ≠ ∞ := by
    have hf : 2 * ofReal (actualSkewGreen x) ≠ ∞ :=
      mul_ne_top (by norm_num) ofReal_ne_top
    apply ne_top_of_le_ne_top hf
    rw [← rawDepth_tsum_skew]
    exact le_add_self
  have hd : offsetWeight 0 x ≠ ∞ := by unfold offsetWeight; split_ifs <;> simp
  have h := congrArg toReal (rawDepth_tsum_skew x)
  rw [toReal_add hd ha, toReal_mul, ENNReal.toReal_ofNat,
    toReal_ofReal (actualSkewGreen_nonneg' x)] at h
  have hz : (offsetWeight 0 x).toReal = if x = 0 then 1 else 0 := by
    by_cases hx : x = 0 <;> simp [offsetWeight, hx]
  rw [hz] at h
  rw [← boltzmannPointMass_toReal, boltzmannPointMass_eq_depths,
    toReal_mul, toReal_ofReal pointLeafProbability_nonneg]
  linear_combination pointLeafProbability * h

end SeparableSource.SchroederChildren

end
end Item38_SchroederFirstMoment

section Item38_SchroederMarkedAncestor

noncomputable section
open scoped Classical ENNReal

namespace SeparableSource.SchroederChildren

abbrev PointToll := ∀ s : Bool, FittingTree s → ℤ → ℝ≥0∞

private theorem markedChild_fits (s : Bool) (t : FittingTree (!s)) :
    t.1.2.leftIndecomposable ∧ rootKind t.1.2 ≠ some s := by
  refine ⟨t.2.1, ?_⟩
  obtain e | e := t.2.2 <;> rw [e] <;> cases s <;> decide

def fillMarkedChild {s : Bool} (p : RootRecord s × FittingTree (!s)) : FittingTree s :=
  let u := p.1.fill p.2.1 (markedChild_fits s p.2)
  ⟨u.1, u.2.1, Or.inl u.2.2⟩

theorem fillMarkedChild_size {s : Bool} (p : RootRecord s × FittingTree (!s)) :
    (fillMarkedChild p).1.1 = p.2.1.1 + p.1.sideSize :=
  p.1.fill_size p.2.1 (markedChild_fits s p.2)

theorem fillMarkedChild_size_lt {s : Bool} (p : RootRecord s × FittingTree (!s)) :
    p.2.1.1 < (fillMarkedChild p).1.1 := by
  have h (ts : List PackedTree) (ht : ts ≠ []) : 0 < (ts.map Sigma.fst).sum := by
    cases ts with
    | nil => contradiction
    | cons t ts =>
      rw [List.map_cons, List.sum_cons]
      exact t.2.size_pos.trans_le (Nat.le_add_right _ _)
  rw [fillMarkedChild_size]
  have hp := p.1.hasSide
  unfold RootRecord.sideSize
  rcases hp with hp | hp
  · have := h _ hp
    omega
  · have := h _ hp
    omega

def childToll (T : PointToll) : PointToll :=
  fun s t x => ∑' p : {p : RootRecord s × FittingTree (!s) // fillMarkedChild p = t},
    T (!s) p.1.2 (p.1.1.childTarget x)

def layerToll (T : PointToll) : ℕ → PointToll
  | 0 => T
  | h + 1 => childToll (layerToll T h)

def meanToll (T : PointToll) (s : Bool) (x : ℤ) : ℝ≥0∞ :=
  ∑' t : FittingTree s, ofReal (boltzmannTreeWeight t) * T s t x

private theorem fillMarkedChild_weight {s : Bool} (p : RootRecord s × FittingTree (!s)) :
    ofReal (boltzmannTreeWeight (fillMarkedChild p)) =
      criticalWeight p.1.sideSize * ofReal (boltzmannTreeWeight p.2) := by
  let R := SchroederAtoms.radius
  have hR : 0 ≤ R := SeparableSize.radius_bounds.1.le
  have hw :
      boltzmannTreeWeight (fillMarkedChild p) = R ^ p.1.sideSize * boltzmannTreeWeight p.2 := by
    unfold boltzmannTreeWeight
    rw [fillMarkedChild_size, Nat.add_comm, pow_add, mul_div_assoc]
  rw [hw, ofReal_mul (pow_nonneg hR _), ofReal_pow hR]
  rfl

theorem mean_childToll (T : PointToll) (s : Bool) (x : ℤ) :
    meanToll (childToll T) s x =
      ∑' r : RootRecord s, criticalWeight r.sideSize * meanToll T (!s) (r.childTarget x) := by
  let e := sigmaFiberEquiv (fillMarkedChild (s := s))
  let g := fun p : RootRecord s × FittingTree (!s) =>
    ofReal (boltzmannTreeWeight (fillMarkedChild p)) * T (!s) p.2 (p.1.childTarget x)
  have he : meanToll (childToll T) s x = ∑' p, g p := by
    rw [← e.tsum_eq, tsum_sigma']
    unfold meanToll childToll
    simp_rw [← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro t
    apply tsum_congr
    intro p
    change ofReal (boltzmannTreeWeight t) * T (!s) p.1.2 (p.1.1.childTarget x) =
      ofReal (boltzmannTreeWeight (fillMarkedChild p.1)) * T (!s) p.1.2 (p.1.1.childTarget x)
    rw [p.2]
  rw [he, tsum_prod']
  simp_rw [g, fillMarkedChild_weight, mul_assoc, ENNReal.tsum_mul_left, meanToll]

theorem mean_layerToll (T : PointToll) (h : ℕ) (s : Bool) (x : ℤ) :
    meanToll (layerToll T h) s x =
      ∑' r : Layer s h, criticalWeight r.1.sideSize * meanToll T r.1.bottomSign (r.1.bottomTarget x) := by
  induction h generalizing s x with
  | zero =>
    rw [tsum_eq_single (⟨.stop s, rfl⟩ : Layer s 0)]
    · simp [layerToll, criticalWeight, SpineRecord.sideSize, SpineRecord.bottomSign, SpineRecord.bottomTarget]
    · rintro ⟨r, hr⟩ hn
      cases r with
      | stop _ => exact False.elim (hn rfl)
      | step _ _ => simp [SpineRecord.depth] at hr
  | succ h ih =>
    rw [layerToll, mean_childToll, ← (nextLayer s h).tsum_eq, tsum_prod']
    simp_rw [ih]
    apply tsum_congr
    intro root
    rw [← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro tail
    change criticalWeight root.sideSize *
        (criticalWeight tail.1.sideSize * meanToll T tail.1.bottomSign (tail.1.bottomTarget (root.childTarget x))) =
      criticalWeight (root.sideSize + tail.1.sideSize) *
        meanToll T tail.1.bottomSign (tail.1.bottomTarget (root.childTarget x))
    rw [criticalWeight_add, mul_assoc]

theorem tsum_layerToll_eq_of_local (Q T : PointToll)
    (hlocal : ∀ s t x, Q s t x = T s t x + childToll Q s t x)
    (s : Bool) (t : FittingTree s) (x : ℤ) :
    (∑' h : ℕ, layerToll T h s t x) = Q s t x := by
  suffices h : ∀ n, ∀ s : Bool, ∀ t : FittingTree s, t.1.1 = n →
      ∀ x : ℤ, (∑' h : ℕ, layerToll T h s t x) = Q s t x from h _ s t rfl x
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro s t hn x
    rw [tsum_eq_zero_add' (f := fun h => layerToll T h s t x) summable, hlocal]
    change T s t x + (∑' h : ℕ, childToll (layerToll T h) s t x) =
      T s t x + childToll Q s t x
    congr 1
    simp only [childToll]
    rw [tsum_comm]
    apply tsum_congr
    intro p
    have hs := congrArg (fun u : FittingTree s => u.1.1) p.2
    have hp : p.1.2.1.1 < n := (fillMarkedChild_size_lt p.1).trans_le (le_of_eq (hs.trans hn))
    exact ih p.1.2.1.1 hp (!s) p.1.2 rfl (p.1.1.childTarget x)

theorem meanToll_eq_marked_ancestor (Q T : PointToll)
    (hlocal : ∀ s t x, Q s t x = T s t x + childToll Q s t x)
    (s : Bool) (x : ℤ) :
    meanToll Q s x = ∑' h : ℕ, ∑' r : Layer s h,
      criticalWeight r.1.sideSize * meanToll T r.1.bottomSign (r.1.bottomTarget x) := by
  calc
    _ = ∑' t : FittingTree s, ∑' h : ℕ, ofReal (boltzmannTreeWeight t) * layerToll T h s t x := by
      unfold meanToll
      simp_rw [ENNReal.tsum_mul_left, tsum_layerToll_eq_of_local Q T hlocal]
    _ = ∑' h : ℕ, meanToll (layerToll T h) s x := tsum_comm
    _ = _ := tsum_congr (fun h => mean_layerToll T h s x)

end SeparableSource.SchroederChildren

end
end Item38_SchroederMarkedAncestor

section Item38_SchroederMarkedGreen

noncomputable section
open scoped Classical ENNReal

namespace SeparableSource.SchroederChildren

private theorem SpineRecord.bottomSign_of_depth {s : Bool} (r : SpineRecord s) :
    r.bottomSign = if r.depth % 2 = 0 then s else !s := by
  induction r with
  | stop s => simp [SpineRecord.bottomSign, SpineRecord.depth]
  | @step s root tail ih =>
    change tail.bottomSign = if (tail.depth + 1) % 2 = 0 then s else !s
    rw [ih]
    by_cases h : tail.depth % 2 = 0
    · have h' : (tail.depth + 1) % 2 ≠ 0 := by omega
      simp [h, h']
    · have h' : (tail.depth + 1) % 2 = 0 := by omega
      simp [h, h']

private theorem terminal_even (s : Bool) (h : ℕ) (r : Layer s (2 * h)) :
    r.1.bottomSign = s := by
  rw [SpineRecord.bottomSign_of_depth, r.2, if_pos (by omega)]

private theorem terminal_odd (s : Bool) (h : ℕ) (r : Layer s (2 * h + 1)) :
    r.1.bottomSign = !s := by
  rw [SpineRecord.bottomSign_of_depth, r.2, if_neg (by omega)]

private theorem rawOffset_eq_indicator (s : Bool) (h : ℕ) (x y : ℤ) :
    rawPrefixOffset s h x y =
      ∑' r : Layer s h, criticalWeight r.1.sideSize * offsetWeight y (r.1.bottomTarget x) := by
  unfold rawPrefixOffset prefixMoment
  simp only [Bool.false_eq_true, false_implies, if_true]

private theorem layer_endpoint_weight (s : Bool) (h : ℕ) (x : ℤ) (w : ℤ → ℝ≥0∞) :
    (∑' r : Layer s h, criticalWeight r.1.sideSize * w (r.1.bottomTarget x)) =
      ∑' y : ℤ, rawPrefixOffset s h x y * w y := by
  let f := fun (r : Layer s h) (y : ℤ) =>
    (criticalWeight r.1.sideSize * offsetWeight y (r.1.bottomTarget x)) * w y
  have he (r : Layer s h) : (∑' y, f r y) = criticalWeight r.1.sideSize * w (r.1.bottomTarget x) := by
    rw [tsum_eq_single (r.1.bottomTarget x)]
    · simp [f, offsetWeight]
    · intro y hy
      simp [f, offsetWeight, Ne.symm hy]
  calc
    _ = ∑' r : Layer s h, ∑' y : ℤ, f r y := by simp_rw [he]
    _ = ∑' y : ℤ, ∑' r : Layer s h, f r y := tsum_comm
    _ = _ := by simp_rw [f, ENNReal.tsum_mul_right, ← rawOffset_eq_indicator]

private theorem rawOffset_even (H : ℕ) (x y : ℤ) :
    rawPrefixOffset true (2 * H) x y = rawPrefixOffset true (2 * H + 1) x y :=
  prefixMoment_even_odd H (offsetWeight y) x

private theorem rawOffset_skew_odd (H : ℕ) (x y : ℤ) :
    rawPrefixOffset false (2 * H + 1) x y = rawPrefixOffset true (2 * (H + 1) + 1) x y := by
  have h : rawPrefixOffset true ((2 * H + 1) + 1) x y = rawPrefixOffset false (2 * H + 1) x y :=
    prefixMoment_direct_unkilled (2 * H + 1) (offsetWeight y) x
  rw [show 2 * H + 1 + 1 = 2 * (H + 1) by omega, rawOffset_even] at h
  exact h.symm

def positiveTimeGreenMass (x : ℤ) : ℝ≥0∞ :=
  ∑' H : ℕ, rawPrefixOffset true (2 * (H + 1) + 1) 0 x

theorem zeroStep_add_positiveTimeGreen (x : ℤ) :
    offsetWeight x 0 + positiveTimeGreenMass x = ofReal (actualSkewGreen x) := by
  rw [← rawOdd_tsum_eq_green, tsum_eq_zero_add'
    (f := fun H : ℕ => rawPrefixOffset true (2 * H + 1) 0 x) summable]
  unfold positiveTimeGreenMass
  congr 1
  change offsetWeight x 0 = rawPrefixOffset true 1 0 x
  unfold rawPrefixOffset
  rw [show (1 : ℕ) = 0 + 1 by rfl, prefixMoment_direct_unkilled, prefixMoment_zero]

theorem sum_direct_ancestor_paths (D : ℤ → ℝ≥0∞) (s : Bool) (x : ℤ) :
    (∑' h : ℕ, ∑' r : Layer s h, criticalWeight r.1.sideSize *
      (if r.1.bottomSign then D (r.1.bottomTarget x) else 0)) =
      ∑' y : ℤ, (if s then ofReal (actualSkewGreen (y - x))
        else positiveTimeGreenMass (y - x)) * D y := by
  rw [← tsum_even_add_odd summable summable]
  cases s with
  | true =>
    simp_rw [terminal_even, terminal_odd, Bool.not_true, if_true, Bool.false_eq_true, if_false,
      mul_zero, tsum_zero, add_zero, layer_endpoint_weight, rawOffset_even,
      rawPrefixOffset_from_zero true _ x]
    rw [tsum_comm]
    simp_rw [ENNReal.tsum_mul_right, rawOdd_tsum_eq_green]
  | false =>
    simp_rw [terminal_even, terminal_odd, Bool.not_false, if_true, Bool.false_eq_true, if_false,
      mul_zero, tsum_zero, zero_add, layer_endpoint_weight, rawOffset_skew_odd,
      rawPrefixOffset_from_zero true _ x]
    rw [tsum_comm]
    simp_rw [ENNReal.tsum_mul_right, positiveTimeGreenMass]

theorem meanToll_eq_firstMoment_add_green (Q T : PointToll) (D : ℤ → ℝ≥0∞)
    (hlocal : ∀ s t x, Q s t x = T s t x + childToll Q s t x)
    (hmean : ∀ s x, meanToll T s x = ofReal pointLeafProbability * offsetWeight 0 x +
      (if s then D x else 0)) (s : Bool) (x : ℤ) :
    meanToll Q s x = boltzmannPointMass s x +
      ∑' y : ℤ, (if s then ofReal (actualSkewGreen (y - x))
        else positiveTimeGreenMass (y - x)) * D y := by
  rw [meanToll_eq_marked_ancestor Q T hlocal]
  simp_rw [hmean, mul_add, tsum_add]
  rw [sum_direct_ancestor_paths]
  congr 1
  rw [boltzmannPointMass_eq_depths]
  have hleaf (h : ℕ) :
      (∑' r : Layer s h, criticalWeight r.1.sideSize *
        (ofReal pointLeafProbability * offsetWeight 0 (r.1.bottomTarget x))) =
      ofReal pointLeafProbability * rawPrefixOffset s h x 0 := by
    simp_rw [mul_left_comm (criticalWeight _), ENNReal.tsum_mul_left, ← rawOffset_eq_indicator]
  simp_rw [hleaf, ENNReal.tsum_mul_left]

end SeparableSource.SchroederChildren

end
end Item38_SchroederMarkedGreen

section Item38_SchroederChildMoment

noncomputable section
open scoped Classical ENNReal BigOperators

namespace SeparableSource.SchroederChildren

def asFitting {s : Bool} (t : CanonicalRoot s) : FittingTree s :=
  ⟨t.1, t.2.1, Or.inl t.2.2⟩

def orderedChildren {s : Bool} (t : CanonicalRoot s) : List PackedTree :=
  childrenFor s t.1.2

private def listSize (ts : List PackedTree) : ℕ := (ts.map Sigma.fst).sum

private theorem item38_SchroederChildMoment_child_fits (s : Bool) (t : PackedTree) :
    Fits (!s) t ↔ t.2.leftIndecomposable ∧ rootKind t.2 ≠ some s := by
  cases s <;> cases h : rootKind t.2 <;> simp [Fits, h]

private abbrev ChildFiber {s : Bool} (t : CanonicalRoot s) :=
  {p : RootRecord s × FittingTree (!s) // fillMarkedChild p = asFitting t}

private theorem children_of_childFiber {s : Bool} (t : CanonicalRoot s) (p : ChildFiber t) :
    orderedChildren t = p.1.1.before ++ p.1.2.1 :: p.1.1.after := by
  let u := p.1.1.fill p.1.2.1 ((item38_SchroederChildMoment_child_fits s p.1.2.1).1 p.1.2.2)
  have h : u = t := Subtype.ext (congrArg (fun v : FittingTree s => v.1) p.2)
  calc
    _ = orderedChildren u := congrArg orderedChildren h.symm
    _ = _ := p.1.1.fill_children _ _

private def childFiberIndex {s : Bool} (t : CanonicalRoot s) (p : ChildFiber t) :
    Fin (orderedChildren t).length :=
  ⟨p.1.1.before.length, by rw [children_of_childFiber t p, List.length_append, List.length_cons]; omega⟩

private theorem childFiberIndex_injective {s : Bool} (t : CanonicalRoot s) :
    Injective (childFiberIndex t) := by
  intro p q h
  have hlen : p.1.1.before.length = q.1.1.before.length := congrArg Fin.val h
  have hlist := (children_of_childFiber t p).symm.trans (children_of_childFiber t q)
  have hb : p.1.1.before = q.1.1.before := by
    calc
      _ = (p.1.1.before ++ p.1.2.1 :: p.1.1.after).take p.1.1.before.length := List.take_left.symm
      _ = _ := by rw [hlist, hlen, List.take_left]
  rw [hb] at hlist
  obtain ⟨hc, ha⟩ := List.cons.inj (List.append_cancel_left hlist)
  have hr (a b : RootRecord s) (hb : a.before = b.before) (ha : a.after = b.after) : a = b := by
    cases a
    cases b
    simp_all
  exact Subtype.ext (Prod.ext (hr _ _ hb ha) (Subtype.ext hc))

private theorem childFiberIndex_surjective {s : Bool} (t : CanonicalRoot s) :
    Function.Surjective (childFiberIndex t) := by
  intro i
  let xs := orderedChildren t
  let before := xs.take i
  let after := xs.drop (i + 1)
  let a := xs[i]
  have hi : i.1 < xs.length := i.isLt
  have hsplit : before ++ a :: after = xs := by
    calc
      _ = xs.take i ++ xs.drop i :=
        congrArg (xs.take i ++ ·) (List.drop_eq_getElem_cons hi).symm
      _ = xs := List.take_append_drop _ _
  let node := nodeEquiv s t
  have hmember : a ∈ node.children := List.getElem_mem i.isLt
  have ha := node.alternating a hmember
  let u : FittingTree (!s) := ⟨a, (item38_SchroederChildMoment_child_fits s a).2 ha⟩
  have hSide : before ≠ [] ∨ after ≠ [] := by
    by_contra! h
    have hn : 2 ≤ xs.length := node.arity
    rw [← hsplit, h.1, h.2] at hn
    simp at hn
  let r : RootRecord s :=
    ⟨before, after, hSide, fun b hb => node.alternating b (by
      change b ∈ xs
      rw [← hsplit, List.mem_append, List.mem_cons]
      rcases List.mem_append.mp hb with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h))⟩
  have hnode : r.fillNode a ha = node := NodeData.ext hsplit
  have hfill : fillMarkedChild (r, u) = asFitting t := by
    apply Subtype.ext
    change ((nodeEquiv s).symm (r.fillNode a ha)).1 = t.1
    rw [hnode, Equiv.symm_apply_apply]
  refine ⟨⟨(r, u), hfill⟩, ?_⟩
  apply Fin.ext
  exact List.length_take_of_le i.isLt.le

def childFiberEquiv {s : Bool} (t : CanonicalRoot s) :
    ChildFiber t ≃ Fin (orderedChildren t).length :=
  ofBijective (childFiberIndex t) ⟨childFiberIndex_injective t, childFiberIndex_surjective t⟩

private theorem childFiber_eq_getElem {s : Bool} (t : CanonicalRoot s) (p : ChildFiber t) :
    p.1.2.1 = (orderedChildren t)[childFiberEquiv t p] := by
  have hdrop : (orderedChildren t).drop (childFiberEquiv t p) = p.1.2.1 :: p.1.1.after := by
    change (orderedChildren t).drop p.1.1.before.length = _
    rw [children_of_childFiber t p, List.drop_left]
  rw [List.drop_eq_getElem_cons (childFiberEquiv t p).isLt] at hdrop
  exact (List.cons.inj hdrop).1.symm

private theorem childFiber_before {s : Bool} (t : CanonicalRoot s) (p : ChildFiber t) :
    p.1.1.before = (orderedChildren t).take (childFiberEquiv t p) := by
  change p.1.1.before = (orderedChildren t).take p.1.1.before.length
  rw [children_of_childFiber t p, List.take_left]

private theorem childFiber_after {s : Bool} (t : CanonicalRoot s) (p : ChildFiber t) :
    p.1.1.after = (orderedChildren t).drop ((childFiberEquiv t p).1 + 1) := by
  change p.1.1.after = (orderedChildren t).drop (p.1.1.before.length + 1)
  rw [List.drop_add_one_eq_tail_drop, children_of_childFiber t p, List.drop_left]
  rfl

def nodeChildTarget {s : Bool} (t : CanonicalRoot s) (i : Fin (orderedChildren t).length) (x : ℤ) : ℤ :=
  if s then x else x - (listSize ((orderedChildren t).drop (i.1 + 1)) : ℤ) + listSize ((orderedChildren t).take i)

private theorem childFiber_target {s : Bool} (t : CanonicalRoot s) (p : ChildFiber t) (x : ℤ) :
    p.1.1.childTarget x = nodeChildTarget t (childFiberEquiv t p) x := by
  change (if s then x else x - (listSize p.1.1.after : ℤ) + listSize p.1.1.before) = _
  rw [childFiber_before t p, childFiber_after t p, nodeChildTarget]

def pointPowerToll (r : ℕ) : PointToll := fun _ t x =>
  (diagonalPointCount t.1.2.toPerm x : ℝ≥0∞) ^ r

theorem childToll_pointPower_eq_sum (r : ℕ) {s : Bool} (t : CanonicalRoot s) (x : ℤ) :
    childToll (pointPowerToll r) s (asFitting t) x = ∑ i : Fin (orderedChildren t).length,
      (diagonalPointCount ((orderedChildren t)[i]).2.toPerm (nodeChildTarget t i x) : ℝ≥0∞) ^ r := by
  unfold childToll pointPowerToll
  rw [← (childFiberEquiv t).symm.tsum_eq, tsum_fintype]
  apply Finset.sum_congr rfl
  intro i _
  let p := (childFiberEquiv t).symm i
  have ha : p.1.2.1 = (orderedChildren t)[i] := by simpa [p] using childFiber_eq_getElem t p
  have hx : p.1.1.childTarget x = nodeChildTarget t i x := by simpa [p] using childFiber_target t p x
  change (diagonalPointCount p.1.2.1.2.toPerm (p.1.1.childTarget x) : ℝ≥0∞) ^ r = _
  rw [ha, hx]

def orderedPointPowerSum (r : ℕ) (s : Bool) : ℕ → List PackedTree → ℤ → ℝ≥0∞
  | _, [], _ => 0
  | left, t :: ts, x =>
    (diagonalPointCount t.2.toPerm (if s then x else x - (listSize ts : ℤ) + left) : ℝ≥0∞) ^ r +
      orderedPointPowerSum r s (left + t.1) ts x

private def listChildTarget (s : Bool) (left : ℕ) (ts : List PackedTree)
    (i : Fin ts.length) (x : ℤ) : ℤ :=
  if s then x else x - (listSize (ts.drop (i.1 + 1)) : ℤ) + (left + listSize (ts.take i) : ℕ)

private theorem orderedPointPowerSum_index (r : ℕ) (s : Bool) (left : ℕ)
    (ts : List PackedTree) (x : ℤ) :
    orderedPointPowerSum r s left ts x =
      ∑ i : Fin ts.length, (diagonalPointCount ts[i].2.toPerm (listChildTarget s left ts i x) : ℝ≥0∞) ^ r := by
  induction ts generalizing left with
  | nil => simp [orderedPointPowerSum]
  | cons t ts ih =>
    rw [orderedPointPowerSum, ih]
    change _ = ∑ i : Fin (ts.length + 1),
      (diagonalPointCount (t :: ts)[i].2.toPerm (listChildTarget s left (t :: ts) i x) : ℝ≥0∞) ^ r
    rw [Fin.sum_univ_succ]
    simp [listChildTarget, listSize, Nat.add_assoc]
    rfl

theorem childToll_pointPower_eq_list (r : ℕ) {s : Bool} (t : CanonicalRoot s) (x : ℤ) :
    childToll (pointPowerToll r) s (asFitting t) x =
      orderedPointPowerSum r s 0 (orderedChildren t) x := by
  rw [childToll_pointPower_eq_sum, orderedPointPowerSum_index]
  simp [nodeChildTarget, listChildTarget]

private theorem fuseRight_none_iff (s : Bool) (ts : List PackedTree) :
    fuseRight s ts = none ↔ ts = [] := by cases ts <;> simp [fuseRight]

private theorem fuseRight_pointPower_eq_ordered (s : Bool) (r : ℕ) (hr : 0 < r)
    (hDirect : s = true → r = 1) (left : ℕ) (ts : List PackedTree) (x : ℤ)
    (hAlt : ∀ t ∈ ts, t.2.leftIndecomposable ∧ rootKind t.2 ≠ some s)
    {t : PackedTree} (hFuse : fuseRight s ts = some t) :
    (diagonalPointCount t.2.toPerm (if s then x else x + left) : ℝ≥0∞) ^ r =
      orderedPointPowerSum r s left ts x := by
  induction ts generalizing t left with
  | nil => simp [fuseRight] at hFuse
  | cons a ts ih =>
    cases h : fuseRight s ts with
    | none =>
      have he := (fuseRight_none_iff s ts).1 h
      subst ts
      simp only [fuseRight, Option.elim_none, Option.some.injEq] at hFuse
      subst t
      simp [orderedPointPowerSum, listSize]
    | some b =>
      have hAlt' (u : PackedTree) (hu : u ∈ ts) :
          u.2.leftIndecomposable ∧ rootKind u.2 ≠ some s :=
        hAlt u (List.mem_cons_of_mem _ hu)
      have hb : b.1 = listSize ts := (fuseRight_properties s ts hAlt' h).2.1
      change some ((fuseRight s ts).elim a (glue s a)) = some t at hFuse
      rw [h, Option.elim_some, Option.some.injEq] at hFuse
      subst t
      have htail := ih (left + a.1) hAlt' h
      rw [orderedPointPowerSum, ← htail]
      cases s with
      | false =>
        change (diagonalPointCount (skewSum a.2.toPerm b.2.toPerm) (x + left) : ℝ≥0∞) ^ r =
          (diagonalPointCount a.2.toPerm (x - (listSize ts : ℤ) + left) : ℝ≥0∞) ^ r +
          (diagonalPointCount b.2.toPerm (x + (left + a.1 : ℕ)) : ℝ≥0∞) ^ r
        rw [← cast_pow, diagonalPointPower_skewSum _ _ _ hr.ne', cast_add, cast_pow, cast_pow]
        have he₁ : x + (left : ℤ) - b.1 = x - (listSize ts : ℤ) + left := by rw [hb]; ring
        have he₂ : x + (left : ℤ) + a.1 = x + (↑(left + a.1) : ℤ) := by push_cast; ring
        rw [he₁, he₂]
      | true =>
        have hr' := hDirect rfl
        subst r
        change (diagonalPointCount (directSum a.2.toPerm b.2.toPerm) x : ℝ≥0∞) ^ 1 =
          (diagonalPointCount a.2.toPerm x : ℝ≥0∞) ^ 1 + (diagonalPointCount b.2.toPerm x : ℝ≥0∞) ^ 1
        rw [diagonalPointCount_directSum, cast_add]
        simp

private theorem pointPower_eq_childToll (r : ℕ) (hr : 0 < r) {s : Bool}
    (hDirect : s = true → r = 1) (t : CanonicalRoot s) (x : ℤ) :
    pointPowerToll r s (asFitting t) x = childToll (pointPowerToll r) s (asFitting t) x := by
  rw [childToll_pointPower_eq_list]
  have hAlt := childrenFor_alternate s t.1.2 t.2.1
  have hFuse := fuse_childrenFor s t.1.2
  simpa only [pointPowerToll, asFitting, orderedChildren, Nat.cast_zero, add_zero, ite_self] using
    fuseRight_pointPower_eq_ordered s r hr hDirect 0 (orderedChildren t) x hAlt hFuse

theorem pointPowerToll_skew_eq_childToll (r : ℕ) (hr : 0 < r)
    (t : CanonicalRoot false) (x : ℤ) :
    pointPowerToll r false (asFitting t) x = childToll (pointPowerToll r) false (asFitting t) x :=
  pointPower_eq_childToll r hr (by intro h; cases h) t x

theorem pointPowerToll_one_eq_childToll {s : Bool} (t : CanonicalRoot s) (x : ℤ) :
    pointPowerToll 1 s (asFitting t) x = childToll (pointPowerToll 1) s (asFitting t) x :=
  pointPower_eq_childToll 1 (by norm_num) (fun _ => rfl) t x

private theorem orderedPointPowerSum_le_plainPower (r : ℕ) (hr : 0 < r) (s : Bool)
    (left : ℕ) (ts : List PackedTree) (x : ℤ) :
    orderedPointPowerSum r s left ts x ≤ (orderedPointPowerSum 1 s left ts x) ^ r := by
  induction ts generalizing left with
  | nil => simp [orderedPointPowerSum, zero_pow hr.ne']
  | cons a ts ih =>
    rw [orderedPointPowerSum, orderedPointPowerSum, pow_one]
    exact (add_le_add_right (ih (left + a.1)) _).trans (pow_add_pow_le zero_le zero_le hr.ne')

def pointLeafTree (s : Bool) : FittingTree s := ⟨⟨1, .leaf⟩, trivial, Or.inr rfl⟩

private theorem leaf_eq_pointLeafTree {s : Bool} (t : FittingTree s) (h : rootKind t.1.2 = none) :
    t = pointLeafTree s := by
  obtain ⟨⟨n, t⟩, ht⟩ := t
  cases t with
  | leaf => rfl
  | direct _ _ => cases h
  | skew _ _ => cases h

private theorem childToll_pointLeafTree (T : PointToll) (s : Bool) (x : ℤ) :
    childToll T s (pointLeafTree s) x = 0 := by
  let _ : IsEmpty {p : RootRecord s × FittingTree (!s) // fillMarkedChild p = pointLeafTree s} :=
    ⟨fun p => by
      have hf := fillMarkedChild_size_lt p.1
      have hc := p.1.2.1.2.size_pos
      have he := congrArg (fun t : FittingTree s => t.1.1) p.2
      change (fillMarkedChild p.1).1.1 = 1 at he
      omega⟩
  rw [childToll, tsum_empty]

theorem pointPowerToll_pointLeafTree (r : ℕ) (hr : 0 < r) (s : Bool) (x : ℤ) :
    pointPowerToll r s (pointLeafTree s) x = offsetWeight 0 x := by
  unfold pointPowerToll pointLeafTree diagonalPointCount offsetWeight
  simp only [SignedBinaryTree.toPerm]
  by_cases h : x = 0
  · subst x
    simp
  · simp [h, Ne.symm h, zero_pow hr.ne']

theorem childToll_pointPower_le (r : ℕ) (hr : 0 < r) (s : Bool) (t : FittingTree s) (x : ℤ) :
    childToll (pointPowerToll r) s t x ≤ pointPowerToll r s t x := by
  by_cases h : rootKind t.1.2 = none
  · rw [leaf_eq_pointLeafTree t h, childToll_pointLeafTree]
    exact zero_le
  · let a : CanonicalRoot s := ⟨t.1, t.2.1, t.2.2.resolve_right h⟩
    have ha : asFitting a = t := Subtype.ext rfl
    have hineq := orderedPointPowerSum_le_plainPower r hr s 0 (orderedChildren a) x
    rw [← childToll_pointPower_eq_list r a, ← childToll_pointPower_eq_list 1 a,
      ← pointPowerToll_one_eq_childToll a, ha] at hineq
    simpa only [pointPowerToll, pow_one] using hineq

def localPointSplitToll (r : ℕ) : PointToll :=
  fun s t x => pointPowerToll r s t x - childToll (pointPowerToll r) s t x

theorem pointPowerToll_local_identity (r : ℕ) (hr : 0 < r) (s : Bool) (t : FittingTree s) (x : ℤ) :
    pointPowerToll r s t x = localPointSplitToll r s t x + childToll (pointPowerToll r) s t x :=
  (tsub_add_cancel_of_le (childToll_pointPower_le r hr s t x)).symm

theorem localPointSplitToll_pointLeafTree (r : ℕ) (hr : 0 < r) (s : Bool) (x : ℤ) :
    localPointSplitToll r s (pointLeafTree s) x = offsetWeight 0 x := by
  rw [localPointSplitToll, childToll_pointLeafTree, tsub_zero, pointPowerToll_pointLeafTree r hr]

theorem localPointSplitToll_skew_root (r : ℕ) (hr : 0 < r) (t : CanonicalRoot false) (x : ℤ) :
    localPointSplitToll r false (asFitting t) x = 0 := by
  rw [localPointSplitToll, ← pointPowerToll_skew_eq_childToll r hr, tsub_self]

theorem localPointSplitToll_direct_root (r : ℕ) (t : CanonicalRoot true) (x : ℤ) :
    localPointSplitToll r true (asFitting t) x =
      (diagonalPointCount t.1.2.toPerm x : ℝ≥0∞) ^ r -
      ∑ i : Fin (orderedChildren t).length,
        (diagonalPointCount ((orderedChildren t)[i]).2.toPerm x : ℝ≥0∞) ^ r := by
  rw [localPointSplitToll, childToll_pointPower_eq_sum]
  simp [nodeChildTarget, pointPowerToll, asFitting]

def fittingTreeRootEquiv (s : Bool) : Unit ⊕ CanonicalRoot s ≃ FittingTree s :=
  ofBijective (Sum.elim (fun _ => pointLeafTree s) asFitting) (by
    constructor
    · intro a b h
      rcases a with a | a <;> rcases b with b | b
      · cases a; cases b; rfl
      · have he := congrArg (fun t : FittingTree s => rootKind t.1.2) h
        change none = rootKind b.1.2 at he
        rw [b.2.2] at he
        cases he
      · have he := congrArg (fun t : FittingTree s => rootKind t.1.2) h
        change rootKind a.1.2 = none at he
        rw [a.2.2] at he
        cases he
      · exact congrArg Sum.inr (Subtype.ext (congrArg (fun t : FittingTree s => t.1) h))
    · intro t
      by_cases ht : rootKind t.1.2 = none
      · exact ⟨Sum.inl (), (leaf_eq_pointLeafTree t ht).symm⟩
      · exact ⟨Sum.inr ⟨t.1, t.2.1, t.2.2.resolve_right ht⟩, Subtype.ext rfl⟩)

theorem meanToll_eq_leaf_add_roots (T : PointToll) (s : Bool) (x : ℤ) :
    meanToll T s x =
      ofReal pointLeafProbability * T s (pointLeafTree s) x +
        ∑' t : CanonicalRoot s, ofReal (boltzmannTreeWeight (asFitting t)) * T s (asFitting t) x := by
  let e := fittingTreeRootEquiv s
  let f := fun v : Unit ⊕ CanonicalRoot s =>
    ofReal (boltzmannTreeWeight (e v)) * T s (e v) x
  have hf : (∑' v, f v) = (∑' u : Unit, f (.inl u)) + ∑' t : CanonicalRoot s, f (.inr t) :=
    Summable.tsum_sum (f := f) summable summable
  rw [meanToll, ← e.tsum_eq]
  change (∑' v, f v) = _
  rw [hf]
  have h : boltzmannTreeWeight (pointLeafTree s) = pointLeafProbability := by
    simp [boltzmannTreeWeight, pointLeafTree, pointLeafProbability]
  have hEval (u : Unit) : f (.inl u) =
      ofReal pointLeafProbability * T s (pointLeafTree s) x := by
    change ofReal (boltzmannTreeWeight (pointLeafTree s)) * T s (pointLeafTree s) x = _
    rw [h]
  have hUnit : (∑' u : Unit, f (.inl u)) =
      ofReal pointLeafProbability * T s (pointLeafTree s) x := by
    rw [tsum_fintype]
    simp [hEval]
  rw [hUnit]
  rfl

theorem meanLocalPointSplitToll_eq_leaf_add_roots (r : ℕ) (hr : 0 < r) (s : Bool) (x : ℤ) :
    meanToll (localPointSplitToll r) s x =
      ofReal pointLeafProbability * offsetWeight 0 x +
        ∑' t : CanonicalRoot s, ofReal (boltzmannTreeWeight (asFitting t)) *
          localPointSplitToll r s (asFitting t) x := by
  rw [meanToll_eq_leaf_add_roots, localPointSplitToll_pointLeafTree r hr]

theorem meanLocalPointSplitToll_skew (r : ℕ) (hr : 0 < r) (x : ℤ) :
    meanToll (localPointSplitToll r) false x = ofReal pointLeafProbability * offsetWeight 0 x := by
  rw [meanLocalPointSplitToll_eq_leaf_add_roots r hr]
  simp [localPointSplitToll_skew_root r hr]

private theorem pointPowerToll_finite (r : ℕ) (s : Bool) (t : FittingTree s) (x : ℤ) :
    ofReal (boltzmannTreeWeight t) * pointPowerToll r s t x ≠ ∞ := by
  unfold pointPowerToll
  exact mul_ne_top ofReal_ne_top (pow_ne_top (by simp))

theorem meanPointPower_toReal (r : ℕ) (s : Bool) (x : ℤ) :
    (meanToll (pointPowerToll r) s x).toReal = boltzmannPointMoment s x 1 r := by
  unfold meanToll boltzmannPointMoment
  rw [tsum_toReal_eq (fun t => pointPowerToll_finite r s t x)]
  simp_rw [toReal_mul, toReal_ofReal (boltzmannTreeWeight_nonneg _),
    pointPowerToll, toReal_pow, toReal_natCast,
    weightedPointPower, normalizedPointCount, div_one]

theorem summable_weightedPointPower_of_mean_ne_top (r : ℕ) (s : Bool) (x : ℤ)
    (h : meanToll (pointPowerToll r) s x ≠ ∞) :
    Summable (weightedPointPower (s := s) x 1 r) := by
  have h := summable_toReal h
  apply h.congr
  intro t
  simp only [toReal_mul, toReal_ofReal (boltzmannTreeWeight_nonneg _),
    pointPowerToll, toReal_pow, toReal_natCast,
    weightedPointPower, normalizedPointCount, div_one]

end SeparableSource.SchroederChildren

end
end Item38_SchroederChildMoment

section Item38_SchroederPointPowerGreen

noncomputable section
open scoped ENNReal

namespace SeparableSource.SchroederChildren

def directPointSplitMean (r : ℕ) (x : ℤ) : ℝ≥0∞ :=
  ∑' t : CanonicalRoot true, ofReal (boltzmannTreeWeight (asFitting t)) *
    localPointSplitToll r true (asFitting t) x

theorem meanPointPower_eq_firstMoment_add_green (r : ℕ) (hr : 0 < r) (s : Bool) (x : ℤ) :
    meanToll (pointPowerToll r) s x = boltzmannPointMass s x +
      ∑' y : ℤ, (if s then ofReal (actualSkewGreen (y - x))
        else positiveTimeGreenMass (y - x)) * directPointSplitMean r y := by
  apply meanToll_eq_firstMoment_add_green (pointPowerToll r) (localPointSplitToll r)
    (directPointSplitMean r) (pointPowerToll_local_identity r hr)
  intro a d
  cases a with
  | false =>
    rw [meanLocalPointSplitToll_skew r hr]
    simp
  | true =>
    rw [meanLocalPointSplitToll_eq_leaf_add_roots r hr]
    rfl

end SeparableSource.SchroederChildren

end
end Item38_SchroederPointPowerGreen

section Item38_SchroederDriftTail

noncomputable section
open scoped Interval
open Finset Set MeasureTheory
namespace SchroederConcaveDrift

private theorem posI {a b : ℕ} (ha : 0<a) (hab : a≤b) :
    (0:ℝ) ∉ uIcc (a:ℝ) b := by
  rw [Set.uIcc_of_le (by exact_mod_cast hab)]
  intro h
  exact (show 0<(a:ℝ) by exact_mod_cast ha).not_ge h.1

private theorem power_anti {a b : ℕ} {r : ℝ} (ha : 0<a) (hr : r≤0) :
    AntitoneOn (fun t:ℝ => t^r) (Set.Icc (a:ℝ) b) := by
  intro x hx y _ hxy
  exact Real.rpow_le_rpow_of_nonpos ((show 0<(a:ℝ) by exact_mod_cast ha).trans_le hx.1) hxy hr

private theorem upper_power_sum {x N : ℕ} (hx : 0<x) (hN : x≤N) {r : ℝ} (hr : r < -1) :
    ∑ j ∈ Finset.Ico x N, ((j+1:ℕ):ℝ)^r ≤
      ((x:ℝ)^(r+1)-(N:ℝ)^(r+1))/(-(r+1)) := by
  have h := (power_anti (b:=N) hx (by linarith : r≤0)).sum_le_integral_Ico hN
  rw [integral_rpow (Or.inr ⟨by linarith, posI hx hN⟩)] at h
  exact h.trans_eq (by rw [div_neg, ← neg_div, neg_sub])

private theorem lower_power_sum {x N : ℕ} (hN : x≤N) {r : ℝ} (hr : r < -1) :
    ((((x+1:ℕ):ℝ)^(r+1)-((N+1:ℕ):ℝ)^(r+1))/(-(r+1))) ≤
      ∑ j ∈ Finset.Ico x N, ((j+1:ℕ):ℝ)^r := by
  have h := (power_anti (a:=x+1) (b:=N+1) (by omega) (by linarith : r≤0)).integral_le_sum_Ico (by omega)
  rw [integral_rpow (Or.inr ⟨by linarith, posI (by omega : 0<x+1) (by omega : x+1≤N+1)⟩)] at h
  have he := Finset.sum_Ico_add (fun j:ℕ => (j:ℝ)^r) x N 1
  rw [← he] at h
  rw [div_neg, ← neg_div, neg_sub]
  simpa only [Nat.add_comm 1] using h

theorem power_tail_bound {x N : ℕ} (hx : 0<x) (hN : x≤N) {η : ℝ} (he : 0<η) (he' : η<1/2) :
    ∑ j ∈ Finset.Ico x N, (((j+1:ℕ):ℝ)^(-(3/2):ℝ)) * (((((j+1:ℕ):ℝ)/x)^η)-1) ≤
      (x:ℝ)^(-(1/2):ℝ)/(1/2-η) - 2*((x+1:ℕ):ℝ)^(-(1/2):ℝ) := by
  have x0 : 0<(x:ℝ) := by exact_mod_cast hx
  have N0 : 0<(N:ℝ) := by exact_mod_cast hx.trans_le hN
  let X := (x:ℝ)^η
  have Xpos : 0<X := rpow_pos_of_pos x0 _
  have hd : 0<1/2-η := by linarith
  have hU := upper_power_sum hx hN (r := -(3/2)+η) (by linarith)
  have hL := lower_power_sum hN (r := -(3/2)) (by norm_num)
  norm_num at hL
  have h₀ : -(3/2:ℝ)+η+1 = -(1/2)+η := by ring
  have h₁ : -(-(1/2:ℝ)+η)=1/2-η := by ring
  rw [h₀,h₁] at hU
  have eqterm (j:ℕ) :
      (((j+1:ℕ):ℝ)^(-(3/2):ℝ)) * (((((j+1:ℕ):ℝ)/x)^η)-1) =
      (((j+1:ℕ):ℝ)^(-(3/2:ℝ)+η))/X - ((j+1:ℕ):ℝ)^(-(3/2):ℝ) := by
    rw [div_rpow (by positivity) x0.le,rpow_add (by positivity)]
    dsimp [X]; ring
  simp_rw [eqterm]
  rw [Finset.sum_sub_distrib, ← sum_div]
  have cX : (x:ℝ)^(-(1/2:ℝ)+η) = (x:ℝ)^(-(1/2):ℝ)*X := rpow_add x0 _ _
  have cN : (N:ℝ)^(-(1/2:ℝ)+η) = (N:ℝ)^(-(1/2):ℝ)*(N:ℝ)^η := rpow_add N0 _ _
  rw [cX,cN] at hU
  have hxN : X ≤ (N:ℝ)^η := rpow_le_rpow x0.le (by exact_mod_cast hN) he.le
  have hnN : ((N+1:ℕ):ℝ)^(-(1/2):ℝ) ≤ (N:ℝ)^(-(1/2):ℝ) :=
    Real.rpow_le_rpow_of_nonpos N0 (by push_cast; linarith) (by norm_num)
  have tail : 2*((N+1:ℕ):ℝ)^(-(1/2):ℝ) * (1/2-η)*X ≤ (N:ℝ)^(-(1/2):ℝ)*(N:ℝ)^η := by
    calc
      _ ≤ (N:ℝ)^(-(1/2):ℝ)*(2*(1/2-η))*X := by
        apply mul_le_mul_of_nonneg_right _ Xpos.le
        nlinarith only [mul_le_mul_of_nonneg_right hnN hd.le]
      _ ≤ (N:ℝ)^(-(1/2):ℝ)*1*X := by
        apply mul_le_mul_of_nonneg_right _ Xpos.le
        apply mul_le_mul_of_nonneg_left _ (rpow_nonneg N0.le _)
        linarith
      _ ≤ _ := by rw [mul_one]; exact mul_le_mul_of_nonneg_left hxN (rpow_nonneg N0.le _)
  have U := (le_div_iff₀ hd).mp hU
  calc
    _ ≤ (∑ j ∈ Finset.Ico x N, ((j+1:ℕ):ℝ)^(-(3/2:ℝ)+η))/X -
        (2*((x+1:ℕ):ℝ)^(-(1/2):ℝ)-2*((N+1:ℕ):ℝ)^(-(1/2):ℝ)) := by
      apply sub_le_sub_left
      convert hL using 1 <;> push_cast <;> ring
    _ ≤ _ := by
      have haux :
          ((∑ j ∈ Finset.Ico x N, ((j+1:ℕ):ℝ)^(-(3/2:ℝ)+η)) +
            2*((N+1:ℕ):ℝ)^(-(1/2):ℝ)*X)/X ≤ (x:ℝ)^(-(1/2):ℝ)/(1/2-η) := by
        apply (div_le_div_iff₀ Xpos hd).2
        nlinarith only [U,tail]
      rw [add_div, mul_div_cancel_right₀ _ Xpos.ne'] at haux
      linarith only [haux]

private theorem lower_endpoint (x : ℕ) (hx : 0<x) :
    (x:ℝ)^(-(1/2):ℝ)*(1-1/(x:ℝ)) ≤ ((x+1:ℕ):ℝ)^(-(1/2):ℝ) := by
  have h0 : 0<(x:ℝ) := by exact_mod_cast hx
  let v := ((x:ℝ)+1)/x
  have hv : 1≤v := (one_le_div h0).2 (by linarith)
  have hpow := Real.rpow_le_rpow_of_exponent_le hv (by norm_num : (-1:ℝ) ≤ -(1/2:ℝ))
  have hbase : 1-1/(x:ℝ) ≤ v^(-1:ℝ) := by
    rw [Real.rpow_neg_one]
    dsimp [v]
    rw [inv_div]
    field_simp
    linarith
  have he : (x:ℝ)*v=(x:ℝ)+1 := by dsimp [v]; field_simp
  push_cast
  rw [← he, Real.mul_rpow h0.le (by linarith : 0≤v)]
  exact mul_le_mul_of_nonneg_left (hbase.trans hpow) (rpow_nonneg h0.le _)

theorem finite_log_drift_tail {β η b : ℝ} {x N : ℕ}
    (hβ : 0<β) (hb : 0≤b) (hη : 0<η) (hη' : η<1/2)
    (hx : 0<x) (hN : x≤N) (hc : β≤η*log (2+x:ℝ))
    (ν : ℕ → ℝ) (hν : ∀ k, 0≤ν k)
    (htail : ∀ k : ℕ, x<k → ν k ≤ b*(k:ℝ)^(-(3/2):ℝ)) :
    ∑ j ∈ Finset.Ico x N, 2*ν (j+1)*
      (logPower β (2+(j+1:ℕ):ℝ) - logPower β (2+x:ℝ)) ≤
      (2*b*β*(log (2+x:ℝ))^(β-1))*(x:ℝ)^(-(1/2):ℝ)*
      (2/(1/2-η)+2/((x:ℝ)*η)) := by
  let A := β*(log (2+x:ℝ))^(β-1)/η
  have x0 : 0<(x:ℝ) := by exact_mod_cast hx
  have hA : 0≤A := div_nonneg (mul_nonneg hβ.le (rpow_nonneg
    (log_nonneg (by linarith)) _)) hη.le
  have hC : 0≤2*b*A := mul_nonneg (mul_nonneg (by norm_num) hb) hA
  have tail := power_tail_bound hx hN hη hη'
  have hd : 0<1/2-η := by linarith
  calc
    _ ≤ ∑ j ∈ Finset.Ico x N, 2*b*A * ((((j+1:ℕ):ℝ)^(-(3/2):ℝ)) *
        (((((j+1:ℕ):ℝ)/x)^η)-1)) := by
      apply Finset.sum_le_sum
      intro j hj
      have hlt : x<j+1 := by have := (mem_Ico.mp hj).1; omega
      have hrat : 1≤((j+1:ℕ):ℝ)/(x:ℝ) := (one_le_div x0).2 (by exact_mod_cast hlt.le)
      have hpow : 0 ≤ ((((j+1:ℕ):ℝ)/(x:ℝ))^η)-1 := sub_nonneg.mpr (Real.one_le_rpow hrat hη.le)
      have hinc := logPower_increment hβ hη x0 (by exact_mod_cast hlt.le : (x:ℝ) ≤ ((j+1:ℕ):ℝ)) hc
      have h₁ := mul_le_mul_of_nonneg_left hinc (mul_nonneg (by norm_num : 0≤(2:ℝ)) (hν (j+1)))
      have h₂ := mul_le_mul_of_nonneg_right (htail (j+1) hlt) (mul_nonneg hA hpow)
      dsimp only [A] at *
      nlinarith only [h₁,h₂]
    _ = _ := (Finset.mul_sum _ _ _).symm
    _ ≤ 2*b*A * ((x:ℝ)^(-(1/2):ℝ)/(1/2-η) - 2*((x+1:ℕ):ℝ)^(-(1/2):ℝ)) :=
      mul_le_mul_of_nonneg_left tail hC
    _ ≤ 2*b*A * ((x:ℝ)^(-(1/2):ℝ)/(1/2-η) - 2*((x:ℝ)^(-(1/2):ℝ)*(1-1/(x:ℝ)))) := by
      apply mul_le_mul_of_nonneg_left _ hC
      linarith only [lower_endpoint x hx]
    _ = _ := by
      dsimp [A]
      generalize hD : 1/2-η = D at *
      generalize (x:ℝ)^(-(1/2):ℝ) = W
      generalize log (2+(x:ℝ))^(β-1) = Q
      field_simp [hd.ne', hη.ne', x0.ne']
      rw [← hD]
      ring

end SchroederConcaveDrift

end
end Item38_SchroederDriftTail

section Item38_SchroederPairedDrift

noncomputable section
open Finset Filter Topology
namespace SchroederConcaveDrift

def pairTerm (β : ℝ) (ν : ℕ → ℝ) (x j : ℕ) : ℝ :=
  ν (j+1) * (logPower β (2+(x:ℝ)+((j+1:ℕ):ℝ)) +
    logPower β (2+|(x:ℝ)-((j+1:ℕ):ℝ)|) - 2*logPower β (2+x:ℝ))

theorem sum_pairTerm_le {β η b : ℝ} {x N : ℕ} (hβ : 0<β)
    (hconc : β-1≤log 2) (hb : 0≤b) (hη : 0<η) (hη' : η<1/2)
    (hx : 0<x) (hN : x≤N) (hc : β≤η*log (2+x:ℝ))
    (ν : ℕ → ℝ) (hν : ∀ k, 0≤ν k)
    (htail : ∀ k : ℕ, x<k → ν k ≤ b*(k:ℝ)^(-(3/2):ℝ)) :
    ∑ j ∈ range N, pairTerm β ν x j ≤
      (2*b*β*(log (2+x:ℝ))^(β-1))*(x:ℝ)^(-(1/2):ℝ)*
      (2/(1/2-η)+2/((x:ℝ)*η)) := by
  have step (j : ℕ) := mul_le_mul_of_nonneg_left
    (paired_drift hβ.le hconc (cast_nonneg x) (cast_nonneg (j+1))) (hν (j+1))
  have inner : ∑ j ∈ range x, pairTerm β ν x j ≤ 0 := by
    apply Finset.sum_nonpos
    intro j hj
    have hj' : ((j+1:ℕ):ℝ) ≤ x := by exact_mod_cast Nat.succ_le_of_lt (mem_range.mp hj)
    simpa only [pairTerm, max_eq_left hj', sub_self, mul_zero] using step j
  have outer : ∑ j ∈ Ico x N, pairTerm β ν x j ≤
      ∑ j ∈ Ico x N, 2*ν (j+1)*(logPower β (2+(j+1:ℕ):ℝ)-logPower β (2+x:ℝ)) := by
    apply Finset.sum_le_sum
    intro j hj
    have hj' : (x:ℝ) ≤ ((j+1:ℕ):ℝ) := by exact_mod_cast (mem_Ico.mp hj).1.trans (Nat.le_succ j)
    have h := step j
    rw [max_eq_right hj'] at h
    unfold pairTerm
    linarith only [h]
  rw [← sum_range_add_sum_Ico (pairTerm β ν x) hN]
  exact (add_le_of_nonpos_left inner).trans (outer.trans (finite_log_drift_tail hβ hb hη hη' hx hN hc ν hν htail))

theorem tsum_pairTerm_le {β η b : ℝ} {x : ℕ} (hβ : 0<β)
    (hconc : β-1≤log 2) (hb : 0≤b) (hη : 0<η) (hη' : η<1/2)
    (hx : 0<x) (hc : β≤η*log (2+x:ℝ))
    (ν : ℕ → ℝ) (hν : ∀ k, 0≤ν k)
    (htail : ∀ k : ℕ, x<k → ν k ≤ b*(k:ℝ)^(-(3/2):ℝ))
    (hs : Summable (pairTerm β ν x)) :
    ∑' j, pairTerm β ν x j ≤
      (2*b*β*(log (2+x:ℝ))^(β-1))*(x:ℝ)^(-(1/2):ℝ)*
      (2/(1/2-η)+2/((x:ℝ)*η)) := by
  apply le_of_tendsto hs.hasSum.tendsto_sum_nat
  filter_upwards [eventually_ge_atTop x] with N hN
  exact sum_pairTerm_le hβ hconc hb hη hη' hx hN hc ν hν htail

end SchroederConcaveDrift

end
end Item38_SchroederPairedDrift

section Item38_SchroederDriftCoefficient

noncomputable section
open Filter Topology
namespace SchroederConcaveDrift

theorem eventually_drift_coefficient {b : ℝ} (hb : 0<b) (ν : ℕ → ℝ) (hν : ∀ k, 0≤ν k)
    (ht : Tendsto (fun k : ℕ => (k:ℝ)*Real.sqrt k*ν k) atTop (𝓝 b))
    (hs : ∀ x, Summable (pairTerm (101/100) ν x)) :
    ∀ᶠ x : ℕ in atTop, ∑' j, pairTerm (101/100) ν x j ≤
      (41/5)*b*(log (2+x:ℝ))^((101/100:ℝ)-1)*(x:ℝ)^(-(1/2):ℝ) := by
  have ht' := ht.eventually_le_const (show b < 101/100*b by linarith)
  obtain ⟨M,hM⟩ := eventually_atTop.mp ht'
  have hlog : Tendsto (fun x:ℕ => log (x:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop M,eventually_ge_atTop 10000000,
    hlog.eventually_ge_atTop 1010] with x hxM hx hxlog
  have xp : 0<x := by omega
  have xp' : 0<(x:ℝ) := by exact_mod_cast xp
  have hlog' := log_le_log xp' (by linarith : (x:ℝ) ≤ 2+x)
  have htail (k : ℕ) (hk : x<k) : ν k ≤ (101/100*b)*(k:ℝ)^(-(3/2):ℝ) := by
    have kp : 0<(k:ℝ) := by exact_mod_cast xp.trans hk
    have hkp : (k:ℝ)*Real.sqrt k = (k:ℝ)^(3/2:ℝ) := by
      rw [show (3/2:ℝ)=1+1/2 by norm_num, rpow_add kp, rpow_one, ← sqrt_eq_rpow]
    have hh := hM k (hxM.trans hk.le)
    rw [hkp,mul_comm] at hh
    rw [rpow_neg kp.le,← div_eq_mul_inv]
    exact (le_div_iff₀ (rpow_pos_of_pos kp _)).2 hh
  have hv := tsum_pairTerm_le (β:=101/100) (η:=1/1000) (by norm_num)
    (by linarith [Real.log_two_gt_d9]) (by positivity : 0≤101/100*b)
    (by norm_num) (by norm_num) xp (by linarith) ν hν htail (hs x)
  have hdx : (10000000:ℝ)≤x := by exact_mod_cast hx
  have hxinv : 2/((x:ℝ)*(1/1000)) ≤ 1/5000 := by
    apply (div_le_iff₀ (by positivity)).2
    linarith
  have hn : 0 ≤ (log (2+x:ℝ))^((101/100:ℝ)-1)*(x:ℝ)^(-(1/2):ℝ) :=
    mul_nonneg (rpow_nonneg (log_nonneg (by linarith)) _) (rpow_nonneg xp'.le _)
  have hcoeff : 2*(101/100*b)*(101/100)*
      (2/(1/2-(1/1000))+2/((x:ℝ)*(1/1000))) ≤ (41/5)*b := by
    have h := mul_le_mul_of_nonneg_left hxinv (by positivity : 0≤2*(101/100*b)*(101/100))
    norm_num at h ⊢
    linarith
  have h := mul_le_mul_of_nonneg_right hcoeff hn
  apply hv.trans
  convert h using 1 <;> ring

end SchroederConcaveDrift

end
end Item38_SchroederDriftCoefficient

section Item38_SchroederBarrierCore

noncomputable section
open scoped Classical ENNReal Topology BigOperators
open Filter

namespace SeparableSource.SchroederChildren

private theorem leaf_hits_zero : ¬ miss SignedBinaryTree.leaf.toPerm 0 := by
  intro hm
  exact hm (0 : Fin 1) (by simp [SignedBinaryTree.toPerm])

private theorem true_fittingTree_exists {n : ℕ} (hn : 0 < n) :
    Nonempty {t : FittingTree true // t.1.1 = n} := by
  by_cases hn2 : 2 ≤ n
  · apply (Nat.card_pos_iff.mp ?_).1
    rw [card_fittingTrees_eq_smallSchroder true hn]
    have hp := SeparableSize.sizeWeight_pos hn2
    unfold SeparableSize.sizeWeight at hp
    have hc : (0 : ℝ) < smallSchroder n :=
      pos_of_mul_pos_left hp (pow_nonneg SeparableSize.radius_bounds.1.le _)
    exact_mod_cast hc
  · have e : n = 1 := by omega
    subst n
    exact ⟨⟨⟨⟨1, .leaf⟩, by simp [Fits, SignedBinaryTree.leftIndecomposable, rootKind]⟩, rfl⟩⟩

private theorem side_tree_hit (d : ℤ) : ∃ t : PackedTree,
    t.2.leftIndecomposable ∧ rootKind t.2 ≠ some true ∧ ¬ miss t.2.toPerm d := by
  by_cases hz : d = 0
  · subst d
    exact ⟨⟨1, .leaf⟩, trivial, by simp [rootKind], leaf_hits_zero⟩
  have hpos : 0 < d.natAbs := Int.natAbs_pos.mpr hz
  obtain ⟨⟨⟨⟨n, tree⟩, hf⟩, he⟩⟩ := true_fittingTree_exists hpos
  change n = d.natAbs at he
  subst n
  have ht := ((show Fits true ⟨d.natAbs, tree⟩ from hf).1)
  have hl : ¬ SkewCut SignedBinaryTree.leaf.toPerm := by
    simp [skewCut_iff_rootKind, rootKind]
  have htree : ¬ SkewCut tree.toPerm := by
    rw [skewCut_iff_rootKind]
    rcases (show Fits true ⟨d.natAbs, tree⟩ from hf).2 with h | h <;> simp [h]
  by_cases hd : 0 ≤ d
  · refine ⟨⟨_, .skew .leaf tree⟩, ⟨hl, trivial, ht⟩, by simp [rootKind], ?_⟩
    intro hm
    have hm' := (miss_skewSum_iff SignedBinaryTree.leaf.toPerm tree.toPerm d).1 hm
    have hzero : d - (d.natAbs : ℤ) = 0 := by rw [Int.natCast_natAbs, abs_of_nonneg hd, sub_self]
    exact leaf_hits_zero (hzero ▸ hm'.1)
  · refine ⟨⟨_, .skew tree .leaf⟩, ⟨htree, ht, trivial⟩, by simp [rootKind], ?_⟩
    intro hm
    have hm' := (miss_skewSum_iff tree.toPerm SignedBinaryTree.leaf.toPerm d).1 hm
    have hzero : d + (d.natAbs : ℤ) = 0 := by
      rw [Int.natCast_natAbs, abs_of_neg (lt_of_not_ge hd), add_neg_cancel]
    exact leaf_hits_zero (hzero ▸ hm'.2)

theorem directFactor_lt_one (x : ℤ) : directFactor true x < 1 := by
  obtain ⟨t, ht, hsign, hhit⟩ := side_tree_hit x
  let r : RootRecord true :=
    { before := [t]
      after := []
      hasSide := Or.inl (by simp)
      alternating := by
        intro v hv
        have e : v = t := by simpa using hv
        subst v
        exact ⟨ht, hsign⟩ }
  let f (v : RootRecord true) := if true = true → v.directSideMiss x then
    criticalWeight v.sideSize else 0
  let g (v : RootRecord true) := criticalWeight v.sideSize
  have hg : HasSum g 1 := by
    have he : (∑' v, g v) = 1 := rootRecord_weight_normalized true
    rw [← he]
    exact summable.hasSum
  have hfg : ∀ v, f v ≤ g v := fun v => by unfold f g; split_ifs <;> simp
  have hfr : f r < g r := by
    have hr : ¬ r.directSideMiss x := by
      intro hm
      exact hhit (hm t (by simp [r]))
    have hR : 0 < ofReal criticalRadius := ENNReal.ofReal_pos.mpr SeparableSize.radius_bounds.1
    have hp : 0 < (ofReal criticalRadius) ^ r.sideSize :=
      pos_iff_ne_zero.mpr (pow_ne_zero _ hR.ne')
    simpa [f, g, hr, criticalWeight] using hp
  have hfinite := ne_top_of_le_ne_top one_ne_top (directFactor_le_one
    (rootRecord_weight_normalized true) true x)
  exact ENNReal.hasSum_lt hfg hfr hfinite summable.hasSum hg

private theorem skewAverage_add_const (w : ℤ → ℝ≥0∞) (c : ℝ≥0∞) (x : ℤ) :
    skewAverage (fun y => w y + c) x = skewAverage w x + c := by
  have hroot : (∑' r : RootRecord false, criticalWeight r.sideSize) = 1 :=
    rootRecord_weight_normalized false
  simp_rw [skewAverage, mul_add, tsum_add, ENNReal.tsum_mul_right, hroot, one_mul]

private theorem item38_SchroederBarrierCore_logWeight_zero_nonneg (β : ℝ) (x : ℤ) : 0 ≤ logWeight β 0 x := by
  unfold logWeight
  rw [add_zero]
  exact rpow_nonneg (log_nonneg (by linarith [cast_nonneg (α := ℝ) x.natAbs])) _

theorem pad_logBarrier_on_finite_core {β : ℝ} (hβ : 0 ≤ β) (core : Finset ℤ)
    (hExterior : ∀ x ∉ core,
      directFactor true x * skewAverage (logBarrier β 0) x ≤ logBarrier β 0 x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x,
      directFactor true x * skewAverage (logBarrier β C) x ≤ logBarrier β C x := by
  let a (x : ℤ) := (directFactor true x).toReal
  let P (x : ℤ) := (skewAverage (logBarrier β 0) x).toReal
  let φ (x : ℤ) := logWeight β 0 x
  have haFin (x : ℤ) : directFactor true x ≠ ∞ :=
    ne_top_of_le_ne_top one_ne_top (directFactor_lt_one x).le
  have ha (x : ℤ) : a x < 1 := by
    change (directFactor true x).toReal < 1
    rw [← toReal_one]
    exact (ENNReal.toReal_lt_toReal (haFin x) one_ne_top).2 (directFactor_lt_one x)
  let cost (x : ℤ) := max 0 ((a x * P x - φ x) / (1 - a x))
  let C := ∑ x ∈ core, cost x
  have hCost (x : ℤ) : 0 ≤ cost x := le_max_left _ _
  have hC : 0 ≤ C := Finset.sum_nonneg fun x _ => hCost x
  have hShift : logBarrier β C = fun y => logBarrier β 0 y + ofReal C := by
    funext y
    change ofReal (logWeight β C y) = ofReal (logWeight β 0 y) + ofReal C
    rw [← ofReal_add (item38_SchroederBarrierCore_logWeight_zero_nonneg β y) hC]
    simp [logWeight]
  refine ⟨C, hC, fun x => ?_⟩
  have hgap : a x * P x - φ x ≤ C * (1 - a x) := by
    by_cases hx : x ∈ core
    · have hs : cost x ≤ C := Finset.single_le_sum (fun y _ => hCost y) hx
      exact (div_le_iff₀ (sub_pos.mpr (ha x))).1 ((le_max_right _ _).trans hs)
    · have he := toReal_mono ofReal_ne_top (hExterior x hx)
      change (directFactor true x * skewAverage (logBarrier β 0) x).toReal ≤
        (ofReal (logWeight β 0 x)).toReal at he
      rw [toReal_mul, toReal_ofReal (item38_SchroederBarrierCore_logWeight_zero_nonneg β x)] at he
      exact (sub_nonpos.mpr he).trans (mul_nonneg hC (sub_nonneg.mpr (ha x).le))
  have hP := skew_logBarrier_moment_ne_top_at hβ (by norm_num : (0 : ℝ) ≤ 0) x
  have hPC := skew_logBarrier_moment_ne_top_at hβ hC x
  have hLeft : (skewAverage (logBarrier β C) x).toReal = P x + C := by
    rw [hShift, skewAverage_add_const, toReal_add hP ofReal_ne_top,
      toReal_ofReal hC]
  have hRight : (ofReal (logWeight β C x)).toReal = φ x + C := by
    change (logBarrier β C x).toReal = φ x + C
    rw [congrFun hShift x]
    change (ofReal (logWeight β 0 x) + ofReal C).toReal = φ x + C
    rw [toReal_add ofReal_ne_top ofReal_ne_top,
      toReal_ofReal hC, toReal_ofReal (item38_SchroederBarrierCore_logWeight_zero_nonneg β x)]
  apply (ENNReal.toReal_le_toReal (mul_ne_top (haFin x) hPC) ofReal_ne_top).1
  rw [toReal_mul, hLeft, hRight]
  change a x * (P x + C) ≤ φ x + C
  nlinarith only [hgap]

theorem excludes_cowan_of_exterior_logBarrier {β : ℝ} (hβ : 1 < β) (core : Finset ℤ)
    (hExterior : ∀ x ∉ core,
      directFactor true x * skewAverage (logBarrier β 0) x ≤ logBarrier β 0 x) :
    Tendsto (fun n : ℕ => log n * q n 0) atTop (𝓝 0) ∧
      ¬ PositiveLogLaw ∧ ¬ ExactLogLaw := by
  obtain ⟨C, hC, hGlobal⟩ := pad_logBarrier_on_finite_core (by linarith) core hExterior
  exact excludes_cowan_of_actual_logBarrier hβ hC hGlobal

end SeparableSource.SchroederChildren

end
end Item38_SchroederBarrierCore

section Item38_SchroederOccupationCriterion

noncomputable section
open Filter Topology
open scoped ENNReal
namespace SeparableSource.SchroederChildren
open SchroederConcaveDrift

theorem skew_tail_pos : 0 < SchroederSkewTail.skewTailCoefficient := by
  have h := SeparableSize.radius_bounds
  unfold SchroederSkewTail.skewTailCoefficient SeparableSize.singularCoefficient
  have hd : 0 < 1-SeparableSize.radius^2 := by
    nlinarith [mul_pos (show 0<1-SeparableSize.radius by linarith [h.2])
      (show 0<1+SeparableSize.radius by linarith [h.1])]
  positivity

private theorem pair_eq (β : ℝ) (x j : ℕ) :
    pairTerm β (fun k : ℕ => actualSkewMass (k:ℤ)) x j = pairedLogTerm β x j := by
  simp only [pairTerm, pairedLogTerm, cast_add, cast_one]

theorem actual_drift_eventual :
    ∀ᶠ r : ℕ in atTop, ∀ x : ℤ, x.natAbs = r →
      (skewAverage (logBarrier (101/100) 0) x).toReal - logWeight (101/100) 0 x ≤
      (41/5)*SchroederSkewTail.skewTailCoefficient*
        (log (2+r:ℝ))^((101/100:ℝ)-1)*(r:ℝ)^(-(1/2):ℝ) := by
  have hs (x : ℕ) : Summable (pairTerm (101/100) (fun k : ℕ => actualSkewMass (k:ℤ)) x) := by
    simpa only [funext (pair_eq (101/100) x)] using pairedLogTerm_summable (101/100) (by norm_num) x
  have he := eventually_drift_coefficient skew_tail_pos _ (fun k => actualSkewMass_nonneg k)
    actualSkewStep_scale_tendsto hs
  filter_upwards [he] with r hr
  rintro x rfl
  rw [skewAverage_log_drift_eq_paired_int (101/100) (by norm_num)]
  simpa only [funext (pair_eq (101/100) x.natAbs)] using hr

theorem excludes_cowan_of_killing_lower
    (hkill : ∀ᶠ r : ℕ in atTop, ∀ x : ℤ, x.natAbs = r →
      (41/5)*SchroederSkewTail.skewTailCoefficient ≤
        Real.sqrt r*log (2+r:ℝ)*(1-(directFactor true x).toReal)) :
    Tendsto (fun n : ℕ => log n * q n 0) atTop (𝓝 0) ∧
      ¬ PositiveLogLaw ∧ ¬ ExactLogLaw := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp (actual_drift_eventual.and hkill)
  let core : Finset ℤ := Finset.Icc (-(M:ℤ)-1) ((M:ℤ)+1)
  apply excludes_cowan_of_exterior_logBarrier (β:=101/100) (by norm_num) core
  intro x hx
  have hMx : M < x.natAbs := by
    simp only [core,mem_Icc] at hx
    omega
  let r := x.natAbs
  have rp : 0<(r:ℝ) := by exact_mod_cast (show 0<r by omega)
  have h := hM r hMx.le
  have hd := h.1 x rfl
  have hk := h.2 x rfl
  let L := log (2+r:ℝ)
  have Lp : 0<L := log_pos (by linarith)
  have wp : 0≤logWeight (101/100) 0 x := by
    change 0≤L^(101/100:ℝ)+0
    positivity
  have he : L^((101/100:ℝ)-1)*L=L^(101/100:ℝ) := by
    rw [← Real.rpow_add_one Lp.ne']; norm_num
  have hs : Real.sqrt (r:ℝ)*(r:ℝ)^(-(1/2):ℝ)=1 := by
    rw [sqrt_eq_rpow, rpow_neg rp.le, mul_inv_cancel₀ (rpow_pos_of_pos rp _).ne']
  have hb := mul_le_mul_of_nonneg_right hk (show 0≤L^((101/100:ℝ)-1)*(r:ℝ)^(-(1/2):ℝ) by positivity)
  have hbound : (skewAverage (logBarrier (101/100) 0) x).toReal - logWeight (101/100) 0 x ≤
      (1-(directFactor true x).toReal)*logWeight (101/100) 0 x := by
    apply hd.trans
    change _ ≤ (1-(directFactor true x).toReal)*(L^(101/100:ℝ)+0)
    calc
      _ = ((41/5)*SchroederSkewTail.skewTailCoefficient)*(L^((101/100:ℝ)-1)*(r:ℝ)^(-(1/2):ℝ)) := by ring
      _ ≤ _ := hb
      _ = _ := by
        change Real.sqrt (r:ℝ)*L*(1-_)*(L^((101/100:ℝ)-1)*(r:ℝ)^(-(1/2):ℝ))=_
        rw [show Real.sqrt (r:ℝ)*L*(1-(directFactor true x).toReal)*(L^((101/100:ℝ)-1)*(r:ℝ)^(-(1/2):ℝ)) =
          (1-(directFactor true x).toReal)*(L^((101/100:ℝ)-1)*L)*(Real.sqrt (r:ℝ)*(r:ℝ)^(-(1/2):ℝ)) by ring,he,hs]
        ring
  have ha := directFactor_le_one (rootRecord_weight_normalized true) true x
  have haf := ne_top_of_le_ne_top one_ne_top ha
  have ha' : (directFactor true x).toReal ≤ 1 := by simpa using toReal_mono one_ne_top ha
  have hP := skew_logBarrier_moment_ne_top_at (by norm_num : 0≤(101/100:ℝ)) (by norm_num : 0≤(0:ℝ)) x
  apply (ENNReal.toReal_le_toReal (mul_ne_top haf hP) ofReal_ne_top).1
  rw [toReal_mul,toReal_ofReal wp]
  by_cases hp : (skewAverage (logBarrier (101/100) 0) x).toReal ≤ logWeight (101/100) 0 x
  · exact (mul_le_mul_of_nonneg_right ha' toReal_nonneg).trans (by simpa only [one_mul] using hp)
  · nlinarith only [hbound,mul_nonneg (sub_nonneg.mpr ha') (sub_nonneg.mpr (not_le.mp hp).le)]

end SeparableSource.SchroederChildren

end
end Item38_SchroederOccupationCriterion

section Item38_SchroederKillingFromOccupation

noncomputable section
open Filter
open scoped BigOperators Classical ENNReal Topology

namespace SeparableSource.SchroederChildren
open SchroederAtoms

private def missWeight (x : ℤ) (t : FittingTree false) : ℝ≥0∞ :=
  if miss t.1.2.toPerm x then criticalWeight t.1.1 else 0

private def hitWeight (x : ℤ) (t : FittingTree false) : ℝ≥0∞ :=
  if miss t.1.2.toPerm x then 0 else criticalWeight t.1.1

private def missMass (x : ℤ) : ℝ≥0∞ := ∑' t : FittingTree false, missWeight x t

private def hitMass (x : ℤ) : ℝ≥0∞ := ∑' t : FittingTree false, hitWeight x t

private theorem item38_SchroederKillingFromOccupation_mass_pos : 0 < criticalMass := by
  unfold criticalMass
  nlinarith [sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), sqrt_nonneg 2]

private theorem mass_lt_one : criticalMass < 1 := by
  unfold criticalMass
  have := sqrt_pos.2 (show (0 : ℝ) < 2 by norm_num)
  linarith

private theorem forest_missWeight (x : ℤ) (l : List (FittingTree false)) :
    (l.map (missWeight x)).prod =
      if ∀ t ∈ l, miss t.1.2.toPerm x then criticalWeight (l.map (fun t => t.1.1)).sum else 0 := by
  induction l with
  | nil => simp [criticalWeight]
  | cons t l ih =>
    simp only [List.map_cons, List.prod_cons, ih, List.forall_mem_cons, List.sum_cons, criticalWeight_add]
    by_cases ht : miss t.1.2.toPerm x
    · simp only [missWeight, ht, true_and, if_true]
      split_ifs <;> simp
    · simp [missWeight, ht]

private theorem directSideMiss_pairs (x : ℤ) (p : NonemptyListPair (FittingTree false)) :
    ((rootRecordPairsEquiv true).symm p).directSideMiss x ↔
      (∀ t ∈ p.1.1, miss t.1.2.toPerm x) ∧ ∀ t ∈ p.1.2, miss t.1.2.toPerm x := by
  change (∀ a ∈ (p.1.1.map val) ++ (p.1.2.map val), miss a.2.toPerm x) ↔ _
  rw [← List.map_append]
  simp only [List.forall_mem_map, List.forall_mem_append]

private theorem directFactor_add_one (x : ℤ) :
    1 + directFactor true x = ((1 - missMass x)⁻¹) ^ 2 := by
  unfold directFactor
  simp only [forall_const]
  rw [← (rootRecordPairsEquiv true).symm.tsum_eq]
  have hterm (p : NonemptyListPair (FittingTree false)) :
      (if ((rootRecordPairsEquiv true).symm p).directSideMiss x then
        criticalWeight ((rootRecordPairsEquiv true).symm p).sideSize else 0) =
          (p.1.1.map (missWeight x)).prod * (p.1.2.map (missWeight x)).prod := by
    rw [directSideMiss_pairs, forest_missWeight, forest_missWeight,
      rootRecordPairsEquiv_symm_sideSize, criticalWeight_add]
    by_cases h₁ : ∀ t ∈ p.1.1, miss t.1.2.toPerm x
    · by_cases h₂ : ∀ t ∈ p.1.2, miss t.1.2.toPerm x
      · rw [if_pos ⟨h₁, h₂⟩, if_pos h₁, if_pos h₂]
        rfl
      · rw [if_neg (fun h => h₂ h.2), if_pos h₁, if_neg h₂, mul_zero]
    · rw [if_neg (fun h => h₁ h.1), if_neg h₁, zero_mul]
  simp_rw [hterm]
  exact tsum_nonempty_list_pairs_add_one (missWeight x)

private theorem miss_add_hit_mass (x : ℤ) : missMass x + hitMass x = ofReal criticalMass := by
  unfold missMass hitMass
  rw [← tsum_add]
  have h (t : FittingTree false) : missWeight x t + hitWeight x t = criticalWeight t.1.1 := by
    unfold missWeight hitWeight
    split_ifs <;> simp
  simp_rw [h]
  exact tsum_fittingTree_weight false

private theorem missMass_le (x : ℤ) : missMass x ≤ ofReal criticalMass :=
  (le_self_add (b := hitMass x)).trans_eq (miss_add_hit_mass x)

private theorem hitMass_le (x : ℤ) : hitMass x ≤ ofReal criticalMass :=
  (le_add_self (b := missMass x)).trans_eq (miss_add_hit_mass x)

private theorem occupation_eq_hitMass (x : ℤ) :
    boltzmannOccupation false x = (hitMass x).toReal / criticalMass := by
  rw [hitMass, tsum_toReal_eq (fun t => by unfold hitWeight; split_ifs <;> simp [criticalWeight]),
    boltzmannOccupation, ← tsum_div_const]
  apply tsum_congr
  intro t
  have hr : 0 ≤ criticalRadius := SeparableSize.radius_bounds.1.le
  unfold hitWeight
  by_cases ht : miss t.1.2.toPerm x <;>
    simp [ht, criticalWeight, boltzmannTreeWeight, toReal_ofReal hr]
  rfl

private theorem missMass_toReal (x : ℤ) :
    (missMass x).toReal = criticalMass * (1 - boltzmannOccupation false x) := by
  have hm := ne_top_of_le_ne_top ofReal_ne_top (missMass_le x)
  have hh := ne_top_of_le_ne_top ofReal_ne_top (hitMass_le x)
  have he := congrArg toReal (miss_add_hit_mass x)
  rw [toReal_add hm hh, toReal_ofReal item38_SchroederKillingFromOccupation_mass_pos.le] at he
  rw [occupation_eq_hitMass]
  field_simp [item38_SchroederKillingFromOccupation_mass_pos.ne']
  linarith

def killingFromOccupation (u : ℝ) : ℝ :=
  2 - ((1 - criticalMass + criticalMass * u)⁻¹) ^ 2

theorem direct_killing_eq (x : ℤ) :
    1 - (directFactor true x).toReal = killingFromOccupation (boltzmannOccupation false x) := by
  have hm : missMass x ≤ 1 := (missMass_le x).trans (ENNReal.ofReal_le_one.mpr mass_lt_one.le)
  have hd : directFactor true x ≠ ∞ :=
    ne_top_of_le_ne_top one_ne_top (directFactor_le_one (rootRecord_weight_normalized true) true x)
  have he := congrArg toReal (directFactor_add_one x)
  rw [toReal_add one_ne_top hd, toReal_one,
    toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_sub_of_le hm one_ne_top,
    toReal_one, missMass_toReal] at he
  unfold killingFromOccupation
  rw [show 1 - criticalMass + criticalMass * boltzmannOccupation false x =
    1 - criticalMass * (1 - boltzmannOccupation false x) by ring]
  linarith

theorem killingFromOccupation_deriv :
    HasDerivAt killingFromOccupation (2 * criticalMass / (1 - criticalMass) ^ 3) 0 := by
  have hu : HasDerivAt (fun u : ℝ => 1 - criticalMass + criticalMass * u) criticalMass 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_mul criticalMass).const_add (1 - criticalMass))
  have hn : 1 - criticalMass ≠ 0 := (sub_pos.mpr mass_lt_one).ne'
  have h := ((hu.inv (by simpa using hn)).pow 2).const_sub (2 : ℝ)
  refine h.congr_deriv ?_
  simp only [Pi.inv_apply, mul_zero, add_zero, cast_ofNat, Nat.reduceSub, pow_one]
  field_simp [hn]

theorem killingFromOccupation_zero : killingFromOccupation 0 = 0 := by
  have h : (1 - criticalMass) ^ 2 = 1 / 2 := by
    unfold criticalMass
    nlinarith [sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  rw [killingFromOccupation, mul_zero, add_zero, inv_pow, h]
  norm_num

theorem killingFromOccupation_eventually_ge_linear {b : ℝ}
    (hb : b < 2 * criticalMass / (1 - criticalMass) ^ 3) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, b * u ≤ killingFromOccupation u := by
  have h := killingFromOccupation_deriv.tendsto_slope_zero_right
  filter_upwards [h.eventually_const_le hb, self_mem_nhdsWithin] with u hu hu₀
  change 0 < u at hu₀
  have hu' : b ≤ killingFromOccupation u / u := by
    simpa only [smul_eq_mul, killingFromOccupation_zero, sub_zero, zero_add, div_eq_mul_inv, mul_comm] using hu
  exact (le_div_iff₀ hu₀).1 hu'

theorem killingFromOccupation_mono_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    killingFromOccupation a ≤ killingFromOccupation b := by
  have hd : 0 < 1 - criticalMass + criticalMass * a :=
    add_pos_of_pos_of_nonneg (sub_pos.mpr mass_lt_one) (mul_nonneg item38_SchroederKillingFromOccupation_mass_pos.le ha)
  have hden : 1 - criticalMass + criticalMass * a ≤ 1 - criticalMass + criticalMass * b := by
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hab item38_SchroederKillingFromOccupation_mass_pos.le)
  have hinv := inv_anti₀ hd hden
  unfold killingFromOccupation
  exact sub_le_sub_left (pow_le_pow_left₀ (inv_nonneg.mpr (hd.le.trans hden)) hinv 2) _

end SeparableSource.SchroederChildren

end
end Item38_SchroederKillingFromOccupation

section Item38_SchroederFourMomentCriterion

noncomputable section
open Filter Topology
namespace SeparableSource.SchroederChildren

def diagonalScale (n : ℕ) : ℝ := Real.sqrt n * log (2+n:ℝ)
def killingSlope : ℝ := 2*SchroederAtoms.criticalMass/(1-SchroederAtoms.criticalMass)^3
def occupationMomentConstant : ℝ := 4*Real.pi*SchroederSkewTail.skewTailCoefficient/killingSlope

private theorem killingSlope_pos : 0<killingSlope := by
  have h₁ : 0<SchroederAtoms.criticalMass := by
    unfold SchroederAtoms.criticalMass
    nlinarith [sq_sqrt (by norm_num : 0≤(2:ℝ)), sqrt_nonneg 2]
  have h₂ : 0<1-SchroederAtoms.criticalMass := by
    unfold SchroederAtoms.criticalMass
    linarith [sqrt_pos.2 (by norm_num : 0<(2:ℝ))]
  unfold killingSlope
  positivity

private theorem diagonalScale_tendsto : Tendsto diagonalScale atTop atTop := by
  apply (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).atTop_mul_atTop₀
  apply Real.tendsto_log_atTop.comp
  exact tendsto_atTop_mono (fun n : ℕ => by change (n:ℝ)≤2+n; linarith) tendsto_natCast_atTop_atTop

theorem occupation_moments_imply_killing (x : ℕ → ℤ) (scale : ℕ → ℝ)
    (hsum : ∀ n r : ℕ, 1 ≤ r → r ≤ 4 → Summable (weightedPointPower (s:=false) (x n) (scale n) r))
    (hm : ∀ r : ℕ, 1≤r → r≤4 → Tendsto
      (fun n => diagonalScale n * boltzmannPointMoment false (x n) (scale n) r) atTop
      (𝓝 ((r.factorial:ℝ)*occupationMomentConstant))) :
    ∀ᶠ n : ℕ in atTop, (41/5)*SchroederSkewTail.skewTailCoefficient ≤
      diagonalScale n*(1-(directFactor true (x n)).toReal) := by
  let C := occupationMomentConstant
  let K := (33/50)*C
  let d := (999/1000)*killingSlope
  have hc : 0<C := div_pos (by positivity [skew_tail_pos]) killingSlope_pos
  have hk : 0<K := mul_pos (by norm_num) hc
  have hd : 0<d := mul_pos (by norm_num) killingSlope_pos
  have hocc := boltzmannOccupation_eventually_ge_two_thirds false x scale diagonalScale
    (fun n => mul_nonneg (sqrt_nonneg _) (log_nonneg (by linarith [cast_nonneg (α:=ℝ) n]))) (C:=C)
    hsum (show K < (2/3)*C by dsimp [K]; linarith) hm
  have htest : Tendsto (fun n => K/diagonalScale n) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa only [div_eq_mul_inv,mul_zero, comp_apply] using
        (tendsto_inv_atTop_zero.comp diagonalScale_tendsto).const_mul K
    · filter_upwards [diagonalScale_tendsto.eventually_gt_atTop 0] with n hn
      exact div_pos hk hn
  have hsmall := htest.eventually (killingFromOccupation_eventually_ge_linear
    (show d < killingSlope by dsimp [d]; linarith [killingSlope_pos]))
  have hconst : (41/5)*SchroederSkewTail.skewTailCoefficient ≤ d*K := by
    dsimp [d,K,C,occupationMomentConstant]
    field_simp [killingSlope_pos.ne']
    nlinarith only [mul_pos skew_tail_pos (sub_pos.mpr Real.pi_gt_d2),skew_tail_pos]
  filter_upwards [hocc,hsmall,diagonalScale_tendsto.eventually_gt_atTop 0] with n h₁ h₂ hn
  have h₃ := killingFromOccupation_mono_of_nonneg (div_nonneg hk.le hn.le)
    ((div_le_iff₀ hn).2 (by linarith only [h₁] : K ≤ boltzmannOccupation false (x n)*diagonalScale n))
  rw [direct_killing_eq]
  apply hconst.trans
  have hle := mul_le_mul_of_nonneg_left (h₂.trans h₃) hn.le
  convert hle using 1
  field_simp

def signedDistance (positive : Bool) (n : ℕ) : ℤ := if positive then n else -(n:ℤ)

theorem excludes_cowan_of_four_moments
    (scale : Bool → ℕ → ℝ)
    (hsum : ∀ s n r, 1 ≤ r → r ≤ 4 →
      Summable (weightedPointPower (s:=false) (signedDistance s n) (scale s n) r))
    (hm : ∀ s r, 1≤r → r≤4 → Tendsto (fun n =>
      diagonalScale n * boltzmannPointMoment false (signedDistance s n) (scale s n) r) atTop
      (𝓝 ((r.factorial:ℝ)*occupationMomentConstant))) :
    Tendsto (fun n : ℕ => log n * q n 0) atTop (𝓝 0) ∧
      ¬ PositiveLogLaw ∧ ¬ ExactLogLaw := by
  have bound (s : Bool) := occupation_moments_imply_killing (signedDistance s) (scale s) (hsum s) (hm s)
  apply excludes_cowan_of_killing_lower
  filter_upwards [bound true,bound false] with n hp hm'
  intro x hx
  cases x with
  | ofNat m =>
    have he : m=n := hx
    subst n
    exact hp
  | negSucc m =>
    have he : m+1=n := hx
    subst n
    exact hm'

end SeparableSource.SchroederChildren

end
end Item38_SchroederFourMomentCriterion

section Item38_SchroederMomentScaling

noncomputable section
open Filter Topology
namespace SeparableSource.SchroederChildren

theorem weightedPointPower_rescale {s : Bool} (x : ℤ) (z : ℝ) (r : ℕ) (t : FittingTree s) :
    weightedPointPower x z r t = weightedPointPower x 1 r t/z^r := by
  unfold weightedPointPower normalizedPointCount
  rw [div_pow,div_one,mul_div_assoc]

theorem pointMoment_rescale (s : Bool) (x : ℤ) (z : ℝ) (r : ℕ) :
    boltzmannPointMoment s x z r = boltzmannPointMoment s x 1 r/z^r := by
  unfold boltzmannPointMoment
  simp only [weightedPointPower_rescale (s:=s) x z r, tsum_div_const]

theorem excludes_cowan_of_raw_moments (B : ℝ) (hB : 0<B)
    (hsum : ∀ s n r, 1≤r → r≤4 →
      Summable (weightedPointPower (s:=false) (signedDistance s n) 1 r))
    (hm : ∀ s r, 1≤r → r≤4 → Tendsto (fun n : ℕ =>
      Real.sqrt n * boltzmannPointMoment false (signedDistance s n) 1 r /
        (log (2+n:ℝ))^(r-1)) atTop
      (𝓝 ((r.factorial:ℝ)*occupationMomentConstant*B^r))) :
    Tendsto (fun n : ℕ => log n * q n 0) atTop (𝓝 0) ∧
      ¬ PositiveLogLaw ∧ ¬ ExactLogLaw := by
  let scale (n : ℕ) := B * log (2+n:ℝ)
  apply excludes_cowan_of_four_moments (fun _ n => scale n)
  · intro s n r hr hr'
    exact ((hsum s n r hr hr').div_const (scale n ^ r)).congr
      (fun t => (weightedPointPower_rescale (signedDistance s n) (scale n) r t).symm)
  · intro s r hr hr'
    have H := (hm s r hr hr').div_const (B^r)
    rw [mul_div_cancel_right₀ _ (pow_ne_zero _ hB.ne')] at H
    refine H.congr (fun n => ?_)
    unfold diagonalScale scale
    rw [pointMoment_rescale false (signedDistance s n) (B * log (2+n:ℝ)) r]
    have Lp : 0<log (2+n:ℝ) := log_pos (by linarith [cast_nonneg (α:=ℝ) n])
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r≠0 by omega)
    simp only [Nat.succ_sub_one,mul_pow,pow_succ]
    field_simp

end SeparableSource.SchroederChildren

end
end Item38_SchroederMomentScaling

section Item38_SchroederMomentConvolution

noncomputable section
open Filter
open scoped ENNReal Topology

namespace SeparableSource.SchroederChildren

theorem meanPointPower_one (s : Bool) (x : ℤ) :
    meanToll (pointPowerToll 1) s x = boltzmannPointMass s x := by
  simp [meanToll, pointPowerToll, boltzmannPointMass]

private theorem green_nonneg (x : ℤ) : 0 ≤ actualSkewGreen x :=
  tsum_nonneg fun _ => toReal_nonneg

private theorem positiveTimeGreen_ne_top (x : ℤ) : positiveTimeGreenMass x ≠ ∞ := by
  apply ne_top_of_le_ne_top (b := ofReal (actualSkewGreen x)) ofReal_ne_top
  rw [← zeroStep_add_positiveTimeGreen]
  exact le_add_self

private theorem positiveTimeGreen_of_ne_zero (x : ℤ) (hx : x ≠ 0) :
    positiveTimeGreenMass x = ofReal (actualSkewGreen x) := by
  simpa [offsetWeight, Ne.symm hx] using zeroStep_add_positiveTimeGreen x

def rootGreen (s : Bool) (x : ℤ) : ℝ :=
  if s then actualSkewGreen x else (positiveTimeGreenMass x).toReal

private theorem rootGreen_nonneg (s : Bool) (x : ℤ) : 0 ≤ rootGreen s x := by
  cases s <;> simp [rootGreen, green_nonneg, toReal_nonneg]

private theorem ofReal_rootGreen (s : Bool) (x : ℤ) : ofReal (rootGreen s x) =
    if s then ofReal (actualSkewGreen x) else positiveTimeGreenMass x := by
  cases s <;> simp [rootGreen, ofReal_toReal, positiveTimeGreen_ne_top]

private theorem rootGreen_of_ne_zero (s : Bool) (x : ℤ) (hx : x ≠ 0) :
    rootGreen s x = actualSkewGreen x := by
  cases s <;> simp [rootGreen, positiveTimeGreen_of_ne_zero x hx, green_nonneg]

private theorem rootGreen_even (s : Bool) (hG : ∀ x, actualSkewGreen (-x) = actualSkewGreen x) :
    ∀ x, rootGreen s (-x) = rootGreen s x := by
  intro x
  by_cases hx : x = 0
  · simp [hx]
  · rw [rootGreen_of_ne_zero s (-x) (neg_ne_zero.mpr hx), rootGreen_of_ne_zero s x hx, hG]

private theorem rootGreen_equivalent (s : Bool) {γ : ℝ}
    (hγ : Tendsto (fun n : ℕ => Real.sqrt n * actualSkewGreen n) atTop (𝓝 γ)) :
    Tendsto (fun n : ℕ => Real.sqrt n * rootGreen s n) atTop (𝓝 γ) := by
  refine hγ.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  rw [rootGreen_of_ne_zero s _ (by exact_mod_cast (Nat.ne_zero_of_lt hn))]

theorem shifted_log_atTop : Tendsto (fun n : ℕ => log (2 + (n : ℝ))) atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_atTop_mono
    (fun n : ℕ => show (n : ℝ) ≤ 2 + (n : ℝ) by linarith) tendsto_natCast_atTop_atTop)

theorem shifted_log_ratio (p : ℕ) :
    Tendsto (fun n : ℕ => (log (2 + (n : ℝ)) / log n) ^ p) atTop (𝓝 1) := by
  have hl : Tendsto (fun n : ℕ => log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsub : Tendsto (fun n : ℕ => log (2 + (n : ℝ)) - log n) atTop (𝓝 0) := by
    simpa only [comp_def, add_comm] using
      (Real.tendsto_log_comp_add_sub_log 2).comp tendsto_natCast_atTop_atTop
  have hBase : Tendsto (fun n : ℕ => log (2 + (n : ℝ)) / log n) atTop (𝓝 1) := by
    have hConst : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have hh := hConst.add (hsub.mul (tendsto_inv_atTop_zero.comp hl))
    rw [mul_zero, add_zero] at hh
    refine hh.congr' ?_
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hlog : 0 < log (n : ℝ) := log_pos (by linarith)
    change 1 + (log (2 + (n : ℝ)) - log (n : ℝ)) * (log (n : ℝ))⁻¹ =
      log (2 + (n : ℝ)) / log (n : ℝ)
    field_simp [hlog.ne']
    ring
  simpa only [one_pow] using hBase.pow p

private theorem shifted_source_equivalent (D : ℤ → ℝ) (p : ℕ) {c : ℝ}
    (hD : Tendsto (fun n : ℕ => (n : ℝ) * D n / log (2 + (n : ℝ)) ^ p) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => D n / SchroederLogSums.term p n) atTop (𝓝 c) := by
  have hh := hD.mul (shifted_log_ratio p)
  rw [mul_one] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hl : 0 < log (n : ℝ) := log_pos (by linarith)
  have hs : 0 < log (2 + (n : ℝ)) := log_pos (by linarith)
  unfold SchroederLogSums.term
  rw [div_pow]
  field_simp [hn0.ne', hl.ne', hs.ne']

private theorem shifted_convolution_limit (G D : ℤ → ℝ) (p : ℕ) (γ c : ℝ)
    (hGEven : ∀ x, G (-x) = G x) (hDEven : ∀ x, D (-x) = D x) (hDNonneg : ∀ x, 0 ≤ D x)
    (hG : Tendsto (fun n : ℕ => Real.sqrt n * G n) atTop (𝓝 γ))
    (hD : Tendsto (fun n : ℕ => (n : ℝ) * D n / log (2 + (n : ℝ)) ^ p) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => Real.sqrt n * (∑' e : ℤ, G ((n : ℤ) - e) * D e) /
      log (2 + (n : ℝ)) ^ (p + 1)) atTop (𝓝 (2 * γ * c / (p + 1 : ℝ))) := by
  have hm := SchroederConvolution.normalized_critical_convolution G D p γ c hGEven hDEven
    hDNonneg hG (shifted_source_equivalent D p hD)
  have hh := hm.div (shifted_log_ratio (p + 1)) one_ne_zero
  rw [div_one] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hl : 0 < log (n : ℝ) := log_pos (by linarith)
  have hs : 0 < log (2 + (n : ℝ)) := log_pos (by linarith)
  change (Real.sqrt n / log (n : ℝ) ^ (p + 1) * (∑' e : ℤ, G ((n : ℤ) - e) * D e)) /
    (log (2 + (n : ℝ)) / log (n : ℝ)) ^ (p + 1) = _
  rw [div_pow]
  field_simp [hl.ne', hs.ne']

theorem firstMoment_equivalent (s : Bool) {γ : ℝ}
    (hγ : Tendsto (fun n : ℕ => Real.sqrt n * actualSkewGreen n) atTop (𝓝 γ)) :
    Tendsto (fun n : ℕ => Real.sqrt n * boltzmannPointMoment s n 1 1) atTop
      (𝓝 (2 * pointLeafProbability * γ)) := by
  refine (hγ.const_mul (2 * pointLeafProbability)).congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn0 : (n : ℤ) ≠ 0 := by exact_mod_cast (Nat.ne_zero_of_lt hn)
  cases s
  · rw [boltzmannPointMoment_one_skew, if_neg hn0]
    ring
  · rw [boltzmannPointMoment_one_direct]
    ring

theorem firstMoment_even (hG : ∀ x, actualSkewGreen (-x) = actualSkewGreen x) (s : Bool) (x : ℤ) :
    boltzmannPointMoment s (-x) 1 1 = boltzmannPointMoment s x 1 1 := by
  cases s
  · simp only [boltzmannPointMoment_one_skew, hG, neg_eq_zero]
  · rw [boltzmannPointMoment_one_direct, boltzmannPointMoment_one_direct, hG]

theorem meanPointPower_even_of_real (r : ℕ) (s : Bool)
    (hfinite : ∀ x, meanToll (pointPowerToll r) s x ≠ ∞)
    (heven : ∀ x, boltzmannPointMoment s (-x) 1 r = boltzmannPointMoment s x 1 r) (x : ℤ) :
    meanToll (pointPowerToll r) s (-x) = meanToll (pointPowerToll r) s x := by
  rw [← ofReal_toReal (hfinite (-x)), ← ofReal_toReal (hfinite x),
    meanPointPower_toReal, meanPointPower_toReal, heven]

private theorem firstMoment_lower_order (s : Bool) (p : ℕ) {γ : ℝ}
    (hγ : Tendsto (fun n : ℕ => Real.sqrt n * actualSkewGreen n) atTop (𝓝 γ)) :
    Tendsto (fun n : ℕ => Real.sqrt n * boltzmannPointMoment s n 1 1 /
      log (2 + (n : ℝ)) ^ (p + 1)) atTop (𝓝 0) := by
  have hp : Tendsto (fun n : ℕ => log (2 + (n : ℝ)) ^ (p + 1)) atTop atTop :=
    tendsto_pow_atTop (by omega : p + 1 ≠ 0) |>.comp shifted_log_atTop
  exact (firstMoment_equivalent s hγ).div_atTop hp

theorem rawMoment_step (r p : ℕ) (D : ℤ → ℝ≥0∞) (γ c : ℝ)
    (hDEven : ∀ x, D (-x) = D x) (hDfinite : ∀ x, D x ≠ ∞)
    (hGEven : ∀ x, actualSkewGreen (-x) = actualSkewGreen x)
    (hG : Tendsto (fun n : ℕ => Real.sqrt n * actualSkewGreen n) atTop (𝓝 γ))
    (hD : Tendsto (fun n : ℕ => (n : ℝ) * (D n).toReal / log (2 + (n : ℝ)) ^ p) atTop (𝓝 c))
    (hLaw : ∀ s x, meanToll (pointPowerToll r) s x = boltzmannPointMass s x +
      ∑' y : ℤ, (if s then ofReal (actualSkewGreen (y - x))
        else positiveTimeGreenMass (y - x)) * D y) :
    (∀ s x, meanToll (pointPowerToll r) s x ≠ ∞) ∧
    (∀ s x, Summable (weightedPointPower (s := s) x 1 r)) ∧
    (∀ s x, boltzmannPointMoment s (-x) 1 r = boltzmannPointMoment s x 1 r) ∧
    ∀ s, Tendsto (fun n : ℕ => Real.sqrt n * boltzmannPointMoment s n 1 r /
      log (2 + (n : ℝ)) ^ (p + 1)) atTop (𝓝 (2 * γ * c / (p + 1 : ℝ))) := by
  let F (x : ℤ) := (D x).toReal
  have hFNonneg (x : ℤ) : 0 ≤ F x := toReal_nonneg
  have hFEven (x : ℤ) : F (-x) = F x := congrArg toReal (hDEven x)
  have hS (s : Bool) (x : ℤ) : Summable (fun e : ℤ => rootGreen s (x - e) * F e) :=
    SchroederConvolution.summable_critical_convolution (rootGreen s) F p γ c
      (rootGreen_even s hGEven) hFEven (rootGreen_equivalent s hG)
      (shifted_source_equivalent F p hD) x
  have hConv (s : Bool) (x : ℤ) :
      (∑' y : ℤ, (if s then ofReal (actualSkewGreen (y - x))
        else positiveTimeGreenMass (y - x)) * D y) =
        ofReal (∑' e : ℤ, rootGreen s (x - e) * F e) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun e => mul_nonneg (rootGreen_nonneg s _) (hFNonneg e)) (hS s x)]
    apply tsum_congr
    intro y
    dsimp only [F]
    rw [ofReal_mul (rootGreen_nonneg s _), show x - y = -(y - x) by ring,
      rootGreen_even s hGEven, ofReal_rootGreen, ofReal_toReal (hDfinite y)]
  have hMeanFinite (s : Bool) (x : ℤ) : meanToll (pointPowerToll r) s x ≠ ∞ := by
    rw [hLaw, hConv]
    exact add_ne_top.2 ⟨boltzmannPointMass_ne_top s x, ofReal_ne_top⟩
  have hM (s : Bool) (x : ℤ) : boltzmannPointMoment s x 1 r = boltzmannPointMoment s x 1 1 +
      ∑' e : ℤ, rootGreen s (x - e) * F e := by
    rw [← meanPointPower_toReal r, ← meanPointPower_toReal 1, hLaw, hConv,
      toReal_add (boltzmannPointMass_ne_top s x) ofReal_ne_top,
      toReal_ofReal (tsum_nonneg fun _ => mul_nonneg (rootGreen_nonneg s _) (hFNonneg _))]
    congr 1
    exact congrArg toReal (meanPointPower_one s x).symm
  refine ⟨hMeanFinite, fun s x => summable_weightedPointPower_of_mean_ne_top r s x (hMeanFinite s x), ?_, ?_⟩
  · intro s x
    rw [hM, hM, firstMoment_even hGEven]
    congr 1
    rw [← (Equiv.neg ℤ).tsum_eq (fun e : ℤ => rootGreen s (-x - e) * F e)]
    apply tsum_congr
    intro e
    change rootGreen s (-x - (-e)) * F (-e) = rootGreen s (x - e) * F e
    rw [show -x - (-e) = -(x - e) by ring, rootGreen_even s hGEven, hFEven]
  intro s
  have hh := (firstMoment_lower_order s p hG).add
    (shifted_convolution_limit (rootGreen s) F p γ c (rootGreen_even s hGEven) hFEven hFNonneg
      (rootGreen_equivalent s hG) hD)
  rw [zero_add] at hh
  refine hh.congr fun n => ?_
  rw [hM, mul_add, add_div]

end SeparableSource.SchroederChildren

end
end Item38_SchroederMomentConvolution

section Item38_SchroederFourMomentConvolution

noncomputable section
open Filter
open scoped ENNReal Topology

namespace SeparableSource.SchroederChildren

def rawMean (r : ℕ) (x : ℤ) : ℝ≥0∞ :=
  meanToll (pointPowerToll r) false x

private def rawMoment (r : ℕ) (n : ℕ) : ℝ :=
  boltzmannPointMoment false n 1 r

private def shiftedLog (n : ℕ) : ℝ := log (2 + (n : ℝ))

private def momentProfile (r p : ℕ) (n : ℕ) : ℝ :=
  Real.sqrt n * rawMoment r n / shiftedLog n ^ p

private def sourceProfile (r p : ℕ) (n : ℕ) : ℝ :=
  (n : ℝ) * (directPointSplitMean r n).toReal / shiftedLog n ^ p

private theorem shiftedLog_pos (n : ℕ) : 0 < shiftedLog n := by
  unfold shiftedLog
  exact log_pos (by linarith [cast_nonneg (α := ℝ) n])

private theorem square_root_square (n : ℕ) : (n : ℝ) = (Real.sqrt (n : ℝ)) ^ 2 :=
  (sq_sqrt (cast_nonneg (α := ℝ) n)).symm

private theorem momentOne_divLog_zero {C : ℝ}
    (h : Tendsto (momentProfile 1 0) atTop (𝓝 C)) :
    Tendsto (fun n => rawMoment 1 n / shiftedLog n) atTop (𝓝 0) := by
  have hs : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hl : Tendsto shiftedLog atTop atTop := shifted_log_atTop
  have hh := (h.div_atTop hs).div_atTop hl
  refine hh.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hns : (0 : ℝ) < n := by exact_mod_cast (show 0 < n from hn)
  change (Real.sqrt n * rawMoment 1 n / shiftedLog n ^ (0 : ℕ)) / Real.sqrt n / shiftedLog n = _
  simp only [pow_zero, div_one, mul_div_cancel_left₀ _ (sqrt_pos.2 hns).ne']

private theorem sourceTwo_equivalent (A C : ℝ)
    (hD : ∀ n : ℕ, (directPointSplitMean 2 n).toReal = 2 * A * rawMoment 1 n ^ 2)
    (h1 : Tendsto (momentProfile 1 0) atTop (𝓝 C)) :
    Tendsto (sourceProfile 2 0) atTop (𝓝 (2 * A * C ^ 2)) := by
  refine ((h1.pow 2).const_mul (2 * A)).congr fun n => ?_
  simp only [sourceProfile, momentProfile, pow_zero, div_one, hD, mul_pow]
  rw [sq_sqrt (cast_nonneg (α := ℝ) n)]
  ring

private theorem sourceThree_equivalent (A T C C₂ : ℝ)
    (hD : ∀ n : ℕ, (directPointSplitMean 3 n).toReal =
      6 * A * rawMoment 1 n * rawMoment 2 n + 6 * T * rawMoment 1 n ^ 3)
    (h1 : Tendsto (momentProfile 1 0) atTop (𝓝 C))
    (h2 : Tendsto (momentProfile 2 1) atTop (𝓝 C₂)) :
    Tendsto (sourceProfile 3 1) atTop (𝓝 (6 * A * C * C₂)) := by
  have htriple := (((h1.pow 2).const_mul (6 * T)).mul (momentOne_divLog_zero h1))
  have hh := (((h1.const_mul (6 * A)).mul h2)).add htriple
  rw [mul_zero, add_zero] at hh
  refine hh.congr fun n => ?_
  simp only [momentProfile, sourceProfile, pow_zero, div_one, pow_one, hD]
  rw [congrArg
    (fun z : ℝ => z * (6 * A * rawMoment 1 n * rawMoment 2 n + 6 * T * rawMoment 1 n ^ 3) /
      shiftedLog n) (square_root_square n)]
  field_simp [(shiftedLog_pos n).ne']

private theorem sourceFour_equivalent (A T U C C₂ C₃ : ℝ)
    (hD : ∀ n : ℕ, (directPointSplitMean 4 n).toReal =
      8 * A * rawMoment 1 n * rawMoment 3 n + 6 * A * rawMoment 2 n ^ 2 +
      36 * T * rawMoment 1 n ^ 2 * rawMoment 2 n + 24 * U * rawMoment 1 n ^ 4)
    (h1 : Tendsto (momentProfile 1 0) atTop (𝓝 C))
    (h2 : Tendsto (momentProfile 2 1) atTop (𝓝 C₂))
    (h3 : Tendsto (momentProfile 3 2) atTop (𝓝 C₃)) :
    Tendsto (sourceProfile 4 2) atTop (𝓝 (8 * A * C * C₃ + 6 * A * C₂ ^ 2)) := by
  have hz := momentOne_divLog_zero h1
  have hthree := (((h1.const_mul (36 * T)).mul h2).mul hz)
  have hfour := (((h1.pow 2).const_mul (24 * U)).mul (hz.pow 2))
  have hh := (((h1.const_mul (8 * A)).mul h3).add ((h2.pow 2).const_mul (6 * A))).add
    (hthree.add hfour)
  rw [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, mul_zero, add_zero, add_zero] at hh
  refine hh.congr fun n => ?_
  simp only [momentProfile, sourceProfile, pow_zero, div_one, pow_one, hD]
  rw [congrArg
    (fun z : ℝ => z * (8 * A * rawMoment 1 n * rawMoment 3 n + 6 * A * rawMoment 2 n ^ 2 +
      36 * T * rawMoment 1 n ^ 2 * rawMoment 2 n + 24 * U * rawMoment 1 n ^ 4) /
      shiftedLog n ^ 2) (square_root_square n)]
  field_simp [(shiftedLog_pos n).ne']
  ring

private theorem rawMean_toReal (r n : ℕ) :
    (rawMean r n).toReal = rawMoment r n := meanPointPower_toReal r false n

private theorem rawMean_one_finite (x : ℤ) : rawMean 1 x ≠ ∞ := by
  unfold rawMean
  rw [meanPointPower_one]
  exact boltzmannPointMass_ne_top false x

theorem excludes_cowan_of_split_moment_identities (A T U γ : ℝ)
    (hA : 0 < A) (hT : 0 ≤ T) (hU : 0 ≤ U) (hγpos : 0 < γ)
    (hGEven : ∀ x, actualSkewGreen (-x) = actualSkewGreen x)
    (hG : Tendsto (fun n : ℕ => Real.sqrt n * actualSkewGreen n) atTop (𝓝 γ))
    (hCoefficient : 2 * A * γ * occupationMomentConstant = 1)
    (hD₂ : ∀ x, directPointSplitMean 2 x = ofReal (2 * A) * rawMean 1 x ^ 2)
    (hD₃ : ∀ x, directPointSplitMean 3 x = ofReal (6 * A) * rawMean 1 x * rawMean 2 x +
      ofReal (6 * T) * rawMean 1 x ^ 3)
    (hD₄ : ∀ x, directPointSplitMean 4 x = ofReal (8 * A) * rawMean 1 x * rawMean 3 x +
      ofReal (6 * A) * rawMean 2 x ^ 2 +
      ofReal (36 * T) * rawMean 1 x ^ 2 * rawMean 2 x +
      ofReal (24 * U) * rawMean 1 x ^ 4) :
    Tendsto (fun n : ℕ => log n * q n 0) atTop (𝓝 0) ∧
      ¬ PositiveLogLaw ∧ ¬ ExactLogLaw := by
  let C := 2 * pointLeafProbability * γ
  let B := 2 * A * γ * C
  have h1 : Tendsto (momentProfile 1 0) atTop (𝓝 C) := by
    unfold momentProfile rawMoment shiftedLog
    simpa only [pow_zero, div_one] using firstMoment_equivalent false hG
  have hCpos : 0 < C := by
    have hMass : 0 < SchroederAtoms.criticalMass := by
      unfold SchroederAtoms.criticalMass
      nlinarith [sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), sqrt_nonneg 2]
    unfold C pointLeafProbability
    exact mul_pos (mul_pos (by norm_num) (div_pos SeparableSize.radius_bounds.1 hMass)) hγpos
  have hBpos : 0 < B := mul_pos (mul_pos (mul_pos (by norm_num) hA) hγpos) hCpos
  have h1even : ∀ x, rawMean 1 (-x) = rawMean 1 x :=
    meanPointPower_even_of_real 1 false rawMean_one_finite (firstMoment_even hGEven false)
  have hD₂fin (x : ℤ) : directPointSplitMean 2 x ≠ ∞ := by
    rw [hD₂]
    exact mul_ne_top ofReal_ne_top (pow_ne_top (rawMean_one_finite x))
  have d₂ := sourceTwo_equivalent A C (fun n => by
    rw [hD₂, toReal_mul, toReal_ofReal (by positivity), toReal_pow, rawMean_toReal]) h1
  have hStep₂ := rawMoment_step 2 0 (directPointSplitMean 2) γ (2 * A * C ^ 2)
    (fun x => by rw [hD₂, hD₂, h1even]) hD₂fin hGEven hG d₂
    (meanPointPower_eq_firstMoment_add_green 2 (by decide))
  obtain ⟨h2finite, h2sum, h2even, h2base⟩ := hStep₂
  have h2const : 2 * γ * (2 * A * C ^ 2) / ((0 : ℕ) + 1 : ℝ) = 2 * C * B := by
    dsimp [B]
    ring
  have h2 : Tendsto (momentProfile 2 1) atTop (𝓝 (2 * C * B)) := by
    unfold momentProfile rawMoment shiftedLog
    simpa only [h2const] using h2base false
  have h2even' : ∀ x, rawMean 2 (-x) = rawMean 2 x :=
    meanPointPower_even_of_real 2 false (h2finite false) (h2even false)
  have hD₃left (x : ℤ) : ofReal (6 * A) * rawMean 1 x * rawMean 2 x ≠ ∞ :=
    mul_ne_top (mul_ne_top ofReal_ne_top (rawMean_one_finite x)) (h2finite false x)
  have hD₃right (x : ℤ) : ofReal (6 * T) * rawMean 1 x ^ 3 ≠ ∞ :=
    mul_ne_top ofReal_ne_top (pow_ne_top (rawMean_one_finite x))
  have hD₃fin (x : ℤ) : directPointSplitMean 3 x ≠ ∞ := by
    rw [hD₃]
    exact add_ne_top.2 ⟨hD₃left x, hD₃right x⟩
  have d₃ := sourceThree_equivalent A T C (2 * C * B) (fun n => by
    rw [hD₃, toReal_add (hD₃left n) (hD₃right n)]
    simp only [toReal_mul, toReal_pow, rawMean_toReal]
    rw [toReal_ofReal (by positivity : 0 ≤ 6 * A),
      toReal_ofReal (by positivity : 0 ≤ 6 * T)]) h1 h2
  have hStep₃ := rawMoment_step 3 1 (directPointSplitMean 3) γ (6 * A * C * (2 * C * B))
    (fun x => by rw [hD₃, hD₃, h1even, h2even']) hD₃fin hGEven hG d₃
    (meanPointPower_eq_firstMoment_add_green 3 (by decide))
  obtain ⟨h3finite, h3sum, h3even, h3base⟩ := hStep₃
  have h3const : 2 * γ * (6 * A * C * (2 * C * B)) / ((1 : ℕ) + 1 : ℝ) = 6 * C * B ^ 2 := by
    dsimp [B]
    ring
  have h3 : Tendsto (momentProfile 3 2) atTop (𝓝 (6 * C * B ^ 2)) := by
    unfold momentProfile rawMoment shiftedLog
    simpa only [h3const] using h3base false
  have h3even' : ∀ x, rawMean 3 (-x) = rawMean 3 x :=
    meanPointPower_even_of_real 3 false (h3finite false) (h3even false)
  have hD₄a (x : ℤ) : ofReal (8 * A) * rawMean 1 x * rawMean 3 x ≠ ∞ :=
    mul_ne_top (mul_ne_top ofReal_ne_top (rawMean_one_finite x)) (h3finite false x)
  have hD₄b (x : ℤ) : ofReal (6 * A) * rawMean 2 x ^ 2 ≠ ∞ :=
    mul_ne_top ofReal_ne_top (pow_ne_top (h2finite false x))
  have hD₄c (x : ℤ) : ofReal (36 * T) * rawMean 1 x ^ 2 * rawMean 2 x ≠ ∞ :=
    mul_ne_top (mul_ne_top ofReal_ne_top
      (pow_ne_top (rawMean_one_finite x))) (h2finite false x)
  have hD₄d (x : ℤ) : ofReal (24 * U) * rawMean 1 x ^ 4 ≠ ∞ :=
    mul_ne_top ofReal_ne_top (pow_ne_top (rawMean_one_finite x))
  have hD₄ab (x : ℤ) := add_ne_top.2 ⟨hD₄a x, hD₄b x⟩
  have hD₄abc (x : ℤ) := add_ne_top.2 ⟨hD₄ab x, hD₄c x⟩
  have hD₄fin (x : ℤ) : directPointSplitMean 4 x ≠ ∞ := by
    rw [hD₄]
    exact add_ne_top.2 ⟨hD₄abc x, hD₄d x⟩
  have d₄ := sourceFour_equivalent A T U C (2 * C * B) (6 * C * B ^ 2) (fun n => by
    rw [hD₄, toReal_add (hD₄abc n) (hD₄d n),
      toReal_add (hD₄ab n) (hD₄c n), toReal_add (hD₄a n) (hD₄b n)]
    simp only [toReal_mul, toReal_pow, rawMean_toReal]
    rw [toReal_ofReal (by positivity : 0 ≤ 8 * A), toReal_ofReal (by positivity : 0 ≤ 6 * A),
      toReal_ofReal (by positivity : 0 ≤ 36 * T), toReal_ofReal (by positivity : 0 ≤ 24 * U)]) h1 h2 h3
  have hStep₄ := rawMoment_step 4 2 (directPointSplitMean 4) γ
    (8 * A * C * (6 * C * B ^ 2) + 6 * A * (2 * C * B) ^ 2)
    (fun x => by rw [hD₄, hD₄, h1even, h2even', h3even']) hD₄fin hGEven hG d₄
    (meanPointPower_eq_firstMoment_add_green 4 (by decide))
  obtain ⟨_, h4sum, h4even, h4base⟩ := hStep₄
  have h4const : 2 * γ * (8 * A * C * (6 * C * B ^ 2) + 6 * A * (2 * C * B) ^ 2) /
      ((2 : ℕ) + 1 : ℝ) = 24 * C * B ^ 3 := by
    dsimp [B]
    ring
  have h4 : Tendsto (momentProfile 4 3) atTop (𝓝 (24 * C * B ^ 3)) := by
    unfold momentProfile rawMoment shiftedLog
    simpa only [h4const] using h4base false
  have hcB : C = occupationMomentConstant * B := by
    unfold B
    linear_combination -C * hCoefficient
  have hFactor (r : ℕ) (hr : 1 ≤ r) :
      (r.factorial : ℝ) * occupationMomentConstant * B ^ r =
        (r.factorial : ℝ) * C * B ^ (r - 1) := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
    rw [hcB, pow_succ, Nat.succ_sub_one]
    ring
  have hEven (r : ℕ) (hr : 1 ≤ r) (hr' : r ≤ 4) (x : ℤ) :
      boltzmannPointMoment false (-x) 1 r = boltzmannPointMoment false x 1 r := by
    interval_cases r
    · exact firstMoment_even hGEven false x
    · exact h2even false x
    · exact h3even false x
    · exact h4even false x
  have hSigned (s : Bool) (r : ℕ) (hr : 1 ≤ r) (hr' : r ≤ 4) (n : ℕ) :
      boltzmannPointMoment false (signedDistance s n) 1 r = rawMoment r n := by
    cases s
    · exact hEven r hr hr' n
    · rfl
  apply excludes_cowan_of_raw_moments B hBpos
  · intro s n r hr hr'
    interval_cases r
    · exact summable_weightedPointPower_one false _
    · exact h2sum false _
    · exact h3sum false _
    · exact h4sum false _
  · intro s r hr hr'
    simp_rw [hSigned s r hr hr']
    change Tendsto (momentProfile r (r - 1)) atTop (𝓝 ((r.factorial : ℝ) * occupationMomentConstant * B ^ r))
    rw [hFactor r hr]
    interval_cases r
    · simpa [Nat.factorial] using h1
    · simpa [Nat.factorial] using h2
    · simpa [Nat.factorial] using h3
    · simpa [Nat.factorial] using h4

end SeparableSource.SchroederChildren

end
end Item38_SchroederFourMomentConvolution

section Item38_SchroederGreenPuiseux

noncomputable section
open Filter Complex Set
open scoped ComplexConjugate Topology

namespace SchroederWalk
open SchroederAtoms

def greenDenominatorSlope : ℝ := Real.sqrt (1 - radius ^ 2)

private theorem rad_sq_lt_one : radius ^ 2 < 1 := by
  have h₁ := SeparableSize.radius_bounds.1
  have h₂ := SeparableSize.radius_bounds.2
  change 0 < radius at h₁
  change radius < 1 / 5 at h₂
  nlinarith [mul_nonneg h₁.le (show 0 ≤ 1 / 5 - radius by linarith)]

private theorem rad_identity : 1 + radius ^ 2 = 6 * radius := by
  unfold radius
  nlinarith [sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

private theorem mass_linear : (1 + radius) / 4 = criticalMass := by
  unfold radius criticalMass
  ring

private theorem mass_gap_sq : (1 - criticalMass) ^ 2 = 1 / 2 := by
  unfold criticalMass
  nlinarith [sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

private theorem mass_ne_zero : criticalMass ≠ 0 := by
  unfold criticalMass
  have hs := sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  nlinarith [sqrt_nonneg 2]

private theorem scale_positive : 0 < greenDenominatorSlope :=
  sqrt_pos.2 (sub_pos.mpr rad_sq_lt_one)

private theorem half_scale : Real.sqrt ((1 - radius ^ 2) / 2) =
    greenDenominatorSlope * (1 - criticalMass) := by
  have hp : 0 ≤ 1 - criticalMass := by
    unfold criticalMass
    linarith [sqrt_nonneg 2]
  unfold greenDenominatorSlope
  apply (sq_eq_sq₀ (sqrt_nonneg _) (mul_nonneg (sqrt_nonneg _) hp)).mp
  rw [sq_sqrt (div_nonneg (sub_nonneg.mpr rad_sq_lt_one.le) (by norm_num)),
    mul_pow, sq_sqrt (sub_nonneg.mpr rad_sq_lt_one.le), mass_gap_sq]
  ring

theorem actual_green_denominator_right_analytic :
    ∃ F : ℝ → ℝ, AnalyticAt ℝ F 0 ∧ F 0 = 0 ∧ HasDerivAt F greenDenominatorSlope 0 ∧
      ∀ᶠ u : ℝ in 𝓝[>] 0, 1 - (stepCharacteristic (u ^ 2)).re = F u := by
  let e := fun z : ℂ => exp (I * z)
  have hea : AnalyticAt ℂ e 0 := by unfold e; fun_prop
  have hed : HasDerivAt e I 0 := by
    simpa [e, comp_def] using
      (Complex.hasDerivAt_exp (I * 0)).comp 0 ((hasDerivAt_id (0 : ℂ)).const_mul I)
  have ho : AnalyticAt ℂ (fun z => 1 - e z) 0 := analyticAt_const.sub hea
  obtain ⟨a, ha, ha₀, hef⟩ := analytic_first_order_factor ho
  have ha₀' : a 0 = -I := by rw [ha₀, hed.const_sub (1 : ℂ) |>.deriv]
  have hef' : ∀ᶠ z : ℂ in 𝓝 0, 1 - e z = z * a z := by
    simpa [e] using hef
  have hz : AnalyticAt ℂ (fun z : ℂ => z ^ 2) 0 := by fun_prop
  have haz : AnalyticAt ℂ (fun z : ℂ => a (z ^ 2)) 0 := ha.fun_comp_of_eq hz (by norm_num)
  have hez : AnalyticAt ℂ (fun z : ℂ => e (z ^ 2)) 0 := hea.fun_comp_of_eq hz (by norm_num)
  let B := fun z : ℂ => a (z ^ 2) * (1 - (radius : ℂ) ^ 2 * e (z ^ 2))
  have hBa : AnalyticAt ℂ B 0 := haz.mul (analyticAt_const.sub (analyticAt_const.mul hez))
  have hB₀ : B 0 = -I * ((1 - radius ^ 2 : ℝ) : ℂ) := by
    simp [B, e, ha₀']
  have hBi : (B 0).im < 0 := by
    rw [hB₀, mul_im]
    simpa only [neg_re, neg_im, I_re, I_im, neg_zero, ofReal_im, ofReal_re, mul_zero,
      zero_add, neg_mul, one_mul] using neg_lt_zero.mpr (sub_pos.mpr rad_sq_lt_one)
  have hslit : B 0 ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.2 (Or.inr hBi.ne)
  let rootB := fun z : ℂ => B z ^ (2⁻¹ : ℂ)
  have hrootB : AnalyticAt ℂ rootB 0 := hBa.cpow analyticAt_const hslit
  let Q := fun z : ℂ => (1 + (radius : ℂ) * e (z ^ 2) - z * rootB z) / 4
  have hQa : AnalyticAt ℂ Q 0 :=
    ((analyticAt_const.add (analyticAt_const.mul hez)).sub (analyticAt_id.mul hrootB)).div
      analyticAt_const (by norm_num)
  have hQ₀ : Q 0 = (criticalMass : ℂ) := by
    simpa [Q, e] using congrArg Complex.ofReal mass_linear
  have hQd : HasDerivAt Q (-(rootB 0) / 4) 0 := by
    have he' : HasDerivAt (fun z : ℂ => e (z ^ 2)) 0 0 := by
      have hd : HasDerivAt (fun z : ℂ => z ^ 2) 0 0 := by simpa using hasDerivAt_pow 2 (0 : ℂ)
      have hE : HasDerivAt e I ((fun z : ℂ => z ^ 2) 0) := by simpa using hed
      simpa [comp_def] using hE.comp 0 hd
    have hprod := (hasDerivAt_id (0 : ℂ)).mul hrootB.differentiableAt.hasDerivAt
    simpa [Q] using (((he'.const_mul (radius : ℂ)).const_add (1 : ℂ)).sub hprod).div_const 4
  have hrootRe : (rootB 0).re = Real.sqrt ((1 - radius ^ 2) / 2) := by
    unfold rootB
    rw [Complex.cpow_inv_two_re, hB₀, mul_re, norm_mul]
    simp only [norm_neg, norm_I, norm_real, norm_eq_abs,
      abs_of_pos (sub_pos.mpr rad_sq_lt_one), one_mul, neg_re, I_re, neg_im, I_im,
      ofReal_re, ofReal_im, neg_zero, zero_mul, mul_zero, sub_zero, add_zero]
  have hQr : HasDerivAt (fun u : ℝ => (Q u).re) (-(rootB 0).re / 4) 0 := by
    have he : (-(rootB 0) / 4).re = -(rootB 0).re / 4 := by
      change (-(rootB 0) / ((4 : ℝ) : ℂ)).re = _
      rw [Complex.div_ofReal_re, Complex.neg_re]
    rw [← he]
    exact reCLM.hasFDerivAt.comp_hasDerivAt 0 hQd.comp_ofReal
  have hQi : HasDerivAt (fun u : ℝ => (Q u).im) (-(rootB 0) / 4).im 0 :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hQd.comp_ofReal
  let L := fun u : ℝ => (1 - (Q u).re) ^ 2 + (Q u).im ^ 2
  have hLa : AnalyticAt ℝ L 0 := by
    have hRe := hQa.re_ofReal
    have hIm := hQa.im_ofReal
    unfold L
    fun_prop
  have hL₀ : L 0 = 1 / 2 := by simpa [L, hQ₀] using mass_gap_sq
  have hLd : HasDerivAt L (greenDenominatorSlope / 4) 0 := by
    have hQ₀' : Q ((0 : ℝ) : ℂ) = (criticalMass : ℂ) := hQ₀
    refine (((hQr.const_sub 1).pow 2).add (hQi.pow 2)).congr_deriv ?_
    simp only [hQ₀', ofReal_re, ofReal_im, cast_ofNat, Nat.reduceSub, pow_one, hrootRe, half_scale]
    linear_combination (greenDenominatorSlope / 2) * mass_gap_sq
  let F := fun u : ℝ => 2 - (L u)⁻¹
  have hF : AnalyticAt ℝ F 0 := analyticAt_const.sub (hLa.inv (by simp [hL₀]))
  have hFd : HasDerivAt F greenDenominatorSlope 0 := by
    refine ((hLd.inv (by simp [hL₀])).const_sub 2).congr_deriv ?_
    rw [hL₀]
    ring
  refine ⟨F, hF, by norm_num [F, hL₀], hFd, ?_⟩
  have ht : Tendsto (fun u : ℝ => (u : ℂ) ^ 2) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun u : ℝ => (u : ℂ) ^ 2) := Complex.continuous_ofReal.pow 2
    simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto
  have hecomp := ht.eventually hef'
  have hBneg : ∀ᶠ u : ℝ in 𝓝 0, (B u).im < 0 := hBa.im_ofReal.continuousAt.tendsto.eventually_lt_const hBi
  filter_upwards [hecomp.filter_mono nhdsWithin_le_nhds, hBneg.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with u heu hBu hu
  change 0 < u at hu
  let z := (radius : ℂ) * e ((u : ℂ) ^ 2)
  have hDis : discriminant z = (u : ℂ) ^ 2 * B u := by
    have hR := congrArg Complex.ofReal rad_identity
    push_cast at hR
    calc
      _ = (1 - e ((u : ℂ) ^ 2)) * (1 - (radius : ℂ) ^ 2 * e ((u : ℂ) ^ 2)) := by
        unfold discriminant z
        linear_combination e ((u : ℂ) ^ 2) * hR
      _ = _ := by rw [heu]; dsimp [B]; ring
  have hScaleRoot : discriminant z ^ (1 / 2 : ℂ) = (u : ℂ) * rootB u := by
    rw [hDis, show (1 / 2 : ℂ) = 2⁻¹ by norm_num, ← Complex.ofReal_pow]
    change (((u ^ 2 : ℝ) : ℂ) * B u) ^ (2⁻¹ : ℂ) = (u : ℂ) * (B u ^ (2⁻¹ : ℂ))
    have hreal : (0 : ℝ) ≤ u ^ 2 := sq_nonneg _
    have him : (((u ^ 2 : ℝ) : ℂ) * B u).im < 0 := by
      simp only [mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
      exact mul_neg_of_pos_of_neg (sq_pos_of_pos hu) hBu
    have hre : (((u ^ 2 : ℝ) : ℂ) * B u).re = u ^ 2 * (B u).re := by
      simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    have hnorm : ‖((u ^ 2 : ℝ) : ℂ) * B u‖ = u ^ 2 * ‖B u‖ := by
      simp only [norm_mul, norm_real, norm_eq_abs, abs_of_nonneg hreal]
    apply Complex.ext
    · rw [mul_re]
      simp only [Complex.cpow_inv_two_re, hre, hnorm, ofReal_re, ofReal_im, zero_mul, sub_zero]
      rw [show (u ^ 2 * ‖B u‖ + u ^ 2 * (B ↑u).re) / 2 =
        u ^ 2 * ((‖B u‖ + (B ↑u).re) / 2) by ring, sqrt_mul hreal, sqrt_sq hu.le]
    · rw [mul_im]
      simp only [Complex.cpow_inv_two_im_eq_neg_sqrt him, Complex.cpow_inv_two_im_eq_neg_sqrt hBu,
        hre, hnorm, ofReal_re, ofReal_im, zero_mul, add_zero]
      rw [show (u ^ 2 * ‖B u‖ - u ^ 2 * (B ↑u).re) / 2 =
        u ^ 2 * ((‖B u‖ - (B ↑u).re) / 2) by ring, sqrt_mul hreal, sqrt_sq hu.le, mul_neg]
  have hQ : sideSeries z = Q u := by rw [sideSeries, hScaleRoot]
  have hb : (criticalMass : ℂ) * characteristic (u ^ 2) = Q u := by
    rw [characteristic, ← hQ]
    have hz' : z = (radius : ℂ) * exp (I * ((u ^ 2 : ℝ) : ℂ)) := by
      dsimp [z, e]
      rw [Complex.ofReal_pow]
    rw [← hz']
    field_simp [Complex.ofReal_ne_zero.mpr mass_ne_zero]
  change 1 - (((1 / ‖1 - (criticalMass : ℂ) * characteristic (u ^ 2)‖ ^ 2 - 1 : ℝ) : ℂ)).re = _
  rw [hb, Complex.ofReal_re, sq_norm, normSq_apply]
  simp only [sub_re, one_re, sub_im, Complex.one_im, zero_sub]
  unfold F L
  rw [one_div, neg_mul_neg]
  ring_nf

theorem actual_green_remainder_right_analytic :
    ∃ remainder : ℝ → ℝ, AnalyticAt ℝ remainder 0 ∧
      ∀ᶠ u : ℝ in 𝓝[>] 0,
        (1 - (stepCharacteristic (u ^ 2)).re)⁻¹ -
          greenDenominatorSlope⁻¹ * u⁻¹ * Real.exp (-u ^ 2) = remainder u := by
  obtain ⟨F, hFa, hF₀, hFderiv, hF⟩ := actual_green_denominator_right_analytic
  obtain ⟨g, hga, hg⟩ := green_resolvent_remainder_analytic hFa hF₀ hFderiv scale_positive.ne'
  refine ⟨g, hga, ?_⟩
  filter_upwards [hF, hg] with u hu hg'
  rw [hu, hg']

private theorem rad_sq_lt_third : radius ^ 2 < 1 / 3 := by
  have h₁ := SeparableSize.radius_bounds.1
  have h₂ := SeparableSize.radius_bounds.2
  change 0 < radius at h₁
  change radius < 1 / 5 at h₂
  nlinarith [mul_nonneg h₁.le (show 0 ≤ 1 / 5 - radius by linarith)]

private def boundaryPoint (z : ℂ) : ℂ := (radius : ℂ) * exp (I * z)

private theorem discriminant_boundary_re_pos {t : ℝ} (ht : |t| ≤ Real.pi) (h₀ : t ≠ 0) :
    0 < (discriminant (boundaryPoint t)).re := by
  have hc₀ := Real.cos_le_one t
  have ht₁ := (abs_le.mp ht).1
  have ht₂ := (abs_le.mp ht).2
  have hc : Real.cos t < 1 := lt_of_le_of_ne hc₀ (fun h =>
    h₀ ((Real.cos_eq_one_iff_of_lt_of_lt (by linarith [pi_pos]) (by linarith [pi_pos])).1 h))
  have hboundaryRe (t : ℝ) : (boundaryPoint t).re = radius * Real.cos t := by
    simp [boundaryPoint, mul_re, mul_im, exp_re]
  have hboundaryIm (t : ℝ) : (boundaryPoint t).im = radius * Real.sin t := by
    simp [boundaryPoint, mul_re, mul_im, Complex.exp_im]
  have hD : (discriminant (boundaryPoint t)).re =
      (1 - Real.cos t) * (1 - radius ^ 2 - 2 * radius ^ 2 * Real.cos t) := by
    unfold discriminant
    rw [pow_two]
    have h6r : (6 : ℂ).re = 6 := rfl
    have h6i : (6 : ℂ).im = 0 := rfl
    simp only [add_re, sub_re, one_re, mul_re, h6r,
      h6i, zero_mul, sub_zero, hboundaryRe, hboundaryIm]
    linear_combination -(radius ^ 2) * Real.sin_sq_add_cos_sq t + Real.cos t * rad_identity
  rw [hD]
  refine mul_pos (sub_pos.mpr hc) ?_
  linarith [rad_sq_lt_third, mul_le_mul_of_nonneg_left hc₀ (by positivity : 0 ≤ 2 * radius ^ 2)]

theorem actual_green_resolvent_analyticAt_of_ne_zero {t : ℝ}
    (ht : |t| ≤ Real.pi) (h₀ : t ≠ 0) :
    AnalyticAt ℝ (fun u => (1 - (stepCharacteristic u).re)⁻¹) t := by
  let h := fun z : ℂ => sideSeries (boundaryPoint z)
  have hBa : AnalyticAt ℂ boundaryPoint (t : ℂ) := by unfold boundaryPoint; fun_prop
  have hDa : AnalyticAt ℂ (fun z => discriminant (boundaryPoint z)) (t : ℂ) := by
    unfold discriminant
    fun_prop
  have hD₀ := discriminant_boundary_re_pos ht h₀
  have hS := hDa.cpow (g := fun _ => (1 / 2 : ℂ)) analyticAt_const
    (Complex.mem_slitPlane_iff.2 (.inl hD₀))
  have hA : AnalyticAt ℂ h (t : ℂ) :=
    ((analyticAt_const.add hBa).sub hS).div analyticAt_const (by norm_num)
  let L := fun u : ℝ => (1 - (h u).re) ^ 2 + (h u).im ^ 2
  have hLa : AnalyticAt ℝ L t := by
    have hRe := hA.re_ofReal
    have hIm := hA.im_ofReal
    unfold L
    fun_prop
  have hn (u : ℝ) : ‖1 - (criticalMass : ℂ) * characteristic u‖ ^ 2 = L u := by
    have he : (criticalMass : ℂ) * characteristic u = h u := by
      change (criticalMass : ℂ) * (h u / (criticalMass : ℂ)) = h u
      field_simp [Complex.ofReal_ne_zero.mpr mass_ne_zero]
    rw [he, sq_norm, normSq_apply]
    simp only [L, sub_re, one_re, sub_im, Complex.one_im, zero_sub,
      neg_mul_neg, sq]
  have he (u : ℝ) : (stepCharacteristic u).re = (L u)⁻¹ - 1 := by
    change (((1 / ‖1 - (criticalMass : ℂ) * characteristic u‖ ^ 2 - 1 : ℝ) : ℂ)).re = _
    rw [Complex.ofReal_re, hn, one_div]
  have hnorm : ‖stepCharacteristic t‖ < 1 :=
    (stepCharacteristic_norm ht).trans_lt (by linarith [sqrt_pos.2 (abs_pos.2 h₀)])
  have hL₀ : L t ≠ 0 := by
    intro hLt
    have hre := abs_re_le_norm (stepCharacteristic t)
    rw [he, hLt, inv_zero, zero_sub, abs_neg, abs_one] at hre
    exact (not_lt_of_ge hre) hnorm
  simp_rw [he]
  refine (analyticAt_const.sub ((hLa.inv hL₀).sub analyticAt_const)).inv ?_
  change 1 - ((L t)⁻¹ - 1) ≠ 0
  rw [← he]
  have hre := abs_re_le_norm (stepCharacteristic t)
  linarith [(abs_le.mp hre).2]

theorem stepCharacteristic_even_on {t : ℝ} (ht : |t| ≤ Real.pi) :
    stepCharacteristic (-t) = stepCharacteristic t := by
  by_cases h₀ : t = 0
  · subst t
    simp
  let z := boundaryPoint t
  have hz : boundaryPoint (-t : ℝ) = conj z := by
    simp [boundaryPoint, z, ← exp_conj, neg_mul, mul_neg]
  have hd : discriminant (conj z) = conj (discriminant z) := by
    simp [discriminant, map_ofNat]
  have harg : (discriminant z).arg ≠ Real.pi :=
    (Complex.mem_slitPlane_iff_arg.mp (Complex.mem_slitPlane_iff.2
      (.inl (discriminant_boundary_re_pos ht h₀)))).1
  have hq : sideSeries (conj z) = conj (sideSeries z) := by
    unfold sideSeries
    rw [hd, Complex.conj_cpow _ _ harg]
    simp [map_ofNat]
  have hboundary (x : ℝ) : (criticalMass : ℂ) * characteristic x = sideSeries (boundaryPoint x) := by
    change (criticalMass : ℂ) * (sideSeries (boundaryPoint x) / (criticalMass : ℂ)) = _
    field_simp [Complex.ofReal_ne_zero.mpr mass_ne_zero]
  have hnorm : ‖1 - conj (sideSeries z)‖ = ‖1 - sideSeries z‖ := by
    rw [← Complex.norm_conj (1 - sideSeries z)]
    simp
  change (((1 / ‖1 - (criticalMass : ℂ) * characteristic (-t)‖ ^ 2 - 1 : ℝ) : ℂ)) =
    ((1 / ‖1 - (criticalMass : ℂ) * characteristic t‖ ^ 2 - 1 : ℝ) : ℂ)
  rw [hboundary, hboundary, hz, hq, hnorm]

def positiveGreenRemainder (t : ℝ) : ℝ :=
  (1 - (stepCharacteristic t).re)⁻¹ - greenDenominatorSlope⁻¹ * (Real.sqrt t)⁻¹ * Real.exp (-t)

theorem positiveGreenRemainder_deriv_bound :
    ∃ δ M : ℝ, 0 < δ ∧ 0 < M ∧ ∀ t ∈ Ioo 0 δ,
      DifferentiableAt ℝ positiveGreenRemainder t ∧
        |deriv positiveGreenRemainder t| ≤ M / Real.sqrt t := by
  obtain ⟨R, hR, hre⟩ := actual_green_remainder_right_analytic
  have hs : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact sqrt_pos.2 ht
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0, positiveGreenRemainder t = R (Real.sqrt t) := by
    filter_upwards [hs.eventually hre, self_mem_nhdsWithin] with t ht ht₀
    simpa only [positiveGreenRemainder, sq_sqrt (show 0 < t from ht₀).le] using ht
  let M := |deriv R 0| + 1
  have hM : 0 < M := by dsimp [M]; positivity
  have hbounded : ∀ᶠ u : ℝ in 𝓝 0, |deriv R u| < M :=
    (hR.deriv.continuousAt.abs.tendsto).eventually_lt_const (by dsimp [M]; linarith)
  have hnear := hs.eventually ((hR.eventually_analyticAt.and hbounded).filter_mono nhdsWithin_le_nhds)
  obtain ⟨δ, hδ, hspan⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (he.and hnear)
  refine ⟨δ, M, hδ, hM, ?_⟩
  intro t ht
  obtain ⟨_, hRa, hRb⟩ := hspan ht
  have hloc : (fun v => R (Real.sqrt v)) =ᶠ[𝓝 t] positiveGreenRemainder := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
    exact (hspan hu).1.symm
  have hd := ((hRa.differentiableAt.hasDerivAt).comp t (Real.hasDerivAt_sqrt ht.1.ne')).congr_of_eventuallyEq hloc.symm
  refine ⟨hd.differentiableAt, ?_⟩
  have hsign : 0 ≤ 1 / (2 * Real.sqrt t) := by positivity
  rw [hd.deriv, abs_mul, abs_of_nonneg hsign]
  have hp : 0 < Real.sqrt t := sqrt_pos.2 ht.1
  calc
    _ ≤ M * (1 / (2 * Real.sqrt t)) := by gcongr
    _ ≤ M / Real.sqrt t := by
      rw [mul_one_div]
      exact div_le_div_of_nonneg_left hM.le hp (by linarith)

end SchroederWalk

end
end Item38_SchroederGreenPuiseux

section Item38_SchroederGreenRemainder

noncomputable section
open Filter MeasureTheory Set
open scoped Interval Topology

namespace SchroederWalk

private theorem sqrt_analyticAt {t : ℝ} (ht : 0 < t) : AnalyticAt ℝ Real.sqrt t := by
  have h : AnalyticAt ℝ (fun x => Real.exp (log x * (1 / 2 : ℝ))) t := by
    have hl := analyticAt_log ht
    fun_prop
  apply h.congr
  filter_upwards [Ioi_mem_nhds ht] with x hx
  rw [sqrt_eq_rpow, Real.rpow_def_of_pos hx]

private theorem positiveGreenRemainder_analyticAt {t : ℝ} (ht₀ : 0 < t) (htπ : t ≤ Real.pi) :
    AnalyticAt ℝ positiveGreenRemainder t := by
  have h := actual_green_resolvent_analyticAt_of_ne_zero
    (by simpa [abs_of_pos ht₀] using htπ) ht₀.ne'
  have hs := (sqrt_analyticAt ht₀).inv (sqrt_pos.2 ht₀).ne'
  unfold positiveGreenRemainder
  exact h.sub ((analyticAt_const.mul hs).mul (by fun_prop))

private theorem exists_continuous_remainder :
    ∃ w : ℝ → ℝ, ContinuousOn w [[0, Real.pi]] ∧
      (∀ x, 0 < x → w =ᶠ[𝓝 x] positiveGreenRemainder) := by
  obtain ⟨R, hR, he⟩ := actual_green_remainder_right_analytic
  let w := fun t : ℝ => if t = 0 then R 0 else positiveGreenRemainder t
  have hw (x : ℝ) (hx : 0 < x) : w =ᶠ[𝓝 x] positiveGreenRemainder := by
    filter_upwards [Ioi_mem_nhds hx] with t ht
    exact if_neg (show 0 < t from ht).ne'
  have hsqrt : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact sqrt_pos.2 hx
  have he' : w =ᶠ[𝓝[>] (0 : ℝ)] fun x => R (Real.sqrt x) := by
    filter_upwards [hsqrt.eventually he, self_mem_nhdsWithin] with x hx hx₀
    simpa [w, (show 0 < x from hx₀).ne', positiveGreenRemainder, sq_sqrt (show 0 < x from hx₀).le] using hx
  have hI : Ici (0 : ℝ) = insert 0 (Ioi 0) := by ext x; simp [le_iff_eq_or_lt, eq_comm]
  have he'' : w =ᶠ[𝓝[≥] (0 : ℝ)] fun x => R (Real.sqrt x) := by
    change {x | w x = R (Real.sqrt x)} ∈ 𝓝[Ici 0] (0 : ℝ)
    rw [hI, mem_nhdsWithin_insert]
    exact ⟨by simp [w], he'⟩
  refine ⟨w, ?_, hw⟩
  rw [uIcc_of_le pi_pos.le]
  intro t ht
  by_cases hz : t = 0
  · subst t
    have hc : ContinuousAt (fun x => R (Real.sqrt x)) 0 := by
      have hR' : ContinuousAt R (Real.sqrt 0) := by simpa using hR.continuousAt
      exact ContinuousAt.comp' hR' Real.continuous_sqrt.continuousAt
    exact hc.continuousWithinAt.congr_of_eventuallyEq
      (he''.filter_mono (nhdsWithin_mono _ Icc_subset_Ici_self)) (by simp [w])
  · have ht₀ : 0 < t := lt_of_le_of_ne ht.1 (fun h => hz h.symm)
    exact ((positiveGreenRemainder_analyticAt ht₀ ht.2).continuousAt.congr (hw t ht₀).symm).continuousWithinAt

theorem positiveGreenRemainder_intervalIntegrable :
    IntervalIntegrable positiveGreenRemainder volume 0 Real.pi := by
  obtain ⟨w, hcont, hw⟩ := exists_continuous_remainder
  refine hcont.intervalIntegrable.congr_uIoo ?_
  rw [uIoo_of_le pi_pos.le]
  intro t ht
  have he := mem_of_mem_nhds (hw t ht.1 : {x | w x = positiveGreenRemainder x} ∈ 𝓝 t)
  exact he

theorem positiveGreenRemainder_integral_le_inv :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℝ, k ≠ 0 →
      ‖∫ t in 0..Real.pi, (positiveGreenRemainder t : ℂ) * exp (Complex.I * ((k * t : ℝ) : ℂ))‖ ≤ C / |k| := by
  obtain ⟨w, hcont, hw⟩ := exists_continuous_remainder
  obtain ⟨δ, M, hδ, hM, hbound⟩ := positiveGreenRemainder_deriv_bound
  let d := min δ Real.pi / 2
  have hd : 0 < d := by dsimp [d]; positivity
  have hdδ : d < δ := by have := min_le_left δ Real.pi; dsimp [d]; linarith
  have hdπ : d < Real.pi := by have := min_le_right δ Real.pi; dsimp [d]; linarith [pi_pos]
  have hwA (x : ℝ) (hx : 0 < x) (hxπ : x ≤ Real.pi) : AnalyticAt ℝ w x :=
    (positiveGreenRemainder_analyticAt hx hxπ).congr (hw x hx).symm
  have hint₀ : IntervalIntegrable (deriv w) volume 0 d := by
    have hg : IntervalIntegrable (fun t : ℝ => M * t ^ (-1 / 2 : ℝ)) volume 0 d :=
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul M
    rw [intervalIntegrable_iff, uIoc_of_le hd.le] at hg ⊢
    refine hg.mono' (aestronglyMeasurable_deriv _ _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [(hw t ht.1).deriv_eq, norm_eq_abs]
    have h := (hbound t ⟨ht.1, ht.2.trans_lt hdδ⟩).2
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, rpow_neg ht.1.le, ← sqrt_eq_rpow,
      ← div_eq_mul_inv]
    exact h
  have hint₁ : IntervalIntegrable (deriv w) volume d Real.pi := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hdπ.le]
    exact fun x hx => (hwA x (hd.trans_le hx.1) hx.2).deriv.continuousAt.continuousWithinAt
  have hint := hint₀.trans hint₁
  let wC := fun t : ℝ => (w t : ℂ)
  let vC := fun t : ℝ => ((deriv w t : ℝ) : ℂ)
  have hintC : IntervalIntegrable vC volume 0 Real.pi := by
    rw [intervalIntegrable_iff] at hint ⊢
    exact Complex.ofRealCLM.integrable_comp hint
  let C := ‖wC 0‖ + ‖wC Real.pi‖ + ∫ t in 0..Real.pi, ‖vC t‖
  have hC : 0 ≤ C := by
    refine add_nonneg (by positivity) (intervalIntegral.integral_nonneg pi_pos.le (fun _ _ => norm_nonneg _))
  refine ⟨C, hC, fun k hk => ?_⟩
  have hEq : (∫ t in 0..Real.pi, (positiveGreenRemainder t : ℂ) * exp (Complex.I * ((k * t : ℝ) : ℂ))) =
      ∫ t in 0..Real.pi, wC t * exp (Complex.I * ((k * t : ℝ) : ℂ)) := by
    apply intervalIntegral.integral_congr_ae'
    · filter_upwards [] with x hx
      have he := mem_of_mem_nhds ((hw x hx.1) : {t | w t = positiveGreenRemainder t} ∈ 𝓝 x)
      change w x = positiveGreenRemainder x at he
      simp [wC, he]
    · filter_upwards [] with x hx
      exact (not_lt_of_ge pi_pos.le (hx.1.trans_le hx.2)).elim
  rw [hEq]
  refine oscillatoryIntegral_le_inv pi_pos.le hk (Complex.continuous_ofReal.comp_continuousOn hcont)
    (fun x hx => ?_) hintC
  exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x
    (hwA x hx.1 hx.2.le).differentiableAt.hasDerivAt

end SchroederWalk

end
end Item38_SchroederGreenRemainder

section Item38_SchroederGreenModelTail

noncomputable section
open Filter MeasureTheory Set
open scoped Interval Topology

namespace SchroederWalk

def dampedHalfModel (t : ℝ) : ℝ := (Real.sqrt t)⁻¹ * Real.exp (-t)

private def dampedHalfDeriv (t : ℝ) : ℝ :=
  (-(1 / (2 * Real.sqrt t)) / (Real.sqrt t) ^ 2) * Real.exp (-t) +
    (Real.sqrt t)⁻¹ * (-Real.exp (-t))

private theorem dampedHalfModel_deriv {t : ℝ} (ht : 0 < t) :
    HasDerivAt dampedHalfModel (dampedHalfDeriv t) t := by
  have hs := (Real.hasDerivAt_sqrt ht.ne').inv (sqrt_pos.2 ht).ne'
  have he := (hasDerivAt_id t).neg.exp
  refine (hs.mul he).congr_deriv ?_
  simp [dampedHalfDeriv]

private theorem dampedHalfDeriv_nonpos {t : ℝ} (ht : 0 < t) : dampedHalfDeriv t ≤ 0 := by
  unfold dampedHalfDeriv
  have h : 0 ≤ 1 / (2 * Real.sqrt t) := by positivity
  exact add_nonpos (mul_nonpos_of_nonpos_of_nonneg
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h) (by positivity)) (by positivity))
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) (neg_nonpos.mpr (by positivity)))

private theorem dampedHalfDeriv_continuousAt {t : ℝ} (ht : 0 < t) :
    ContinuousAt dampedHalfDeriv t := by
  have ht' : Real.sqrt t ≠ 0 := (sqrt_pos.2 ht).ne'
  unfold dampedHalfDeriv
  fun_prop (disch := simp [ht'])

theorem dampedHalfModel_tail_le_inv {a k : ℝ} (ha : 0 < a) (hk : k ≠ 0) :
    ‖∫ t : ℝ in Ioi a, (dampedHalfModel t : ℂ) * exp (Complex.I * ((k * t : ℝ) : ℂ))‖ ≤
      2 * dampedHalfModel a / |k| := by
  let f := fun t : ℝ => (dampedHalfModel t : ℂ) * exp (Complex.I * ((k * t : ℝ) : ℂ))
  have hf : IntegrableOn f (Ioi a) := by
    refine ((integrableOn_exp_neg_Ioi a).const_mul (Real.sqrt a)⁻¹).mono' (by
      unfold f dampedHalfModel
      fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hmodel : 0 ≤ dampedHalfModel t := by unfold dampedHalfModel; positivity
    simp only [f, norm_mul, norm_real, norm_eq_abs, norm_exp_I_mul_ofReal, mul_one]
    rw [abs_of_nonneg hmodel, dampedHalfModel]
    gcongr
    exact ht.le
  have hl := (intervalIntegral_tendsto_integral_Ioi a hf tendsto_id).norm
  apply le_of_tendsto hl
  filter_upwards [eventually_ge_atTop a] with b hab
  have hderiv (t : ℝ) (ht : t ∈ [[a, b]]) : HasDerivAt dampedHalfModel (dampedHalfDeriv t) t :=
    dampedHalfModel_deriv (ha.trans_le ((uIcc_of_le hab ▸ ht).1))
  have hint : IntervalIntegrable dampedHalfDeriv volume a b := by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    exact (dampedHalfDeriv_continuousAt (ha.trans_le ((uIcc_of_le hab ▸ ht).1))).continuousWithinAt
  have hdint : ∫ t in a..b, ‖(dampedHalfDeriv t : ℂ)‖ = dampedHalfModel a - dampedHalfModel b := by
    calc
      _ = ∫ t in a..b, -dampedHalfDeriv t := by
        apply intervalIntegral.integral_congr
        intro t ht
        have h := dampedHalfDeriv_nonpos (ha.trans_le ((uIcc_of_le hab ▸ ht).1))
        simp [norm_real, norm_eq_abs, abs_of_nonpos h]
      _ = _ := by rw [intervalIntegral.integral_neg,
        intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, neg_sub]
  have hintC : IntervalIntegrable (fun t => (dampedHalfDeriv t : ℂ)) volume a b := by
    rw [intervalIntegrable_iff] at hint ⊢
    exact Complex.ofRealCLM.integrable_comp hint
  have he : ‖∫ t in a..b, f t‖ ≤
      (‖(dampedHalfModel a : ℂ)‖ + ‖(dampedHalfModel b : ℂ)‖ +
        ∫ t in a..b, ‖(dampedHalfDeriv t : ℂ)‖) / |k| := by
    refine oscillatoryIntegral_le_inv hab hk ?_ ?_ hintC
    · apply Complex.continuous_ofReal.comp_continuousOn
      exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    · intro t ht
      exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (dampedHalfModel_deriv (ha.trans ht.1))
  have hp (t : ℝ) : 0 ≤ dampedHalfModel t := by unfold dampedHalfModel; positivity
  rw [hdint] at he
  simp only [norm_real, norm_eq_abs, abs_of_nonneg (hp _)] at he
  rw [show dampedHalfModel a + dampedHalfModel b + (dampedHalfModel a - dampedHalfModel b) =
    2 * dampedHalfModel a by ring] at he
  exact he

end SchroederWalk

end
end Item38_SchroederGreenModelTail

section Item38_SchroederGreenSharp

noncomputable section
open Filter MeasureTheory Set
open scoped Interval Topology

namespace SchroederWalk

private def phase (k t : ℝ) : ℂ := exp (Complex.I * ((-k * t : ℝ) : ℂ))

private theorem continuous_phase (k : ℝ) : Continuous (phase k) := by
  unfold phase
  fun_prop

private theorem model_intervalIntegrable :
    IntervalIntegrable dampedHalfModel volume 0 Real.pi := by
  have h : IntervalIntegrable (fun t : ℝ => t ^ (-1 / 2 : ℝ)) volume 0 Real.pi :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  refine (h.mul_continuousOn (by fun_prop : ContinuousOn (fun t : ℝ => Real.exp (-t)) [[0, Real.pi]])).congr_uIoo ?_
  rw [uIoo_of_le pi_pos.le]
  intro t ht
  dsimp only
  rw [dampedHalfModel, show (-1 / 2 : ℝ) = -(1 / 2) by ring,
    rpow_neg ht.1.le, ← sqrt_eq_rpow]

private def realSymbol (t : ℝ) : ℝ := (1 - (stepCharacteristic t).re)⁻¹

private theorem realSymbol_split (t : ℝ) : realSymbol t =
    positiveGreenRemainder t + greenDenominatorSlope⁻¹ * dampedHalfModel t := by
  unfold realSymbol positiveGreenRemainder dampedHalfModel
  ring

private theorem complexSymbol_eq (t : ℝ) :
    (1 - stepCharacteristic t)⁻¹ = (realSymbol t : ℂ) := by
  simp [realSymbol, stepCharacteristic, ← ofReal_one, ← ofReal_sub]

private theorem realSymbol_even {t : ℝ} (ht : |t| ≤ Real.pi) :
    realSymbol (-t) = realSymbol t := by
  simp [realSymbol, stepCharacteristic_even_on ht]

private theorem realSymbol_intervalIntegrable :
    IntervalIntegrable realSymbol volume 0 Real.pi := by
  rw [show realSymbol = _ from funext realSymbol_split]
  exact positiveGreenRemainder_intervalIntegrable.add
    (model_intervalIntegrable.const_mul greenDenominatorSlope⁻¹)

private theorem intervalIntegrable_phase_mul {a b : ℝ} {w : ℝ → ℝ}
    (h : IntervalIntegrable w volume a b) (k : ℝ) :
    IntervalIntegrable (fun t => (w t : ℂ) * phase k t) volume a b := by
  apply IntervalIntegrable.mul_continuousOn _ (continuous_phase k).continuousOn
  rw [intervalIntegrable_iff] at h ⊢
  exact Complex.ofRealCLM.integrable_comp h

private theorem symbolPhase_real_half (k : ℤ) :
    (SchroederAtoms.fourierCoeff (fun t => (1 - stepCharacteristic t)⁻¹) k).re =
      (∫ t in 0..Real.pi, (realSymbol t : ℂ) * phase k t).re / Real.pi := by
  let f := fun t : ℝ => (realSymbol t : ℂ) * phase k t
  have hneg : -Real.pi ≤ 0 := neg_nonpos.mpr pi_pos.le
  have hs : IntervalIntegrable realSymbol volume (-Real.pi) 0 := by
    have h := (IntervalIntegrable.iff_comp_neg (f := realSymbol)).mp
      realSymbol_intervalIntegrable
    rw [neg_zero] at h
    refine h.symm.congr_uIoo ?_
    rw [uIoo_of_le hneg]
    intro t ht
    exact realSymbol_even (abs_le.mpr ⟨ht.1.le, ht.2.le.trans pi_pos.le⟩)
  have h2 : IntervalIntegrable f volume (-Real.pi) 0 := intervalIntegrable_phase_mul hs k
  have h3 : IntervalIntegrable f volume 0 Real.pi := intervalIntegrable_phase_mul realSymbol_intervalIntegrable k
  have heven (t : ℝ) (ht : t ∈ [[0, Real.pi]]) : (f (-t)).re = (f t).re := by
    rw [uIcc_of_le pi_pos.le] at ht
    have ha : |t| ≤ Real.pi := by simpa [abs_of_nonneg ht.1] using ht.2
    simp [f, phase, realSymbol_even ha, mul_re, mul_im, exp_re,
      mul_neg, Real.cos_neg]
  have he : (∫ t in -Real.pi..0, f t).re = (∫ t in 0..Real.pi, f t).re := by
    change reCLM (∫ t in -Real.pi..0, f t) =
      reCLM (∫ t in 0..Real.pi, f t)
    rw [← reCLM.intervalIntegral_comp_comm h2, ← reCLM.intervalIntegral_comp_comm h3]
    change (∫ t in -Real.pi..0, (f t).re) = ∫ t in 0..Real.pi, (f t).re
    have h := intervalIntegral.integral_comp_neg (a := 0) (b := Real.pi)
      (f := fun t => (f t).re)
    rw [neg_zero] at h
    rw [← h]
    exact intervalIntegral.integral_congr heven
  have hphase (t : ℝ) : exp (Complex.I * (-(k : ℂ) * (t : ℂ))) = phase k t := by
    simp [phase]
  unfold SchroederAtoms.fourierCoeff
  simp_rw [complexSymbol_eq, hphase]
  change ((∫ t in -Real.pi..Real.pi, f t) / (2 * (Real.pi : ℂ))).re = _
  rw [← intervalIntegral.integral_add_adjacent_intervals h2 h3,
    show 2 * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
    Complex.div_ofReal_re, add_re, he]
  field_simp [Real.pi_ne_zero]; ring

theorem greenFourier_real_even (k : ℤ) :
    (SchroederAtoms.fourierCoeff (fun t => (1 - stepCharacteristic t)⁻¹) (-k)).re =
      (SchroederAtoms.fourierCoeff (fun t => (1 - stepCharacteristic t)⁻¹) k).re := by
  rw [symbolPhase_real_half, symbolPhase_real_half]
  congr 1
  change reCLM (∫ t in 0..Real.pi, (realSymbol t : ℂ) * phase ((-k : ℤ) : ℝ) t) =
    reCLM (∫ t in 0..Real.pi, (realSymbol t : ℂ) * phase (k : ℝ) t)
  rw [← reCLM.intervalIntegral_comp_comm
    (intervalIntegrable_phase_mul realSymbol_intervalIntegrable (-k : ℤ)),
    ← reCLM.intervalIntegral_comp_comm
    (intervalIntegrable_phase_mul realSymbol_intervalIntegrable k)]
  apply intervalIntegral.integral_congr
  intro t _
  simp [phase, mul_re, mul_im, exp_re, neg_mul]

private theorem modelPhase_integrableOn {a : ℝ} (ha : 0 < a) (k : ℝ) :
    IntegrableOn (fun t => (dampedHalfModel t : ℂ) * phase k t) (Ioi a) := by
  refine ((integrableOn_exp_neg_Ioi a).const_mul (Real.sqrt a)⁻¹).mono' (by
    unfold phase dampedHalfModel
    fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hm : 0 ≤ dampedHalfModel t := by unfold dampedHalfModel; positivity
  simp only [phase, norm_mul, norm_real, norm_eq_abs,
    norm_exp_I_mul_ofReal, mul_one]
  rw [abs_of_nonneg hm, dampedHalfModel]
  gcongr
  exact ht.le

private theorem modelPhase_partial_eq (k : ℝ) :
    (∫ t in 0..Real.pi, (dampedHalfModel t : ℂ) * phase k t) =
      ((Real.pi : ℂ) / (1 + Complex.I * (k : ℂ))) ^ (1 / 2 : ℂ) -
        ∫ t in Ioi Real.pi, (dampedHalfModel t : ℂ) * phase k t := by
  let f := fun t : ℝ => (dampedHalfModel t : ℂ) * phase k t
  have hfull : (∫ t in Ioi 0, f t) =
      ((Real.pi : ℂ) / (1 + Complex.I * (k : ℂ))) ^ (1 / 2 : ℂ) := by
    rw [← integral_inv_sqrt_mul_cexp (by simp [mul_re] :
      0 < (1 + Complex.I * (k : ℂ)).re)]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t _
    dsimp [f, phase, dampedHalfModel]
    rw [Complex.ofReal_mul, Complex.ofReal_exp, mul_assoc, ← exp_add]
    push_cast
    congr 2
    ring
  have hfin : IntervalIntegrable f volume 0 Real.pi :=
    intervalIntegrable_phase_mul model_intervalIntegrable k
  have htail : IntegrableOn f (Ioi Real.pi) := modelPhase_integrableOn pi_pos k
  have hd : Disjoint (Ioc 0 Real.pi) (Ioi Real.pi) :=
    disjoint_left.mpr fun _ hx hy => (not_lt_of_ge hx.2 hy).elim
  have hsum := setIntegral_union hd measurableSet_Ioi hfin.1 htail
  rw [Ioc_union_Ioi_eq_Ioi pi_pos.le, hfull, ← intervalIntegral.integral_of_le pi_pos.le] at hsum
  exact eq_sub_of_add_eq hsum.symm

private theorem symbolPhase_half_split (k : ℝ) :
    (∫ t in 0..Real.pi, (realSymbol t : ℂ) * phase k t) =
      (∫ t in 0..Real.pi, (positiveGreenRemainder t : ℂ) * phase k t) +
        (greenDenominatorSlope⁻¹ : ℝ) •
          (∫ t in 0..Real.pi, (dampedHalfModel t : ℂ) * phase k t) := by
  simp_rw [realSymbol_split, Complex.ofReal_add, Complex.ofReal_mul, add_mul, mul_assoc]
  rw [intervalIntegral.integral_add (intervalIntegrable_phase_mul positiveGreenRemainder_intervalIntegrable k)
    ((intervalIntegrable_phase_mul model_intervalIntegrable k).const_mul _),
    intervalIntegral.integral_const_mul, Complex.real_smul]

theorem greenDenominatorSlope_pos : 0 < greenDenominatorSlope := by
  have hlo : 0 < SchroederAtoms.radius := SeparableSize.radius_bounds.1
  have hhi : SchroederAtoms.radius < 1 / 5 := SeparableSize.radius_bounds.2
  unfold greenDenominatorSlope
  exact sqrt_pos.2 (by nlinarith)

theorem actualGreen_approximation :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℤ, k ≠ 0 →
      |SeparableSource.SchroederChildren.actualSkewGreen k -
        (((Real.pi : ℂ) / (1 + Complex.I * (k : ℂ))) ^ (1 / 2 : ℂ)).re /
          (Real.pi * greenDenominatorSlope)| ≤ C / |(k : ℝ)| := by
  obtain ⟨B, hB, hrem⟩ := positiveGreenRemainder_integral_le_inv
  let C := (B + greenDenominatorSlope⁻¹ * (2 * dampedHalfModel Real.pi)) / Real.pi
  have hs := greenDenominatorSlope_pos
  refine ⟨C, by unfold C dampedHalfModel; positivity, ?_⟩
  intro k hk
  have hk' : -(k : ℝ) ≠ 0 := neg_ne_zero.mpr (Int.cast_ne_zero.mpr hk)
  let R := ∫ t in 0..Real.pi, (positiveGreenRemainder t : ℂ) * phase k t
  let T := ∫ t in Ioi Real.pi, (dampedHalfModel t : ℂ) * phase k t
  have hR : ‖R‖ ≤ B / |(k : ℝ)| := by simpa [R, phase] using hrem (-(k : ℝ)) hk'
  have hT : ‖T‖ ≤ 2 * dampedHalfModel Real.pi / |(k : ℝ)| := by
    simpa [T, phase] using dampedHalfModel_tail_le_inv pi_pos hk'
  have hG := congrArg Complex.re (SeparableSource.SchroederChildren.actualSkewGreen_eq_fourier k)
  rw [Complex.ofReal_re, symbolPhase_real_half, symbolPhase_half_split, modelPhase_partial_eq] at hG
  rw [hG]
  change |(R + greenDenominatorSlope⁻¹ • (_ - T)).re / Real.pi - _| ≤ _
  rw [add_re, Complex.real_smul, mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, sub_re]
  simp only [Complex.ofReal_intCast]
  rw [show
      (R.re + greenDenominatorSlope⁻¹ *
        ((((Real.pi : ℂ) / (1 + Complex.I * (k : ℂ))) ^ (1 / 2 : ℂ)).re - T.re)) / Real.pi -
        (((Real.pi : ℂ) / (1 + Complex.I * (k : ℂ))) ^ (1 / 2 : ℂ)).re /
          (Real.pi * greenDenominatorSlope) =
      (R.re - greenDenominatorSlope⁻¹ * T.re) / Real.pi by simp only [div_eq_mul_inv, mul_inv]; ring]
  rw [abs_div, abs_of_pos pi_pos]
  have hr := (abs_re_le_norm R).trans hR
  have ht := (abs_re_le_norm T).trans hT
  have hn : |R.re - greenDenominatorSlope⁻¹ * T.re| ≤
      B / |(k : ℝ)| + greenDenominatorSlope⁻¹ * (2 * dampedHalfModel Real.pi / |(k : ℝ)|) := by
    calc
      _ ≤ |R.re| + |greenDenominatorSlope⁻¹ * T.re| := by
        simpa using abs_sub_le R.re 0 (greenDenominatorSlope⁻¹ * T.re)
      _ ≤ _ := by
        rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hs.le)]
        exact add_le_add hr (mul_le_mul_of_nonneg_left ht (inv_nonneg.mpr hs.le))
  refine (div_le_div_of_nonneg_right hn pi_pos.le).trans_eq ?_
  dsimp [C]
  ring

end SchroederWalk

namespace SeparableSource.SchroederChildren

theorem actualSkewGreen_neg (k : ℤ) : actualSkewGreen (-k) = actualSkewGreen k := by
  have h (l : ℤ) := congrArg Complex.re (actualSkewGreen_eq_fourier l)
  simp only [Complex.ofReal_re] at h
  rw [h, h, SchroederWalk.greenFourier_real_even]

theorem actualSkewGreen_scale_tendsto :
    Tendsto (fun n : ℕ => Real.sqrt (n : ℝ) * actualSkewGreen (n : ℤ)) atTop
      (𝓝 (1 / (SchroederWalk.greenDenominatorSlope * Real.sqrt (2 * Real.pi)))) := by
  let g := SchroederWalk.greenDenominatorSlope
  let model := fun k : ℝ => (((Real.pi : ℂ) / (1 + Complex.I * (k : ℂ))) ^ (1 / 2 : ℂ)).re /
    (Real.pi * g)
  obtain ⟨C, _, hbound⟩ := SchroederWalk.actualGreen_approximation
  have hs : 0 < g := SchroederWalk.greenDenominatorSlope_pos
  have hmodel : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ) * model n) atTop
      (𝓝 (Real.sqrt (Real.pi / 2) / (Real.pi * g))) := by
    convert (SchroederWalk.damped_model_scale_tendsto.comp tendsto_natCast_atTop_atTop).div_const
      (Real.pi * g) using 1
    funext n
    simp [model, mul_div_assoc, one_div]
  have hsmall : Tendsto (fun n : ℕ => C * (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
      tendsto_natCast_atTop_atTop)).const_mul C
  have herror : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ) * (actualSkewGreen (n : ℤ) - model n))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hsmall
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have h := hbound (k := (n : ℤ)) (by exact_mod_cast hn.ne')
    push_cast at h
    rw [abs_of_pos hn'] at h
    rw [norm_mul, norm_eq_abs, abs_of_nonneg (sqrt_nonneg _), norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left h (sqrt_nonneg _)).trans_eq ?_
    have he : Real.sqrt (n : ℝ) / n = (Real.sqrt (n : ℝ))⁻¹ := calc
      _ = Real.sqrt (n : ℝ) / (Real.sqrt (n : ℝ)) ^ 2 := by
        rw [sq_sqrt hn'.le]
      _ = _ := by field_simp [(sqrt_pos.2 hn').ne']
    calc
      _ = C * (Real.sqrt (n : ℝ) / n) := by ring
      _ = _ := by rw [he]
  have hl : Real.sqrt (Real.pi / 2) / (Real.pi * g) =
      1 / (g * Real.sqrt (2 * Real.pi)) := by
    have hh : 0 < Real.sqrt (2 * Real.pi) := sqrt_pos.2 (by positivity)
    have he : Real.sqrt (Real.pi / 2) * Real.sqrt (2 * Real.pi) = Real.pi := by
      rw [← sqrt_mul (by positivity : 0 ≤ Real.pi / 2),
        show Real.pi / 2 * (2 * Real.pi) = Real.pi ^ 2 by ring, sqrt_sq pi_pos.le]
    field_simp [hs.ne', hh.ne', Real.pi_ne_zero]
    simpa only [mul_comm Real.pi 2] using he
  rw [← hl]
  convert hmodel.add herror using 1
  · funext n
    ring
  · simp

end SeparableSource.SchroederChildren

end
end Item38_SchroederGreenSharp

section Item38_SchroederMarkedChildren

noncomputable section
open scoped ENNReal BigOperators
namespace SeparableSource.SchroederChildren

def markedProduct {α : Type*} (w y : α → ℝ≥0∞) (orders : List ℕ) : List α → ℝ≥0∞
  | [] => if orders = [] then 1 else 0
  | a :: rest => w a * markedProduct w y orders rest +
      match orders with
      | [] => 0
      | r :: rs => w a * y a ^ r * markedProduct w y rs rest

def orderMoments {α : Type*} (w y : α → ℝ≥0∞) (rs : List ℕ) : ℝ≥0∞ :=
  (rs.map (fun r => ∑' a, w a * y a ^ r)).prod

theorem marked_children_fixed {α : Type*} (w y : α → ℝ≥0∞) (hw : (∑' a,w a)=1)
    (n : ℕ) (orders : List ℕ) :
    (∑' f : Fin n → α, markedProduct w y orders (List.ofFn f)) =
      (n.choose orders.length : ℝ≥0∞)*orderMoments w y orders := by
  classical
  induction n generalizing orders with
  | zero =>
    cases orders <;> simp [markedProduct,orderMoments,tsum_fintype]
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => α)).tsum_eq]
    cases orders with
    | nil =>
      simp_rw [List.ofFn_succ,Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ,markedProduct,add_zero]
      rw [tsum_pair_weight w (fun f : Fin n → α => markedProduct w y [] (List.ofFn f)),hw,one_mul,ih]
      simp
    | cons r rs =>
      simp_rw [List.ofFn_succ,Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ,markedProduct]
      rw [tsum_add,tsum_pair_weight w (fun f : Fin n → α => markedProduct w y (r::rs) (List.ofFn f)),
        tsum_pair_weight (fun a => w a*y a^r) (fun f : Fin n → α => markedProduct w y rs (List.ofFn f)),
        hw,one_mul,ih,ih]
      simp only [orderMoments,List.map_cons,List.prod_cons,List.length_cons,Nat.choose_succ_succ,cast_add]
      ring

theorem critical_arity_coefficient {s : ℝ} (hs : 0<s) (hs' : s<1) (k : ℕ) (hk : 1≤k) :
    (∑' j : ℕ, ((j+k).choose k : ℝ)*s^(j+k-1)) = s^(k-1)/(1-s)^(k+1) := by
  have he (j : ℕ) : j+k-1 = j+(k-1) := by omega
  simp_rw [he,pow_add,← mul_assoc,tsum_mul_right]
  rw [tsum_choose_mul_geometric_of_norm_lt_one k (by simpa [norm_eq_abs,abs_of_pos hs] using hs')]
  ring

def actualChildWeight (t : FittingTree false) : ℝ≥0∞ := ofReal (boltzmannTreeWeight t)
def actualChildHits (x : ℤ) (t : FittingTree false) : ℝ≥0∞ := diagonalPointCount t.1.2.toPerm x

theorem actualChildWeight_normalized : (∑' t, actualChildWeight t) = 1 := by
  have hR : 0≤SchroederAtoms.radius := SeparableSize.radius_bounds.1.le
  have hs : 0 < SchroederAtoms.criticalMass := by
    unfold SchroederAtoms.criticalMass
    nlinarith [sq_sqrt (by norm_num : 0≤(2:ℝ)),sqrt_nonneg 2]
  simp only [actualChildWeight,boltzmannTreeWeight,ENNReal.ofReal_div_of_pos hs,ofReal_pow hR]
  rw [show (∑' t : FittingTree false, ofReal SchroederAtoms.radius ^ t.1.1 /
        ofReal SchroederAtoms.criticalMass) =
      (∑' t : FittingTree false, ofReal SchroederAtoms.radius ^ t.1.1) /
        ofReal SchroederAtoms.criticalMass by simp only [div_eq_mul_inv,ENNReal.tsum_mul_right],
      tsum_fittingTree_weight false]
  exact ENNReal.div_self (ENNReal.ofReal_ne_zero_iff.mpr hs) ofReal_ne_top

theorem marked_actual_children (n : ℕ) (orders : List ℕ) (x : ℤ) :
    (∑' f : Fin n → FittingTree false, markedProduct actualChildWeight (actualChildHits x) orders (List.ofFn f)) =
      (n.choose orders.length : ℝ≥0∞) * orderMoments actualChildWeight (actualChildHits x) orders :=
  marked_children_fixed _ _ actualChildWeight_normalized _ _

end SeparableSource.SchroederChildren

end
end Item38_SchroederMarkedChildren

section Item38_SchroederDirectPowers

noncomputable section
open scoped ENNReal BigOperators
namespace SeparableSource.SchroederChildren

def selection (rs : List ℕ) : List ℕ → ℕ
  | [] => if rs=[] then 1 else 0
  | y::ys => selection rs ys + match rs with
      | [] => 0
      | r::tail => y^r * selection tail ys

@[simp] theorem selection_empty (ys : List ℕ) : selection [] ys = 1 := by
  induction ys <;> simp [selection, *]

def splitTwo (ys : List ℕ) := 2*selection [1,1] ys
def splitThree (ys : List ℕ) := 3*(selection [1,2] ys + selection [2,1] ys) + 6*selection [1,1,1] ys
def splitFour (ys : List ℕ) :=
  4*(selection [1,3] ys + selection [3,1] ys) + 6*selection [2,2] ys +
  12*(selection [1,1,2] ys + selection [1,2,1] ys + selection [2,1,1] ys) +
  24*selection [1,1,1,1] ys

theorem direct_power_splits (ys : List ℕ) :
    ys.sum = selection [1] ys ∧
    ys.sum^2 = selection [2] ys + splitTwo ys ∧
    ys.sum^3 = selection [3] ys + splitThree ys ∧
    ys.sum^4 = selection [4] ys + splitFour ys := by
  induction ys with
  | nil => decide
  | cons a ys ih =>
    obtain ⟨h₁,h₂,h₃,h₄⟩ := ih
    simp only [splitTwo,splitThree,splitFour] at *
    simp only [List.sum_cons,selection,selection_empty,pow_one,mul_one]
    refine ⟨by rw [h₁]; omega, ?_, ?_, ?_⟩
    · rw [add_sq,h₂,h₁]
      ring
    · rw [show (a+ys.sum)^3=a^3+3*a^2*ys.sum+3*a*ys.sum^2+ys.sum^3 by ring,h₃,h₂,h₁]
      ring
    · rw [show (a+ys.sum)^4=a^4+4*a^3*ys.sum+6*a^2*ys.sum^2+4*a*ys.sum^3+ys.sum^4 by ring,h₄,h₃,h₂,h₁]
      ring

theorem selection_one_order (r : ℕ) (ys : List ℕ) :
    selection [r] ys = (ys.map (fun y => y^r)).sum := by
  induction ys with
  | nil => simp [selection]
  | cons a ys ih => simp only [selection,selection_empty,mul_one,ih,List.map_cons,List.sum_cons]; omega

theorem markedProduct_eq_selection {α : Type*} (w : α → ℝ≥0∞) (y : α → ℕ) (rs : List ℕ) (ts : List α) :
    markedProduct w (fun t => (y t:ℝ≥0∞)) rs ts =
      (ts.map w).prod*(selection rs (ts.map y):ℝ≥0∞) := by
  induction ts generalizing rs with
  | nil => cases rs <;> simp [markedProduct,selection]
  | cons a ts ih =>
    cases rs with
    | nil => simp [markedProduct,ih]
    | cons r rs =>
      simp only [markedProduct,ih,List.map_cons,List.prod_cons,selection,cast_add,Nat.cast_mul,cast_pow]
      ring

end SeparableSource.SchroederChildren

end
end Item38_SchroederDirectPowers

section Item38_SchroederArity

noncomputable section
open scoped ENNReal BigOperators Classical
namespace SeparableSource.SchroederChildren

abbrev DirectFamily := Σ n : ℕ, Fin (n+2) → FittingTree false

private theorem negative_fits (a : PackedTree) : Fits false a ↔
    a.2.leftIndecomposable ∧ rootKind a.2 ≠ some true := by
  cases h : rootKind a.2 with
  | none => simp [Fits,h]
  | some v => cases v <;> simp [Fits,h]

private def familyNode : DirectFamily → NodeData true
  | ⟨n,f⟩ => {
      children := (List.ofFn f).map val
      arity := by simp
      alternating := by
        intro a ha
        obtain ⟨t,_,rfl⟩ := List.mem_map.mp ha
        exact (negative_fits t.1).mp t.2 }

private theorem familyNode_bijective : Function.Bijective familyNode := by
  constructor
  · rintro ⟨n,f⟩ ⟨m,g⟩ h
    have hc := congrArg NodeData.children h
    change (List.ofFn f).map val = (List.ofFn g).map val at hc
    have hnm := congrArg List.length hc
    simp only [List.length_map,List.length_ofFn] at hnm
    obtain rfl : n=m := by omega
    have hfg := List.map_injective_iff.mpr val_injective hc
    obtain rfl := List.ofFn_injective hfg
    rfl
  · intro a
    let ls := a.children.attachWith (Fits false) (fun t ht => (negative_fits t).mpr (a.alternating t ht))
    have he : ls.length - 2 + 2 = ls.length := by
      have ht : 2≤ls.length := by simpa [ls] using a.arity
      omega
    let f (i : Fin (ls.length-2+2)) := ls.get (Fin.cast he i)
    refine ⟨⟨ls.length-2,f⟩,NodeData.ext ?_⟩
    have heq : List.ofFn f = ls := by
      exact (List.ofFn_congr he f).trans (List.ofFn_get ls)
    change (List.ofFn f).map val = _
    rw [heq]
    simp [ls]

def directFamilyEquiv : DirectFamily ≃ CanonicalRoot true :=
  (ofBijective familyNode familyNode_bijective).trans (nodeEquiv true).symm

theorem directFamily_children (n : ℕ) (f : Fin (n+2) → FittingTree false) :
    (nodeEquiv true (directFamilyEquiv ⟨n,f⟩)).children = (List.ofFn f).map val := by
  change (nodeEquiv true ((nodeEquiv true).symm (familyNode ⟨n,f⟩))).children = _
  rw [Equiv.apply_symm_apply]
  rfl

theorem directFamily_size (n : ℕ) (f : Fin (n+2) → FittingTree false) :
    (directFamilyEquiv ⟨n,f⟩).1.1 = ∑ i,(f i).1.1 := by
  rw [← nodeEquiv_size true (directFamilyEquiv ⟨n,f⟩),directFamily_children,List.map_map,
    List.map_ofFn,List.sum_ofFn]
  rfl

theorem directFamily_real_weight (n : ℕ) (f : Fin (n+2) → FittingTree false) :
    SchroederAtoms.radius^((directFamilyEquiv ⟨n,f⟩).1.1) / SchroederAtoms.criticalMass =
      SchroederAtoms.criticalMass^(n+1) * ∏ i,boltzmannTreeWeight (f i) := by
  have hs : 0<SchroederAtoms.criticalMass := by
    unfold SchroederAtoms.criticalMass
    nlinarith [sq_sqrt (by norm_num : 0≤(2:ℝ)),sqrt_nonneg 2]
  rw [directFamily_size]
  simp only [boltzmannTreeWeight,Finset.prod_div_distrib,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin,← Finset.prod_pow_eq_pow_sum]
  field_simp
  ring

end SeparableSource.SchroederChildren

end
end Item38_SchroederArity

section Item38_SchroederDirectTerms

noncomputable section
open scoped ENNReal BigOperators Classical
namespace SeparableSource.SchroederChildren

def childCounts (x : ℤ) (t : CanonicalRoot true) : List ℕ :=
  (orderedChildren t).map (fun a => diagonalPointCount a.2.toPerm x)

private theorem sum_child_powers (t : CanonicalRoot true) (x : ℤ) (r : ℕ) :
    (∑ i : Fin (orderedChildren t).length,
      (diagonalPointCount ((orderedChildren t)[i]).2.toPerm x : ℝ≥0∞)^r) =
      (selection [r] (childCounts x t):ℝ≥0∞) := by
  rw [selection_one_order,childCounts,List.map_map,← List.ofFn_getElem_eq_map,List.sum_ofFn]
  push_cast
  simp only [comp_apply,cast_pow,Fin.getElem_fin]

private theorem directCount_eq_children (t : CanonicalRoot true) (x : ℤ) :
    diagonalPointCount t.1.2.toPerm x = (childCounts x t).sum := by
  have h := pointPowerToll_one_eq_childToll t x
  rw [childToll_pointPower_eq_sum] at h
  simp only [nodeChildTarget,if_true] at h
  rw [sum_child_powers,selection_one_order] at h
  have he : (diagonalPointCount t.1.2.toPerm x:ℝ≥0∞) = ((childCounts x t).sum:ℝ≥0∞) := by
    simpa [pointPowerToll,asFitting] using h
  exact_mod_cast he

abbrev TermList := List (List ℕ × ℕ)

def directTerms : ℕ → TermList
  | 2 => [([1,1],2)]
  | 3 => [([1,2],3),([2,1],3),([1,1,1],6)]
  | 4 => [([1,3],4),([3,1],4),([2,2],6),([1,1,2],12),([1,2,1],12),([2,1,1],12),([1,1,1,1],24)]
  | _ => []

def evalTerms (ls : TermList) (U : List ℕ → ℝ≥0∞) : ℝ≥0∞ :=
  (ls.map (fun p => U p.1 * p.2)).sum

theorem directLocal_eq_terms {r : ℕ} (hr : 2≤r) (hr' : r≤4) (t : CanonicalRoot true) (x : ℤ) :
    localPointSplitToll r true (asFitting t) x =
      evalTerms (directTerms r) (fun rs => selection rs (childCounts x t)) := by
  let ys := childCounts x t
  rw [localPointSplitToll_direct_root,sum_child_powers,directCount_eq_children]
  change (ys.sum:ℝ≥0∞)^r - (selection [r] ys:ℝ≥0∞) = _
  obtain ⟨_,h₂,h₃,h₄⟩ := direct_power_splits ys
  interval_cases r
  all_goals
    rw [← cast_pow]
    first | rw [h₂] | rw [h₃] | rw [h₄]
    rw [cast_add,ENNReal.add_sub_cancel_left (by simp)]
    simp only [directTerms,evalTerms,splitTwo,splitThree,splitFour,List.map_cons,List.map_nil,List.sum_cons,
      List.sum_nil,cast_add,Nat.cast_mul,cast_ofNat,ys,add_zero]
    ring

theorem tsum_evalTerms {α : Type*} (w : α → ℝ≥0∞) (U : α → List ℕ → ℝ≥0∞) (ls : TermList) :
    (∑' t, w t * evalTerms ls (U t)) = evalTerms ls (fun rs => ∑' t, w t*U t rs) := by
  induction ls with
  | nil => simp [evalTerms]
  | cons p ls ih =>
    have hc (u : List ℕ → ℝ≥0∞) : evalTerms (p::ls) u = u p.1*p.2 + evalTerms ls u := rfl
    simp_rw [hc,mul_add,← mul_assoc,tsum_add,ENNReal.tsum_mul_right,ih]

end SeparableSource.SchroederChildren

end
end Item38_SchroederDirectTerms

section Item38_SchroederDirectMean

noncomputable section
open scoped ENNReal BigOperators
namespace SeparableSource.SchroederChildren

private theorem omit_zero_prefix (f : ℕ → ℝ≥0∞) (m : ℕ) (hz : ∀ j < m, f j=0) :
    ∑' j, f j = ∑' j, f (j+m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ih (fun j hj => hz j (by omega)),tsum_eq_zero_add' (f:=fun j => f (j+m)) summable]
    simp only [zero_add,hz m (by omega)]
    apply tsum_congr
    intro j
    congr 1
    omega

theorem two_or_more_arity_sum {s : ℝ} (hs : 0<s) (hs' : s<1) (k : ℕ) (hk : 2≤k) :
    (∑' n : ℕ, ofReal s^(n+1) * ((n+2).choose k : ℝ≥0∞)) =
      ofReal (s^(k-1)/(1-s)^(k+1)) := by
  let f (n : ℕ) : ℝ≥0∞ := ofReal s^(n+1)*((n+2).choose k : ℝ≥0∞)
  change ∑' n, f n = _
  have hz : ∀ n<k-2, f n=0 := by
    intro n hn'
    simp [f,Nat.choose_eq_zero_of_lt (show n+2<k by omega)]
  rw [omit_zero_prefix f (k-2) hz, ← critical_arity_coefficient hs hs' k (by omega)]
  let g (j : ℕ) : ℝ := ((j+k).choose k:ℝ)*s^(j+k-1)
  have hsum : Summable g := by
    have h := (hasSum_choose_mul_geometric_of_norm_lt_one k (r:=s) (by simpa [norm_eq_abs,abs_of_pos hs] using hs')).summable.mul_right (s^(k-1))
    refine h.congr fun j => ?_
    dsimp [g]
    rw [show j+k-1=j+(k-1) by omega,pow_add]
    ring
  rw [ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hsum]
  apply tsum_congr
  intro j
  dsimp [f]
  rw [show j+(k-2)+1=j+k-1 by omega,show j+(k-2)+2=j+k by omega]
  rw [ofReal_mul (by positivity),ofReal_pow hs.le]
  simp [mul_comm]

def directSelectedMean (rs : List ℕ) (x : ℤ) : ℝ≥0∞ :=
  ∑' n : ℕ, ofReal SchroederAtoms.criticalMass^(n+1) *
    ∑' t : Fin (n+2) → FittingTree false, markedProduct actualChildWeight (actualChildHits x) rs (List.ofFn t)

theorem directSelectedMean_eq (rs : List ℕ) (hrs : 2≤rs.length) (x : ℤ) :
    directSelectedMean rs x =
      ofReal (SchroederAtoms.criticalMass^(rs.length-1) /
        (1-SchroederAtoms.criticalMass)^(rs.length+1)) * orderMoments actualChildWeight (actualChildHits x) rs := by
  have hs : 0<SchroederAtoms.criticalMass ∧ SchroederAtoms.criticalMass<1 := by
    unfold SchroederAtoms.criticalMass
    constructor <;> nlinarith [sq_sqrt (by norm_num : 0≤(2:ℝ)),sqrt_pos.2 (by norm_num : 0<(2:ℝ))]
  unfold directSelectedMean
  simp_rw [marked_actual_children,← mul_assoc,ENNReal.tsum_mul_right,two_or_more_arity_sum hs.1 hs.2 _ hrs]

end SeparableSource.SchroederChildren

end
end Item38_SchroederDirectMean

section Item38_SchroederDirectSource

noncomputable section
open scoped BigOperators Classical ENNReal
namespace SeparableSource.SchroederChildren

private theorem family_point_weights (n : ℕ) (f : Fin (n+2) → FittingTree false) :
    ofReal (boltzmannTreeWeight (asFitting (directFamilyEquiv ⟨n,f⟩))) =
      ofReal SchroederAtoms.criticalMass^(n+1) * ((List.ofFn f).map actualChildWeight).prod := by
  have hs : 0≤SchroederAtoms.criticalMass := by
    unfold SchroederAtoms.criticalMass
    nlinarith [sq_sqrt (by norm_num : 0≤(2:ℝ)),sqrt_nonneg 2]
  change ofReal (SchroederAtoms.radius ^ (directFamilyEquiv ⟨n,f⟩).1.1 / SchroederAtoms.criticalMass) = _
  rw [directFamily_real_weight,ofReal_mul (pow_nonneg hs _),ofReal_pow hs,
    ENNReal.ofReal_prod_of_nonneg (fun i _ => boltzmannTreeWeight_nonneg (f i)),List.map_ofFn,List.prod_ofFn]
  rfl

private theorem family_point_counts (n : ℕ) (f : Fin (n+2) → FittingTree false) (x : ℤ) :
    childCounts x (directFamilyEquiv ⟨n,f⟩) =
      (List.ofFn f).map (fun t => diagonalPointCount t.1.2.toPerm x) := by
  have hc : orderedChildren (directFamilyEquiv ⟨n,f⟩) = (List.ofFn f).map val :=
    directFamily_children n f
  simp only [childCounts,hc,List.map_map]
  rfl

theorem root_selection_mean (rs : List ℕ) (x : ℤ) :
    (∑' t : CanonicalRoot true, ofReal (boltzmannTreeWeight (asFitting t)) *
       (selection rs (childCounts x t):ℝ≥0∞)) = directSelectedMean rs x := by
  unfold directSelectedMean
  rw [← directFamilyEquiv.tsum_eq,tsum_sigma']
  apply tsum_congr
  intro n
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro f
  rw [family_point_weights,family_point_counts]
  change _ = ofReal SchroederAtoms.criticalMass^(n+1) *
     markedProduct actualChildWeight (fun t : FittingTree false => (diagonalPointCount t.1.2.toPerm x : ℝ≥0∞)) rs (List.ofFn f)
  rw [markedProduct_eq_selection,mul_assoc]

theorem directPointSplitMean_eq_terms {r : ℕ} (hr : 2≤r) (hr' : r≤4) (x : ℤ) :
    directPointSplitMean r x = evalTerms (directTerms r) (fun rs =>
      ofReal (SchroederAtoms.criticalMass^(rs.length-1)/(1-SchroederAtoms.criticalMass)^(rs.length+1)) *
        orderMoments actualChildWeight (actualChildHits x) rs) := by
  unfold directPointSplitMean
  simp_rw [directLocal_eq_terms hr hr']
  rw [tsum_evalTerms]
  simp_rw [root_selection_mean]
  unfold evalTerms
  congr 1
  apply List.map_congr_left
  intro p hp
  have hp' : 2≤p.1.length := by
    have hall : (directTerms r).all (fun q => decide (2 ≤ q.1.length)) = true := by
      interval_cases r <;> decide
    exact of_decide_eq_true ((List.all_eq_true.mp hall) p hp)
  exact congrArg (fun z : ℝ≥0∞ => z * (p.2 : ℝ≥0∞)) (directSelectedMean_eq p.1 hp' x)

end SeparableSource.SchroederChildren

end
end Item38_SchroederDirectSource

section Item38_SchroederSplitConstants

noncomputable section
open scoped ENNReal

namespace SeparableSource.SchroederChildren

def momentArityWeight (m : ℕ) : ℝ :=
  SchroederAtoms.criticalMass ^ (m - 1) / (1 - SchroederAtoms.criticalMass) ^ (m + 1)

theorem momentArityWeight_pos (m : ℕ) : 0 < momentArityWeight m := by
  have hM : 0 < SchroederAtoms.criticalMass := by
    unfold SchroederAtoms.criticalMass
    nlinarith [sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), sqrt_nonneg 2]
  have hGap : 0 < 1 - SchroederAtoms.criticalMass := by
    unfold SchroederAtoms.criticalMass
    linarith [sqrt_pos.2 (show (0 : ℝ) < 2 by norm_num)]
  unfold momentArityWeight
  positivity

private abbrev childMoment (r : ℕ) (x : ℤ) : ℝ≥0∞ :=
  meanToll (pointPowerToll r) false x

private def splitEvaluation (r : ℕ) (x : ℤ) : ℝ≥0∞ :=
  evalTerms (directTerms r) (fun rs =>
    ofReal (momentArityWeight rs.length) * (rs.map (fun j => childMoment j x)).prod)

private theorem pick_order_moments (r : ℕ) (x : ℤ) :
    evalTerms (directTerms r) (fun rs =>
      ofReal (SchroederAtoms.criticalMass ^ (rs.length - 1) /
        (1 - SchroederAtoms.criticalMass) ^ (rs.length + 1)) *
      orderMoments actualChildWeight (actualChildHits x) rs) = splitEvaluation r x := rfl

private theorem splitEvaluation_two (x : ℤ) :
    splitEvaluation 2 x =
      ofReal (2 * momentArityWeight 2) * childMoment 1 x ^ 2 := by
  rw [ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num [splitEvaluation, directTerms, evalTerms]
  ring

private theorem splitEvaluation_three (x : ℤ) :
    splitEvaluation 3 x =
      ofReal (6 * momentArityWeight 2) * childMoment 1 x * childMoment 2 x +
      ofReal (6 * momentArityWeight 3) * childMoment 1 x ^ 3 := by
  simp only [ofReal_mul (by norm_num : (0 : ℝ) ≤ 6)]
  norm_num [splitEvaluation, directTerms, evalTerms]
  ring

private theorem splitEvaluation_four (x : ℤ) :
    splitEvaluation 4 x =
      ofReal (8 * momentArityWeight 2) * childMoment 1 x * childMoment 3 x +
      ofReal (6 * momentArityWeight 2) * childMoment 2 x ^ 2 +
      ofReal (36 * momentArityWeight 3) * childMoment 1 x ^ 2 * childMoment 2 x +
      ofReal (24 * momentArityWeight 4) * childMoment 1 x ^ 4 := by
  simp only [ofReal_mul (by norm_num : (0 : ℝ) ≤ 8),
    ofReal_mul (by norm_num : (0 : ℝ) ≤ 6),
    ofReal_mul (by norm_num : (0 : ℝ) ≤ 36),
    ofReal_mul (by norm_num : (0 : ℝ) ≤ 24)]
  norm_num [splitEvaluation, directTerms, evalTerms]
  ring

private theorem directPointSplitMean_eq_evaluation
    {r : ℕ} (hr : 2 ≤ r) (hr' : r ≤ 4) (x : ℤ) :
    directPointSplitMean r x = splitEvaluation r x :=
  (directPointSplitMean_eq_terms hr hr' x).trans (pick_order_moments r x)

theorem directPointSplitMean_two (x : ℤ) :
    directPointSplitMean 2 x = ofReal (2 * momentArityWeight 2) * childMoment 1 x ^ 2 :=
  (directPointSplitMean_eq_evaluation (r := 2) (by decide) (by decide) x).trans (splitEvaluation_two x)

theorem directPointSplitMean_three (x : ℤ) :
    directPointSplitMean 3 x =
      ofReal (6 * momentArityWeight 2) * childMoment 1 x * childMoment 2 x +
      ofReal (6 * momentArityWeight 3) * childMoment 1 x ^ 3 :=
  (directPointSplitMean_eq_evaluation (r := 3) (by decide) (by decide) x).trans (splitEvaluation_three x)

theorem directPointSplitMean_four (x : ℤ) :
    directPointSplitMean 4 x =
      ofReal (8 * momentArityWeight 2) * childMoment 1 x * childMoment 3 x +
      ofReal (6 * momentArityWeight 2) * childMoment 2 x ^ 2 +
      ofReal (36 * momentArityWeight 3) * childMoment 1 x ^ 2 * childMoment 2 x +
      ofReal (24 * momentArityWeight 4) * childMoment 1 x ^ 4 :=
  (directPointSplitMean_eq_evaluation (r := 4) (by decide) (by decide) x).trans (splitEvaluation_four x)

end SeparableSource.SchroederChildren

end
end Item38_SchroederSplitConstants

section Item38_SchroederMomentConstants

noncomputable section
open Filter
open scoped ENNReal Topology

namespace SeparableSource.SchroederChildren

def actualGreenMomentConstant : ℝ :=
  1 / (SchroederWalk.greenDenominatorSlope * Real.sqrt (2 * Real.pi))

theorem actualGreenMomentConstant_pos : 0 < actualGreenMomentConstant := by
  unfold actualGreenMomentConstant
  positivity [SchroederWalk.greenDenominatorSlope_pos]

theorem actualGreenMoment_normalization :
    2 * momentArityWeight 2 * actualGreenMomentConstant * occupationMomentConstant = 1 := by
  have hArity : 2 * momentArityWeight 2 = killingSlope := by
    unfold momentArityWeight killingSlope
    norm_num [mul_div_assoc]
  have hK : 0 < killingSlope := by
    rw [← hArity]
    exact mul_pos (by norm_num) (momentArityWeight_pos 2)
  have hSqrt : Real.sqrt (2 / Real.pi) * Real.pi = Real.sqrt (2 * Real.pi) := by
    calc
      _ = Real.sqrt (2 / Real.pi) * Real.sqrt (Real.pi ^ 2) := by rw [sqrt_sq pi_pos.le]
      _ = Real.sqrt (2 * Real.pi) := by
        rw [← sqrt_mul (by positivity : 0 ≤ (2 : ℝ) / Real.pi)]
        rw [pow_two, ← mul_assoc, div_mul_cancel₀ _ Real.pi_ne_zero]
  have hTail : 4 * Real.pi * SchroederSkewTail.skewTailCoefficient =
      SchroederWalk.greenDenominatorSlope * Real.sqrt (2 * Real.pi) := by
    unfold SchroederSkewTail.skewTailCoefficient SeparableSize.singularCoefficient
    change 4 * Real.pi * (Real.sqrt (2 / Real.pi) * (SchroederWalk.greenDenominatorSlope / 4)) = _
    rw [← hSqrt]
    ring
  rw [hArity]
  unfold occupationMomentConstant actualGreenMomentConstant
  rw [hTail]
  have hDen : 0 < SchroederWalk.greenDenominatorSlope * Real.sqrt (2 * Real.pi) := by
    positivity [SchroederWalk.greenDenominatorSlope_pos]
  set Z := SchroederWalk.greenDenominatorSlope * Real.sqrt (2 * Real.pi)
  calc
    _ = (killingSlope / killingSlope) * (Z / Z) := by ring
    _ = 1 := by rw [div_self hK.ne', div_self hDen.ne', one_mul]

private theorem excludes_cowan_of_actual_split_identities
    (hD₂ : ∀ x, directPointSplitMean 2 x =
      ofReal (2 * momentArityWeight 2) * rawMean 1 x ^ 2)
    (hD₃ : ∀ x, directPointSplitMean 3 x =
      ofReal (6 * momentArityWeight 2) * rawMean 1 x * rawMean 2 x +
      ofReal (6 * momentArityWeight 3) * rawMean 1 x ^ 3)
    (hD₄ : ∀ x, directPointSplitMean 4 x =
      ofReal (8 * momentArityWeight 2) * rawMean 1 x * rawMean 3 x +
      ofReal (6 * momentArityWeight 2) * rawMean 2 x ^ 2 +
      ofReal (36 * momentArityWeight 3) * rawMean 1 x ^ 2 * rawMean 2 x +
      ofReal (24 * momentArityWeight 4) * rawMean 1 x ^ 4) :
    Tendsto (fun n : ℕ => log n * q n 0) atTop (𝓝 0) ∧ ¬PositiveLogLaw ∧ ¬ExactLogLaw :=
  excludes_cowan_of_split_moment_identities (momentArityWeight 2) (momentArityWeight 3)
    (momentArityWeight 4) actualGreenMomentConstant (momentArityWeight_pos 2)
    (momentArityWeight_pos 3).le (momentArityWeight_pos 4).le actualGreenMomentConstant_pos
    actualSkewGreen_neg actualSkewGreen_scale_tendsto actualGreenMoment_normalization hD₂ hD₃ hD₄

theorem cowan_diagonal_log_laws_disproved :
    Tendsto (fun n : ℕ => log n * q n 0) atTop (𝓝 0) ∧ ¬PositiveLogLaw ∧ ¬ExactLogLaw :=
  excludes_cowan_of_actual_split_identities directPointSplitMean_two
    directPointSplitMean_three directPointSplitMean_four

end SeparableSource.SchroederChildren

end
end Item38_SchroederMomentConstants

theorem OMA.disproof : ¬ (type_of% @OMA.S_cowan_separable_derangements_logarithmic_law.main) :=
  SeparableSource.SchroederChildren.cowan_diagonal_log_laws_disproved.2.1
