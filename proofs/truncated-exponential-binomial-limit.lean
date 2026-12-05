import OMAStatements.S_truncated_exponential_binomial_limit
import Mathlib

/-!
# The truncated-exponential binomial sum in MathOverflow 490122

Hrishikesh Huilgolkar. We first prove the needed Laguerre orthogonality
directly by computing the exponential moments of its finite polynomial.
https://mathoverflow.net/questions/490122/
-/

namespace TruncatedExponentialLimit
open Filter Finset MeasureTheory Polynomial Set
open scoped Topology RealInnerProductSpace

noncomputable section

def source (n : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ range n, (-1:ℝ)^(i+1) * n.choose (i+1) / (i+1) *
    ((∑ m ∈ range (i+2), x^((m:ℤ)-(i+1)) / m.factorial) - 1)

private lemma signed_choose (n j : ℕ) :
    ∑ i∈range (n+1), ((-1:ℝ)^i * n.choose i) * (i+j).choose j =
      (-1:ℝ)^n * j.choose n := by
  let A : ℝ[X] := 1+X
  have h : ∑ i∈range (n+1), C ((-1:ℝ)^i * n.choose i) * A^(i+j) =
      C ((-1:ℝ)^n) * (A^j * X^n) := by
    have hh := add_pow (-A) 1 n
    simp only [one_pow,mul_one] at hh
    have hlin : -A+1 = C (-1:ℝ)*X := by simp [A]
    rw [hlin,mul_pow] at hh
    rw [←mul_assoc, mul_comm (C ((-1:ℝ)^n)) (A^j), mul_assoc, map_pow, hh,Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    rw [pow_add, map_mul,map_pow,map_natCast,neg_eq_neg_one_mul A,mul_pow, map_neg,map_one]
    ring
  apply_fun (fun P : ℝ[X] => P.coeff j) at h
  simp only [finsetSum_coeff,coeff_C_mul, A, coeff_one_add_X_pow, coeff_mul_X_pow'] at h
  by_cases hnj : n≤j
  · simpa [hnj,Nat.choose_symm hnj] using h
  · simpa [hnj,Nat.choose_eq_zero_of_lt (by omega : j<n)] using h

private abbrev μ : Measure ℝ := volume.restrict (Ioi 0)
private lemma expMoment_int (j : ℕ) :
    Integrable (fun t : ℝ => Real.exp (-t)*t^j) μ := by
  simpa [Real.rpow_natCast,IntegrableOn,μ] using Real.GammaIntegral_convergent (s:=(j:ℝ)+1) (by positivity)

private lemma expMoment (j : ℕ) :
    (∫ t : ℝ, Real.exp (-t)*t^j ∂μ) = j.factorial := by
  simpa [Real.rpow_natCast] using
    (Real.Gamma_eq_integral (s:=(j:ℝ)+1) (by positivity)).symm.trans (Real.Gamma_nat_eq_factorial j)

private lemma expPoly_int (P : ℝ[X]) :
    Integrable (fun t : ℝ => Real.exp (-t)*P.eval t) μ := by
  induction P using Polynomial.induction_on' with
  | add f g hf hg => simpa [mul_add,Pi.add_def] using hf.add hg
  | monomial j a => simpa [eval_monomial,mul_left_comm,mul_comm,mul_assoc] using
      (expMoment_int j).const_mul a

private def moment : ℝ[X] →ₗ[ℝ] ℝ where
  toFun P := ∫ t : ℝ, Real.exp (-t)*P.eval t ∂μ
  map_add' a b := by simp only [eval_add,mul_add]; exact integral_add (expPoly_int a) (expPoly_int b)
  map_smul' a P := by simp [mul_left_comm,integral_const_mul]

private lemma moment_monomial (j : ℕ) (c : ℝ) :
    moment (monomial j c) = c*j.factorial := by
  change (∫ t : ℝ, Real.exp (-t)*(monomial j c).eval t ∂μ)=_
  simp only [eval_monomial, mul_left_comm (Real.exp _) c, integral_const_mul,expMoment]

def coefficient (n i : ℕ) : ℝ := (-1:ℝ)^i*n.choose i/i.factorial
def laguerre (n : ℕ) : ℝ[X] :=
  ∑ i∈range (n+1), monomial i (coefficient n i)

private lemma moment_lag_mono (n j : ℕ) (b : ℝ) :
    moment (laguerre n * monomial j b) =
      (b*(j.factorial:ℝ)) * ((-1:ℝ)^n * j.choose n) := by
  simp only [laguerre,Finset.sum_mul,map_sum,monomial_mul_monomial,moment_monomial]
  rw [←signed_choose,Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  have fac : ((i+j).choose j : ℝ)* i.factorial * j.factorial = (i+j).factorial := by
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial i j
  have hfi : (i.factorial:ℝ)≠0 := by positivity
  rw [←fac]
  unfold coefficient
  field_simp

private lemma moment_pair_aux (n m : ℕ) (hm : m≤n) :
    moment (laguerre n * laguerre m) = if n=m then 1 else 0 := by
  change moment (laguerre n * ∑ i∈range (m+1), monomial i (coefficient m i)) = _
  rw [Finset.mul_sum,map_sum]
  simp_rw [moment_lag_mono]
  by_cases h : m=n
  · subst m
    rw [sum_range_succ, sum_eq_zero (fun i hi => by
      rw [Nat.choose_eq_zero_of_lt (mem_range.mp hi)]; simp)]
    simp only [coefficient, Nat.choose_self,Nat.cast_one, mul_one,zero_add]
    rw [div_mul_cancel₀ _ (by positivity),←mul_pow]
    simp
  · rw [if_neg (Ne.symm h)]
    apply sum_eq_zero
    intro i hi
    rw [Nat.choose_eq_zero_of_lt (by have := mem_range.mp hi; omega : i<n)]
    simp

theorem laguerre_orthogonality (n m : ℕ) :
    (∫ t : ℝ in Ioi 0, Real.exp (-t)*(laguerre n).eval t*(laguerre m).eval t) =
      if n=m then 1 else 0 := by
  have pair : moment (laguerre n*laguerre m) = if n=m then 1 else 0 := by
    rcases le_total m n with h | h
    · exact moment_pair_aux _ _ h
    · rw [mul_comm,moment_pair_aux _ _ h]
      by_cases e : n=m <;> simp [e,Ne.symm]
  simpa [moment,mul_assoc] using pair

private def halfExp (t : ℝ) := Real.exp (-t/2)
private lemma hExp_sq (t : ℝ) : halfExp t * halfExp t = Real.exp (-t) := by
  rw [halfExp,←Real.exp_add]
  congr 1
  ring

private lemma poly_mem (P : ℝ[X]) : MemLp (fun t => halfExp t*P.eval t) 2 μ := by
  apply (memLp_two_iff_integrable_sq (by apply Continuous.aestronglyMeasurable; unfold halfExp; fun_prop)).mpr
  convert! expPoly_int (P*P) using 1
  ext t
  rw [eval_mul,←hExp_sq]
  ring

private def hilbLag (n : ℕ) : Lp ℝ 2 μ :=
  (poly_mem (laguerre n)).toLp _

private lemma inner_integral {f g : ℝ→ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    inner ℝ (hf.toLp f) (hg.toLp g) = ∫ t, f t*g t ∂μ := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with t ft gt
  simp [ft,gt,mul_comm]

theorem hilbLag_orthonormal : Orthonormal ℝ hilbLag := by
  rw [orthonormal_iff_ite]
  intro n m
  rw [hilbLag,hilbLag,inner_integral,←laguerre_orthogonality]
  apply integral_congr_ae
  filter_upwards with t
  rw [←hExp_sq]
  ring

theorem laguerre_coefficients_vanish {f : ℝ→ℝ} (hf : MemLp f 2 μ) :
    Tendsto (fun n => ∫ t, halfExp t * (laguerre n).eval t * f t ∂μ) atTop (𝓝 0) := by
  let g := hf.toLp f
  have hh := (hilbLag_orthonormal.inner_products_summable g).tendsto_atTop_zero
  have ha := Real.continuous_sqrt.continuousAt.tendsto.comp hh
  have hnorm : Tendsto (fun n => ‖inner ℝ (hilbLag n) g‖) atTop (𝓝 0) := by
    simpa [Function.comp_def,Real.sqrt_sq_eq_abs] using ha
  have h := tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
  simpa only [hilbLag,g,inner_integral] using h

def weight (x t : ℝ) : ℝ :=
  if t≤1 then (Real.exp t - 1)/t else (Real.exp (1+(1-x)*(t-1))-1)/t

private lemma weight_bound {x t : ℝ} (hx : 1≤x) (ht : 0<t) :
    |weight x t|≤ Real.exp 1 := by
  unfold weight
  split_ifs with h
  · have he : 0≤Real.exp t - 1 := sub_nonneg.mpr (Real.one_le_exp ht.le)
    rw [abs_of_nonneg (div_nonneg he ht.le),div_le_iff₀ ht]
    have hh := Real.add_one_le_exp (-t)
    have hh' := mul_le_mul_of_nonneg_left hh (Real.exp_pos t).le
    rw [←Real.exp_add,add_neg_cancel,Real.exp_zero] at hh'
    have hgt := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h) ht.le
    nlinarith
  · have h1 : 1≤t := by linarith
    have hex : Real.exp (1+(1-x)*(t-1))≤Real.exp 1 := by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (sub_nonneg.mpr h1)]
    rw [abs_div,abs_of_pos ht,div_le_iff₀ ht,abs_le]
    have hprod := mul_le_mul_of_nonneg_left h1 (Real.exp_pos 1).le
    have := Real.exp_pos (1+(1-x)*(t-1))
    have := Real.add_one_le_exp 1
    constructor <;> linarith

private lemma weight_meas (x : ℝ) : Measurable (weight x) := by
  unfold weight
  apply Measurable.ite measurableSet_Iic <;> fun_prop

private lemma boundedTest_mem {w : ℝ→ℝ} (hm : Measurable w)
    (hw' : ∀ t, 0<t → |w t|≤Real.exp 1) :
    MemLp (fun t => halfExp t * w t) 2 μ := by
  apply (memLp_two_iff_integrable_sq
    ((by unfold halfExp; fun_prop : Measurable halfExp).mul hm).aestronglyMeasurable).mpr
  apply Integrable.mono' ((expMoment_int 0).const_mul ((Real.exp 1)^2))
  · exact (((by unfold halfExp; fun_prop : Measurable halfExp).mul hm).pow_const 2).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi (0:ℝ)) measurableSet_Ioi] with t ht
    have hw := hw' t ht
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),pow_zero,mul_one,Pi.mul_apply,mul_pow,
      sq (halfExp t),hExp_sq,mul_comm]
    have hs := pow_le_pow_left₀ (abs_nonneg _) hw 2
    rw [sq_abs] at hs
    exact mul_le_mul_of_nonneg_right hs (Real.exp_pos _).le

private lemma test_mem {x : ℝ} (hx : 1≤x) : MemLp (fun t => halfExp t*weight x t) 2 μ :=
  boundedTest_mem (weight_meas x) fun _ ht => weight_bound hx ht

theorem weighted_coefficient_tends_zero {x : ℝ} (hx : 1≤x) :
    Tendsto (fun n => ∫ t in Ioi 0, (laguerre n).eval t * (Real.exp (-t)*weight x t))
      atTop (𝓝 0) := by
  convert! laguerre_coefficients_vanish (test_mem hx) using 1
  ext n
  apply integral_congr_ae
  filter_upwards with t
  rw [←hExp_sq]
  ring

def truncated (x : ℝ) (i : ℕ) : ℝ :=
  ∑ m∈range (i+1), x^((m:ℤ)-(i:ℤ))/m.factorial

private lemma truncated_succ {x : ℝ} (hx : x≠0) (i : ℕ) :
    truncated x (i+1) = truncated x i / x + 1/(i+1).factorial := by
  unfold truncated
  rw [sum_range_succ,Finset.sum_div]
  simp only [Nat.cast_add,Nat.cast_one,sub_self,zpow_zero]
  congr 1
  apply sum_congr rfl
  intro m _
  rw [show (m:ℤ)-((i:ℤ)+1)=(m-i)-1 by omega,zpow_sub₀ hx,zpow_one]
  ring

private def tailFn (x : ℝ) (j : ℕ) (t : ℝ) : ℝ := t^j*Real.exp (-x*(t-1))
private lemma tail_int {x : ℝ} (hx : 1≤x) (j : ℕ) :
    IntegrableOn (tailFn x j) (Ioi 1) := by
  have major0 : IntegrableOn (fun t : ℝ => Real.exp (-t)*t^j) (Ioi 0) volume := expMoment_int j
  have major := major0.mono_set (Set.Ioi_subset_Ioi (show (0:ℝ)≤1 by norm_num))
  apply Integrable.mono' (major.const_mul (Real.exp 1))
  · apply Continuous.aestronglyMeasurable
    unfold tailFn
    fun_prop
  · filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi (1:ℝ)) measurableSet_Ioi] with t ht
    have ht' : (1:ℝ)<t := ht
    have h : -x*(t-1)≤1+ -t := by nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr ht'.le)]
    have h' := Real.exp_le_exp.mpr h
    rw [Real.exp_add] at h'
    change ‖t^j * Real.exp (-x*(t-1))‖≤Real.exp 1*(Real.exp (-t)*t^j)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (by linarith) _) (Real.exp_pos _).le)]
    nlinarith [mul_nonneg (pow_nonneg (by linarith : 0≤t) j) (sub_nonneg.mpr h')]

private lemma tail_atTop {x : ℝ} (hx : 1≤x) (j : ℕ) :
    Tendsto (tailFn x j) atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (j:ℝ) x (by linarith)).mul_const (Real.exp x)
  simp only [zero_mul, Real.rpow_natCast] at h
  convert! h using 1
  ext t
  unfold tailFn
  rw [show -x*(t-1)= -x*t+x by ring,Real.exp_add,mul_assoc]

private lemma tail_base {x : ℝ} (hx : 1≤x) :
    (∫ t in Ioi 1, tailFn x 0 t)=1/x := by
  have h := integral_exp_mul_Ioi (a:=-x) (by linarith) 1
  simp only [mul_one] at h
  change (∫ t in Ioi (1:ℝ), t^0*Real.exp (-x*(t-1)))=_
  simp only [pow_zero,one_mul,show ∀ t : ℝ, -x*(t-1)= x+(-x*t) by intro t; ring,
    Real.exp_add,integral_const_mul,h,Real.exp_neg]
  field_simp [Real.exp_ne_zero,show x≠0 by linarith]

private lemma tail_succ {x : ℝ} (hx : 1≤x) (j : ℕ) :
    x*(∫ t in Ioi 1, tailFn x (j+1) t) =
      1+(j+1)*(∫ t in Ioi 1, tailFn x j t) := by
  let d (t : ℝ) := ((j:ℝ)+1)*tailFn x j t - x*tailFn x (j+1) t
  have derivs (t : ℝ) : HasDerivAt (tailFn x (j+1)) (d t) t := by
    unfold tailFn d
    convert! ((hasDerivAt_pow (j+1) t).mul
      (((hasDerivAt_id t).sub_const 1).const_mul (-x)).exp) using 1
    push_cast
    simp [tailFn]
    ring
  have hf : IntegrableOn d (Ioi 1) :=
    ((tail_int hx j).const_mul ((j:ℝ)+1)).sub ((tail_int hx (j+1)).const_mul x)
  have eq := integral_Ioi_of_hasDerivAt_of_tendsto' (a:=1) (fun t _ => derivs t) hf (tail_atTop hx (j+1))
  change (∫ t in Ioi 1, ((j:ℝ)+1)*tailFn x j t - x*tailFn x (j+1) t)=_ at eq
  rw [integral_sub ((tail_int hx j).const_mul _) ((tail_int hx (j+1)).const_mul _),
    integral_const_mul,integral_const_mul] at eq
  have h1 : tailFn x (j+1) 1=1 := by simp [tailFn]
  rw [h1] at eq
  linarith

private lemma tail_eval {x : ℝ} (hx : 1≤x) (j : ℕ) :
    (∫ t in Ioi 1, tailFn x j t)=j.factorial*truncated x j/x := by
  have xn : x≠0 := by linarith
  induction j with
  | zero => simp [tail_base hx,truncated]
  | succ j ih =>
    have h := tail_succ hx j
    rw [ih] at h
    rw [eq_div_iff xn, mul_comm, h,truncated_succ xn, Nat.factorial_succ]
    push_cast
    field_simp [xn, show (j.factorial:ℝ)≠0 by positivity]
    ring

def density (x t : ℝ) := Real.exp (-t)*weight x t

private lemma density_low {x t : ℝ} (ht : t≤1) :
    density x t=(1-Real.exp (-t))/t := by
  unfold density weight
  rw [if_pos ht,mul_div_assoc',mul_sub,←Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one]

private lemma density_high {x t : ℝ} (ht : 1<t) :
    density x t=(Real.exp (-x*(t-1))-Real.exp (-t))/t := by
  unfold density weight
  rw [if_neg ht.not_ge,mul_div_assoc',mul_sub,mul_one,←Real.exp_add]
  congr 3
  ring

private lemma density_moment_int {x : ℝ} (hx : 1≤x) (j : ℕ) :
    Integrable (fun t : ℝ => t^j*density x t) μ := by
  apply Integrable.mono' ((expMoment_int j).const_mul (Real.exp 1))
  · apply Measurable.aestronglyMeasurable
    exact (measurable_id.pow_const _).mul
      ((by fun_prop : Measurable (fun t : ℝ => Real.exp (-t))).mul (weight_meas x))
  · filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi (0:ℝ)) measurableSet_Ioi] with t ht
    have pos : 0≤t := le_of_lt ht
    change ‖t^j*(Real.exp (-t)*weight x t)‖≤Real.exp 1*(Real.exp (-t)*t^j)
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (pow_nonneg pos _),abs_of_pos (Real.exp_pos _)]
    have hw := mul_le_mul_of_nonneg_left (weight_bound hx ht)
      (mul_nonneg (pow_nonneg pos j) (Real.exp_pos (-t)).le)
    linarith

private lemma density_moment {x : ℝ} (hx : 1≤x) (j : ℕ) :
    (∫ t : ℝ, t^(j+1)*density x t ∂μ) = j.factorial*(truncated x (j+1)-1) := by
  let e (t : ℝ) := Real.exp (-t)*t^j
  have he : IntegrableOn e (Ioi 0) := expMoment_int j
  have hl : IntegrableOn e (Ioc 0 1) := he.mono_set Ioc_subset_Ioi_self
  have hr : IntegrableOn e (Ioi 1) := he.mono_set (Set.Ioi_subset_Ioi zero_le_one)
  have hleft : (∫ t in Ioc (0:ℝ) 1, t^(j+1)*density x t) =
      (1/((j:ℝ)+1)) - ∫ t in Ioc 0 1, e t := by
    calc
      _ = ∫ t in Ioc (0:ℝ) 1, t^j-e t := by
        apply setIntegral_congr_fun measurableSet_Ioc
        intro t ht
        change t^(j+1)*density x t=t^j-e t
        rw [density_low ht.2,pow_succ]
        unfold e
        field_simp [ne_of_gt ht.1]
      _ = _ := by
        rw [integral_sub (Continuous.integrableOn_Ioc (by fun_prop)) hl,
          ←intervalIntegral.integral_of_le (a:=0) (b:=1) zero_le_one,integral_pow]
        simp
  have hright : (∫ t in Ioi (1:ℝ), t^(j+1)*density x t) =
      (∫ t in Ioi 1, tailFn x j t) - ∫ t in Ioi 1, e t := by
    rw [←integral_sub (tail_int hx j) hr]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    change t^(j+1)*density x t=tailFn x j t-e t
    rw [density_high ht,pow_succ]
    unfold e tailFn
    field_simp [show t≠0 by have h : 1<t:=ht; linarith]
  have esplit := setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hl hr
  rw [Ioc_union_Ioi_eq_Ioi zero_le_one] at esplit
  have ep : (∫ t in Ioi (0:ℝ), e t)=j.factorial := expMoment j
  have hi : IntegrableOn (fun t : ℝ => t^(j+1)*density x t) (Ioi 0) := density_moment_int hx _
  change (∫ t in Ioi (0:ℝ), t^(j+1)*density x t)=_
  rw [←Ioc_union_Ioi_eq_Ioi (b:=1) zero_le_one,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi (hi.mono_set Ioc_subset_Ioi_self)
      (hi.mono_set (Set.Ioi_subset_Ioi zero_le_one)),hleft,hright,tail_eval hx,
      truncated_succ (by linarith : x≠0),Nat.factorial_succ]
  rw [ep] at esplit
  push_cast
  have hf : (j.factorial:ℝ)≠0 := by positivity
  have hi' : (j:ℝ)+1≠0 := by positivity
  field_simp [hf,hi',show x≠0 by linarith]
  linear_combination ((j:ℝ)+1)*x*esplit

theorem finite_coefficient_identity {x : ℝ} (hx : 1≤x) (n : ℕ) :
    (∫ t : ℝ in Ioi 0, (laguerre n).eval t*density x t) =
      (∫ t : ℝ in Ioi 0, density x t) + source n x := by
  unfold laguerre
  simp only [eval_finsetSum,eval_monomial,Finset.sum_mul]
  rw [integral_finsetSum (μ:=μ) (s:=range (n+1))
    (f:=fun i t => coefficient n i*t^i*density x t) (fun i _ => by
    simpa only [mul_assoc] using (density_moment_int hx i).const_mul (coefficient n i))]
  rw [sum_range_succ',add_comm]
  simp only [coefficient,Nat.choose_zero_right,Nat.factorial_zero,pow_zero,Nat.cast_one,mul_one,
    div_one,one_mul]
  congr 1
  unfold source
  apply sum_congr rfl
  intro j _
  simp_rw [mul_assoc]
  rw [integral_const_mul,density_moment hx,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  change _ = (-1:ℝ)^(j+1)*n.choose (j+1)/((j:ℝ)+1)*(truncated x (j+1)-1)
  field_simp [show (j.factorial:ℝ)≠0 by positivity]

theorem original_sum_tends_to_integral {x : ℝ} (hx : 1≤x) :
    Tendsto (fun n => source n x) atTop (𝓝 (-(∫ t in Ioi 0, density x t))) := by
  have h := weighted_coefficient_tends_zero hx
  change Tendsto (fun n => ∫ t in Ioi 0, (laguerre n).eval t*density x t) atTop _ at h
  simp_rw [finite_coefficient_identity hx] at h
  simpa using h.sub_const (∫ t in Ioi 0, density x t)

/- The pole of Γ(s) is subtracted before taking s down to zero. -/
private def reg (s t : ℝ) : ℝ :=
  Real.exp (-t)*t^(s-1) - (Set.Ioc 0 1).indicator (fun z : ℝ => z^(s-1)) t

private lemma reg_meas (s : ℝ) : Measurable (reg s) := by
  unfold reg
  exact ((by fun_prop : Measurable (fun t : ℝ => Real.exp (-t))).mul
    (measurable_id.pow_const (s-1))).sub ((measurable_id.pow_const (s-1)).indicator measurableSet_Ioc)

private lemma reg_bound {s t : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (ht : 0 < t) :
    ‖reg s t‖ ≤ Real.exp 1*Real.exp (-t) := by
  rw [Real.norm_eq_abs]
  unfold reg
  by_cases h : t≤1
  · rw [Set.indicator_of_mem (show t∈Ioc (0:ℝ) 1 from ⟨ht,h⟩)]
    have hh : |Real.exp (-t)-1|≤t := by
      rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr (by linarith)))]
      linarith [Real.add_one_le_exp (-t)]
    have hpow := mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg ht.le (s-1))
    have hside : t*t^(s-1)=t^s := by
      nth_rw 1 [←Real.rpow_one t]
      rw [←Real.rpow_add ht]; congr 1; ring
    rw [hside] at hpow
    have htr : t^s≤1 := Real.rpow_le_one ht.le h hs
    have hr : 1≤Real.exp 1*Real.exp (-t) := by
      rw [←Real.exp_add]; exact Real.one_le_exp (by linarith)
    rw [←sub_one_mul,abs_mul,abs_of_nonneg (Real.rpow_nonneg ht.le _)]
    exact hpow.trans (htr.trans hr)
  · rw [Set.indicator_of_notMem (show t∉Ioc (0:ℝ) 1 from fun ht' => h ht'.2),sub_zero,abs_mul,
      abs_of_pos (Real.exp_pos _),abs_of_nonneg (Real.rpow_nonneg ht.le _),mul_comm (Real.exp 1)]
    exact mul_le_mul_of_nonneg_left ((Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)).trans
      (Real.one_le_exp zero_le_one)) (Real.exp_pos _).le

private lemma reg_integral_eq {s : ℝ} (hs : 0<s) :
    (∫ t, reg s t ∂μ) = s⁻¹*(Real.Gamma (1+s)-Real.Gamma 1) := by
  have hc : IntegrableOn (fun t : ℝ => t^(s-1)) (Ioc 0 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))
  have hc' : Integrable ((Set.Ioc (0:ℝ) 1).indicator (fun t : ℝ => t^(s-1))) μ := by
    rw [integrable_indicator_iff measurableSet_Ioc,IntegrableOn,μ,
      Measure.restrict_restrict_of_subset Set.Ioc_subset_Ioi_self]
    exact hc
  unfold reg
  rw [integral_sub (Real.GammaIntegral_convergent hs) hc',integral_indicator measurableSet_Ioc]
  change (∫ t in Ioi (0:ℝ), Real.exp (-t)*t^(s-1)) -
    (∫ t : ℝ, t^(s-1) ∂(volume.restrict (Ioi 0)).restrict (Ioc 0 1))=_
  rw [Measure.restrict_restrict_of_subset Set.Ioc_subset_Ioi_self,←Real.Gamma_eq_integral hs,
    ←intervalIntegral.integral_of_le (a:=0) (b:=1) zero_le_one, integral_rpow (Or.inl (by linarith)),
    sub_add_cancel,Real.one_rpow, Real.zero_rpow hs.ne',sub_zero,add_comm 1 s,Real.Gamma_add_one hs.ne',Real.Gamma_one]
  field_simp [hs.ne']

private lemma exp_dominator : Integrable (fun t : ℝ => Real.exp 1 * Real.exp (-t)) μ := by
  simpa using (expMoment_int 0).const_mul (Real.exp 1)

private lemma reg_zero_int : Integrable (reg 0) μ := by
  apply exp_dominator.mono' (reg_meas 0).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi (0:ℝ)) measurableSet_Ioi] with t ht
  exact reg_bound le_rfl zero_le_one ht

private lemma reg_zero : (∫ t, reg 0 t ∂μ) = -Real.eulerMascheroniConstant := by
  have h : Tendsto (fun s => ∫ t, reg s t ∂μ) (𝓝[>] 0) (𝓝 (∫ t, reg 0 t ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun t : ℝ => Real.exp 1 * Real.exp (-t))
    · exact Filter.Eventually.of_forall fun s => (reg_meas s).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
        (eventually_lt_nhds (show (0:ℝ)<1 by norm_num))] with s hs hs'
      filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi (0:ℝ)) measurableSet_Ioi] with t ht
      exact reg_bound (le_of_lt hs) hs'.le ht
    · exact exp_dominator
    · filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi (0:ℝ)) measurableSet_Ioi] with t ht
      apply ContinuousAt.continuousWithinAt
      unfold reg
      by_cases ht' : t∈Ioc (0:ℝ) 1 <;> simp [ht',Set.indicator] <;> fun_prop (disch := exact ne_of_gt ht)
  apply tendsto_nhds_unique h
  apply Real.hasDerivAt_Gamma_one.tendsto_slope_zero_right.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (reg_integral_eq hs).symm

/-- This is e^x times the classical exponential integral E₁(x). -/
def exponentialTail (x : ℝ) : ℝ := ∫ t in Ioi (1:ℝ), Real.exp (-x*(t-1))/t

private lemma density_value {x : ℝ} (hx : 1≤x) :
    (∫ t, density x t ∂μ)=Real.eulerMascheroniConstant+exponentialTail x := by
  have hd : Integrable (density x) μ := by simpa using density_moment_int hx 0
  have he : (∫ t, density x t + reg 0 t ∂μ)=exponentialTail x := by
    rw [show exponentialTail x = ∫ t, (Ioi (1:ℝ)).indicator (fun z : ℝ => Real.exp (-x*(z-1))/z) t ∂μ by
      unfold exponentialTail; rw [integral_indicator measurableSet_Ioi,μ,
        Measure.restrict_restrict_of_subset (Set.Ioi_subset_Ioi zero_le_one)]]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi (0:ℝ)) measurableSet_Ioi] with t ht
    have ht' : 0<t := ht
    by_cases h : t≤1
    · have hm : t∈Ioc (0:ℝ) 1 := ⟨ht',h⟩
      have hn : t∉Ioi (1:ℝ) := not_lt_of_ge h
      simp [reg,density_low h,hm,hn,div_eq_mul_inv,Real.rpow_neg_one]
      ring
    · have hm : t∉Ioc (0:ℝ) 1 := fun h' => h h'.2
      have hn : t∈Ioi (1:ℝ) := lt_of_not_ge h
      simp [reg,density_high hn,hm,hn,div_eq_mul_inv,Real.rpow_neg_one]
      ring
  rw [integral_add hd reg_zero_int,reg_zero] at he
  linarith

theorem fixed_parameter_limit {x : ℝ} (hx : 1≤x) :
    Tendsto (fun n => source n x) atTop (𝓝 (-Real.eulerMascheroniConstant-exponentialTail x)) := by
  simpa [density_value hx,neg_add_rev,sub_eq_add_neg,add_comm] using original_sum_tends_to_integral hx

def E1 (x : ℝ) : ℝ := ∫ s in Ioi x, Real.exp (-s)/s

theorem exponentialTail_eq {x : ℝ} (hx : 0<x) :
    exponentialTail x=Real.exp x*E1 x := by
  have h := integral_comp_mul_left_Ioi' (fun s : ℝ => Real.exp (-s)/s) 1 hx
  simp only [smul_eq_mul,mul_one] at h
  unfold exponentialTail E1
  rw [←h,←integral_const_mul,←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  change Real.exp (-x*(t-1))/t=Real.exp x*(x*(Real.exp (-(x*t))/(x*t)))
  rw [show -x*(t-1)=x+(-(x*t)) by ring,Real.exp_add]
  field_simp [hx.ne',show t≠0 by have h' : 1<t:=ht; linarith]

theorem question_490122 {x : ℝ} (hx : 1≤x) :
    Tendsto (fun n => source n x) atTop (𝓝 (-Real.eulerMascheroniConstant-Real.exp x*E1 x)) := by
  simpa only [exponentialTail_eq (lt_of_lt_of_le zero_lt_one hx)] using fixed_parameter_limit hx

private lemma tailDiv_int {x : ℝ} (hx : 1≤x) :
    IntegrableOn (fun t : ℝ => Real.exp (-x*(t-1))/t) (Ioi 1) := by
  apply (tail_int hx 0).mono' (by apply Measurable.aestronglyMeasurable; fun_prop)
  filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi (1:ℝ)) measurableSet_Ioi] with t ht
  have ht' : 1≤t := le_of_lt ht
  have ht0 : 0<t := by linarith
  simp only [tailFn,pow_zero,one_mul,Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.exp_pos _).le ht0.le)]
  exact div_le_self (Real.exp_pos _).le ht'

/-- A two-sided error bound gives the first asymptotic correction, with the
next error uniformly bounded by x⁻² for every x ≥ 1. -/
theorem exponentialTail_bounds {x : ℝ} (hx : 1≤x) :
    1/x-1/x^2 ≤ exponentialTail x ∧ exponentialTail x≤1/x := by
  have hxn : x≠0 := by linarith
  have h0 := tail_base hx
  have h1 := tail_succ hx 0
  rw [h0] at h1
  have hlow : (∫ t in Ioi 1, (2:ℝ)*tailFn x 0 t-tailFn x 1 t)≤exponentialTail x := by
    apply integral_mono_ae (((tail_int hx 0).const_mul 2).sub (tail_int hx 1)) (tailDiv_int hx)
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi (1:ℝ)) measurableSet_Ioi] with t ht
    have ht' : 1<t := ht
    simp only [Pi.sub_apply,tailFn,pow_zero,pow_one,one_mul]
    rw [le_div_iff₀ (by linarith : 0<t)]
    nlinarith [mul_nonneg (Real.exp_pos (-x*(t-1))).le (sq_nonneg (t-1))]
  rw [integral_sub ((tail_int hx 0).const_mul 2) (tail_int hx 1),integral_const_mul,h0] at hlow
  constructor
  · apply le_trans _ hlow
    have eq : (∫ t in Ioi 1, tailFn x 1 t)=(1+1/x)/x := by
      rw [eq_div_iff hxn,mul_comm]; simpa using h1
    rw [eq]
    apply le_of_eq; field_simp
    ring
  · rw [←h0]
    apply integral_mono_ae (tailDiv_int hx) (tail_int hx 0)
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi (1:ℝ)) measurableSet_Ioi] with t ht
    simpa [tailFn] using div_le_self (Real.exp_pos (-x*(t-1))).le (le_of_lt ht)

theorem large_parameter_limit :
    Tendsto (fun x : ℝ => -Real.eulerMascheroniConstant-exponentialTail x)
    atTop (𝓝 (-Real.eulerMascheroniConstant)) := by
  have z : Tendsto exponentialTail atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (by simpa [one_div] using (tendsto_inv_atTop_zero (𝕜:=ℝ)))
    · filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
      exact (sub_nonneg.mpr (by gcongr; nlinarith : 1/x^2 ≤ 1/x)).trans (exponentialTail_bounds hx).1
    · exact (eventually_ge_atTop (1:ℝ)).mono fun x hx => by simpa [one_div] using (exponentialTail_bounds hx).2
  simpa using (tendsto_const_nhds (x:=-Real.eulerMascheroniConstant) (f:=atTop)).sub z

private def winf (t : ℝ) := if t≤1 then (Real.exp t-1)/t else -1/t

private lemma weight_atTop (t : ℝ) :
    Tendsto (fun x => weight x t) atTop (𝓝 (winf t)) := by
  by_cases ht : t≤1
  · simp only [weight,winf,if_pos ht]; exact tendsto_const_nhds
  · have p : Tendsto (fun x : ℝ => 1+(1-x)*(t-1)) atTop atBot := by
      have h := tendsto_atBot_add_const_left _ t
        (tendsto_id.const_mul_atTop_of_neg (show -(t-1)<0 by linarith))
      convert! h using 1
      ext x
      simp only [id_eq]
      ring
    have h := ((Real.tendsto_exp_atBot.comp p).sub_const 1).div_const t
    simpa [weight,winf,ht,Function.comp_def] using h

private lemma winf_bound {t : ℝ} (ht : 0<t) : |winf t|≤Real.exp 1 :=
  le_of_tendsto (weight_atTop t).abs <| (eventually_ge_atTop 1).mono fun _ hx => weight_bound hx ht

private lemma winf_meas : Measurable winf := by
  unfold winf; apply Measurable.ite measurableSet_Iic <;> fun_prop

private def vInf : Lp ℝ 2 μ := (boundedTest_mem winf_meas (fun _ ht => winf_bound ht)).toLp _
private def vTest (x : ℝ) : Lp ℝ 2 μ := (test_mem (le_max_left 1 x)).toLp _

private lemma hilb_coefficient (n : ℕ) {x : ℝ} (hx : 1≤x) :
    source n x = inner ℝ (hilbLag n) (vTest x) +
      (-Real.eulerMascheroniConstant-exponentialTail x) := by
  have h := finite_coefficient_identity hx n
  rw [show (∫ t in Ioi 0, density x t) = _ from density_value hx] at h
  have ip : inner ℝ (hilbLag n) (vTest x) = ∫ t in Ioi 0, (laguerre n).eval t*density x t := by
    rw [hilbLag,vTest,inner_integral,max_eq_right hx]
    apply integral_congr_ae
    filter_upwards with t
    unfold density
    rw [←hExp_sq]
    ring
  linarith

private lemma vTest_limit : Tendsto vTest atTop (𝓝 vInf) := by
  let F (x t : ℝ) := Real.exp (-t)*(weight (max 1 x) t-winf t)^2
  have eq (x : ℝ) : ‖vTest x-vInf‖^2 = ∫ t, F x t ∂μ := by
    rw [←real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (vTest x) vInf,
        (test_mem (le_max_left 1 x)).coeFn_toLp,
        (boundedTest_mem winf_meas (fun _ ht => winf_bound ht)).coeFn_toLp] with t hd hx hi
    rw [hd]
    simp only [Pi.sub_apply,Real.inner_apply,vTest,vInf]
    rw [hx,hi]
    unfold F
    rw [←hExp_sq]
    ring
  have hsq : Tendsto (fun x : ℝ => ∫ t, F x t ∂μ) atTop (𝓝 0) := by
    rw [←show (∫ _ : ℝ, (0:ℝ) ∂μ)=0 by simp]
    apply tendsto_integral_filter_of_dominated_convergence (fun t => (2*Real.exp 1)^2*Real.exp (-t))
    · apply Filter.Eventually.of_forall
      intro x
      exact ((by fun_prop : Measurable (fun t : ℝ => Real.exp (-t))).mul
        (((weight_meas _).sub winf_meas).pow_const 2)).aestronglyMeasurable
    · apply Filter.Eventually.of_forall
      intro x
      filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi (0:ℝ)) measurableSet_Ioi] with t ht
      have hb := abs_sub (weight (max 1 x) t) (winf t)
      have hw := weight_bound (le_max_left 1 x) ht
      have hi := winf_bound ht
      have hh : |weight (max 1 x) t-winf t|≤2*Real.exp 1 := by linarith
      have hh' := pow_le_pow_left₀ (abs_nonneg _) hh 2
      rw [sq_abs] at hh'
      unfold F
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)),mul_comm]
      exact mul_le_mul_of_nonneg_right hh' (Real.exp_pos _).le
    · simpa using (expMoment_int 0).const_mul ((2*Real.exp 1)^2)
    · filter_upwards with t
      have ht := (((weight_atTop t).sub_const (winf t)).pow 2).const_mul (Real.exp (-t))
      simp only [sub_self,zero_pow (by decide : (2:ℕ)≠0),mul_zero] at ht
      apply ht.congr'
      filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
      simp [F,max_eq_right hx]
  have hs := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Function.comp_def,←eq,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using hs

def innerLimit (n : ℕ) : ℝ := inner ℝ (hilbLag n) vInf - Real.eulerMascheroniConstant

theorem x_first (n : ℕ) : Tendsto (source n) atTop (𝓝 (innerLimit n)) := by
  have ip := (tendsto_const_nhds (x:=hilbLag n) (f:=atTop)).inner (𝕜:=ℝ) vTest_limit
  apply (ip.add large_parameter_limit).congr'
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
  exact (hilb_coefficient n hx).symm

theorem n_after_x : Tendsto innerLimit atTop (𝓝 (-Real.eulerMascheroniConstant)) := by
  have hs := (hilbLag_orthonormal.inner_products_summable vInf).tendsto_atTop_zero
  have h := Real.continuous_sqrt.continuousAt.tendsto.comp hs
  have hn : Tendsto (fun n => ‖inner ℝ (hilbLag n) vInf‖) atTop (𝓝 0) := by
    simpa [Function.comp_def,Real.sqrt_sq_eq_abs] using h
  change Tendsto (fun n => inner ℝ (hilbLag n) vInf - Real.eulerMascheroniConstant) _ _
  simpa using (tendsto_zero_iff_norm_tendsto_zero.mpr hn).sub_const Real.eulerMascheroniConstant

theorem joint_limit :
    Tendsto (fun p : ℕ×ℝ => source p.1 p.2) (atTop ×ˢ atTop) (𝓝 (-Real.eulerMascheroniConstant)) := by
  have hi : Tendsto (fun p : ℕ×ℝ => inner ℝ (hilbLag p.1) (vTest p.2-vInf))
      (atTop ×ˢ atTop) (𝓝 0) := by
    apply squeeze_zero_norm' (Filter.Eventually.of_forall fun p => ?_)
      ((tendsto_iff_norm_sub_tendsto_zero.mp vTest_limit).comp tendsto_snd)
    simpa [hilbLag_orthonormal.1] using norm_inner_le_norm (𝕜:=ℝ) (hilbLag p.1) (vTest p.2-vInf)
  have zeroTail : Tendsto (fun x : ℝ => -exponentialTail x) atTop (𝓝 0) := by
    convert! large_parameter_limit.add_const Real.eulerMascheroniConstant using 1
    · ext; ring
    · simp
  have h := (hi.add (n_after_x.comp tendsto_fst)).add (zeroTail.comp tendsto_snd)
  simp only [zero_add,add_zero] at h
  apply h.congr'
  filter_upwards [tendsto_snd.eventually (eventually_ge_atTop (1:ℝ))] with p hp
  rw [hilb_coefficient p.1 hp]
  simp [innerLimit,inner_sub_right]
  ring


/-- The order of the two limits explicitly written in the question. -/
theorem proposed_iterated_limit :
    Filter.limUnder atTop (fun n : ℕ => Filter.limUnder atTop (source n)) =
      -Real.eulerMascheroniConstant := by
  simp_rw [(fun n => (x_first n).limUnder_eq)]
  exact n_after_x.limUnder_eq

theorem proposed_iterated_limit_ne_zero :
    Filter.limUnder atTop (fun n : ℕ => Filter.limUnder atTop (source n)) ≠ (0:ℝ) := by
  rw [proposed_iterated_limit]
  linarith [Real.one_half_lt_eulerMascheroniConstant]


private lemma tail_stieltjes {x : ℝ} (hx : 0<x) :
    exponentialTail x= ∫ t : ℝ, Real.exp (-t)/(x+t) ∂μ := by
  have h := (measurePreserving_add_right volume x).setIntegral_preimage_emb
    (measurableEmbedding_addRight x) (fun t : ℝ => Real.exp (-t)/t) (Ioi x)
  have hp : (fun t : ℝ => t+x) ⁻¹' Set.Ioi x = Set.Ioi (0:ℝ) := by
    ext t; simp
  rw [hp] at h
  rw [exponentialTail_eq hx,E1,←h,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  change Real.exp x*(Real.exp (-(t+x))/(t+x))=Real.exp (-t)/(x+t)
  rw [←mul_div_assoc,←Real.exp_add,add_comm t x]
  congr 2
  ring

private lemma residual_int {x : ℝ} (hx : 0<x) (k : ℕ) :
    Integrable (fun t : ℝ => Real.exp (-t)*t^k/(x+t)) μ := by
  apply Integrable.mono' ((expMoment_int k).const_mul (1/x))
  · apply Measurable.aestronglyMeasurable
    fun_prop
  · filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi (0:ℝ)) measurableSet_Ioi] with t ht
    have ht' : 0<t := ht
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    change _ ≤ 1/x*(Real.exp (-t)*t^k)
    rw [one_div,inv_mul_eq_div]
    exact div_le_div_of_nonneg_left (by positivity) hx (by linarith)

private def residual (x : ℝ) (k : ℕ) : ℝ :=
  ∫ t : ℝ, Real.exp (-t)*t^k/(x+t) ∂μ

private lemma residual_step {x : ℝ} (hx : 0<x) (k : ℕ) :
    x*residual x k + residual x (k+1)=k.factorial := by
  unfold residual
  rw [←integral_const_mul,←integral_add ((residual_int hx k).const_mul _) (residual_int hx (k+1)),←expMoment]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi (0:ℝ)) measurableSet_Ioi] with t ht
  have ht' : 0<t := ht
  rw [pow_succ]
  field_simp [show x+t≠0 by positivity]

private lemma tail_remainder {x : ℝ} (hx : 0<x) (k : ℕ) :
    exponentialTail x = (∑ j∈range k, (-1:ℝ)^j*j.factorial/x^(j+1))+
      (-1:ℝ)^k*residual x k/x^k := by
  induction k with
  | zero => simp [tail_stieltjes hx,residual]
  | succ k ih =>
    rw [ih,sum_range_succ,add_assoc]
    congr 1
    have eq := residual_step hx k
    rw [←eq]
    simp only [pow_succ]
    field_simp [hx.ne']
    ring

/-- A certified bound on the remainder after any finite order of the
large-parameter expansion, including its signs and factorial coefficients. -/
theorem large_parameter_all_orders {x : ℝ} (hx : 0<x) (k : ℕ) :
    |exponentialTail x - (∑ j∈range k, (-1:ℝ)^j*j.factorial/x^(j+1))| ≤
      k.factorial / x^(k+1) := by
  rw [tail_remainder hx k,add_sub_cancel_left,abs_div,abs_mul,abs_pow,abs_neg,abs_one,
    one_pow,one_mul,abs_of_pos (pow_pos hx _)]
  have hp : 0≤residual x k := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi (0:ℝ)) measurableSet_Ioi] with t ht
    have h : 0<t := ht
    positivity
  rw [abs_of_nonneg hp]
  have hp' : 0≤residual x (k+1) := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi (0:ℝ)) measurableSet_Ioi] with t ht
    have h : 0<t := ht
    positivity
  have H := residual_step hx k
  rw [pow_succ,←div_div,div_right_comm (k.factorial:ℝ) (x^k) x]
  exact div_le_div_of_nonneg_right ((le_div_iff₀ hx).mpr (by linarith)) (pow_pos hx _).le


end
end TruncatedExponentialLimit

theorem OMA.solution : type_of% @OMA.S_truncated_exponential_binomial_limit.main := by
  refine ⟨fun x hx => TruncatedExponentialLimit.question_490122 hx, ?_,
    TruncatedExponentialLimit.innerLimit, TruncatedExponentialLimit.x_first,
    TruncatedExponentialLimit.n_after_x⟩
  apply TruncatedExponentialLimit.large_parameter_limit.congr'
  filter_upwards [Filter.eventually_gt_atTop (0:ℝ)] with x hx
  rw [TruncatedExponentialLimit.exponentialTail_eq hx]
  rfl
