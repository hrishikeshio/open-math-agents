import OMAStatements.S_john_c_joint_ratios_integer_residue_periodicity
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.ModEq
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! Hrishikesh Huilgolkar. See README.md for the question, sources and prior work. -/

/-! ## Greedy -/
section

/-! # Greedy centering of countably many bounded transition observables -/
noncomputable section
namespace JointRatios
open Filter Finset
open scoped Topology BigOperators

variable {S : Type*} (f : ℕ → S → S → ℝ)

private def w (i : ℕ) : ℝ := (1/2)^i

private theorem wsum (n : ℕ) : (∑ i ∈ range n, w i) = 2-2*w n := by
  induction n with
  | zero => simp [w]
  | succ n ih => rw [sum_range_succ,ih]; simp [w,pow_succ]; ring

/-- The one-step condition only tests finite lists of weights. -/
def Centerable : Prop := ∀ (r : S) (n : ℕ) (c : ℕ → ℝ),
  ∃ s : S, (∑ i ∈ range n, c i * f i r s) ≤ 0

private def states (start : S) (h : Centerable f) : ℕ → S × (ℕ → ℝ)
  | 0 => (start,fun _ => 0)
  | n+1 =>
    let old := states start h n
    let s := (h old.1 (n+1) (fun i => w i*old.2 i)).choose
    (s,fun i => if i≤n then old.2 i+f i old.1 s else 0)

private theorem acc_zero (start : S) (h : Centerable f) {n i : ℕ} (hi : n ≤ i) :
    (states f start h n).2 i = 0 := by
  cases n with
  | zero => rfl
  | succ n => simp [states,show ¬i≤n by omega]

private theorem energy (start : S) (h : Centerable f) (hb : ∀ i r s, |f i r s| ≤ 1) (n : ℕ) :
    (∑ i ∈ range n, w i*((states f start h n).2 i)^2) ≤ 2*(n:ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    let old := states f start h n
    let s := (h old.1 (n+1) (fun i => w i*old.2 i)).choose
    have hz := (h old.1 (n+1) (fun i => w i*old.2 i)).choose_spec
    have hprev : (∑ i ∈ range (n+1), w i*(old.2 i)^2) ≤ 2*n := by
      rw [sum_range_succ]; simpa [old, acc_zero f start h (le_refl n)] using ih
    have he (i : ℕ) (hi : i ∈ range (n+1)) :
        w i*((states f start h (n+1)).2 i)^2 =
        w i*(old.2 i)^2 + 2*((w i*old.2 i)*f i old.1 s) + w i*(f i old.1 s)^2 := by
      have hi' : i≤n := by simpa using hi
      simp [states,old,s,hi']; ring
    have last : (∑ i ∈ range (n+1), w i*(f i old.1 s)^2) ≤ 2 := by
      apply le_trans (Finset.sum_le_sum (g:=w) ?_) ?_
      · intro i _
        have hw : 0 ≤ w i := by unfold w; positivity
        have hsq := mul_self_le_mul_self (abs_nonneg _) (hb i old.1 s)
        have hff : (f i old.1 s)^2 ≤ 1 := by simpa [← sq, sq_abs] using hsq
        exact mul_le_of_le_one_right hw hff
      · rw [wsum]; have : 0 ≤ w (n+1) := by unfold w; positivity
        linarith
    rw [sum_congr rfl he, sum_add_distrib,sum_add_distrib, ← Finset.mul_sum]
    change (∑ i ∈ range (n+1), w i*old.2 i*f i old.1 s) ≤ 0 at hz
    push_cast; linarith

private def total (r : ℕ → S) (i n : ℕ) : ℝ := ∑ j ∈ range n, f i (r j) (r (j+1))

theorem exists_centered_path (start : S) (h : Centerable f) (hb : ∀ i r s, |f i r s| ≤ 1) :
    ∃ r : ℕ → S, ∀ i, Tendsto (fun n => (∑ j ∈ range n, f i (r j) (r (j+1)))/(n:ℝ))
      atTop (𝓝 0) := by
  let r := fun n => (states f start h n).1
  let A := fun n => (states f start h n).2
  refine ⟨r, fun i => ?_⟩
  have hw : 0 < w i := by unfold w; positivity
  have ht : ∀ n, i≤n → total f r i n = A n i + total f r i i := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp [A,acc_zero f start h (le_refl i)]
    | succ n hn ih =>
      rw [show total f r i (n+1) = total f r i n + f i (r n) (r (n+1)) from sum_range_succ ..,ih]
      simp [A,r,states,hn]; ring
  have ha : Tendsto (fun n => A n i/(n:ℝ)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := exists_nat_gt (2/(w i*ε^2))
    filter_upwards [eventually_ge_atTop (max (i+1) N)] with n hn
    have hi : i<n := by omega
    have hnR : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
    have hnum := le_trans (Finset.single_le_sum (f:=fun j => w j*(A n j)^2)
      (fun j _ => by dsimp [w]; positivity) (mem_range.mpr hi)) (energy f start h hb n)
    have hN' : 2/(w i*ε^2) < n := hN.trans_le (by exact_mod_cast (show N≤n by omega))
    have hle := (div_lt_iff₀ (mul_pos hw (sq_pos_of_pos hε))).mp hN'
    rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos hnR,div_lt_iff₀ hnR]
    by_contra! hbad
    have hbad2 := mul_self_le_mul_self (mul_pos hε hnR).le hbad
    rw [← sq, ← sq, sq_abs] at hbad2
    nlinarith [mul_lt_mul_of_pos_right hle hnR,mul_le_mul_of_nonneg_left hbad2 hw.le]
  have hc := tendsto_const_nhds (x:=total f r i i) |>.mul (tendsto_inv_atTop_zero.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ)))
  have hlim := ha.add hc
  simp only [mul_zero,add_zero] at hlim
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop i] with n hn
  change A n i/(n:ℝ) + total f r i i*(n:ℝ)⁻¹ = total f r i n/n
  rw [ht n hn]; ring
end JointRatios

end
end

/-! ## IntegerLift -/
section

/-! # Approximating real ratios by integers periodic in every modulus

For a new index n, the greatest factorial P≤n provides both a modulus for rounding
and an earlier reference position n mod P. Thus modulus k has period k! from index zero.
-/
noncomputable section
namespace JointRatios
open Filter
open scoped Topology

def stage (n : ℕ) := Nat.findGreatest (fun j => j.factorial ≤ n) n
def period (n : ℕ) := (stage n).factorial
private theorem period_pos (n : ℕ) : 0 < period n := Nat.factorial_pos _
private theorem period_le {n : ℕ} (hn : 0 < n) : period n ≤ n :=
  Nat.findGreatest_spec (P:=fun j => j.factorial ≤ n) (m:=0) (by omega) (by simpa only [Nat.factorial_zero] using (show 1 ≤ n by omega))
private theorem factorial_dvd_period {n k : ℕ} (hn : k.factorial ≤ n) : k.factorial ∣ period n :=
  Nat.factorial_dvd_factorial (Nat.le_findGreatest (k.self_le_factorial.trans hn) hn)

private def roundUp (p residue : ℕ) (t : ℝ) : ℕ := p*(⌈t⌉₊/p+1) + residue%p

private theorem roundUp_mod (p residue : ℕ) (t : ℝ) : roundUp p residue t % p = residue % p := by
  simp [roundUp]

private theorem roundUp_bounds {p : ℕ} (hp : 0 < p) (r : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    t ≤ roundUp p r t ∧ (roundUp p r t : ℝ) ≤ t+2*p+1 := by
  have hdiv := Nat.mod_add_div ⌈t⌉₊ p
  have hrem := Nat.mod_lt ⌈t⌉₊ hp
  have hr := Nat.mod_lt r hp
  have lo : ⌈t⌉₊ ≤ roundUp p r t := by dsimp [roundUp]; rw [Nat.mul_add,Nat.mul_one]; omega
  have hi : roundUp p r t ≤ ⌈t⌉₊ + 2*p := by dsimp [roundUp]; rw [Nat.mul_add,Nat.mul_one]; omega
  have loR : (⌈t⌉₊ : ℝ) ≤ roundUp p r t := by exact_mod_cast lo
  have hiR : (roundUp p r t : ℝ) ≤ (⌈t⌉₊ : ℝ)+2*p := by exact_mod_cast hi
  exact ⟨(Nat.le_ceil t).trans loR,by linarith [Nat.ceil_lt_add_one ht]⟩

def lift (r : ℕ → ℝ) : ℕ → ℕ
  | 0 => 1
  | n+1 => roundUp (period (n+1)) (lift r ((n+1)%period (n+1))) (r n * lift r n)
termination_by n => n
decreasing_by
  all_goals first | omega | exact (Nat.mod_lt _ (period_pos _)).trans_le (period_le (by omega))

theorem lift_residue (r : ℕ → ℝ) {k : ℕ} (hk : 0 < k) (n : ℕ) :
    lift r n % k = lift r (n % k.factorial) % k := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hlt : n < k.factorial
    · rw [Nat.mod_eq_of_lt hlt]
    · have hkd := factorial_dvd_period (Nat.le_of_not_gt hlt)
      have hn := (Nat.factorial_pos k).trans_le (Nat.le_of_not_gt hlt)
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      have hmod : Nat.ModEq (period (j+1)) (lift r (j+1)) (lift r ((j+1)%period (j+1))) := by
        change lift r (j+1) % _ = _
        rw [lift]; exact roundUp_mod .. 
      have heq := hmod.of_dvd ((Nat.dvd_factorial hk le_rfl).trans hkd)
      apply heq.trans
      change lift r ((j+1)%period (j+1)) % k = _
      rw [ih _ ((Nat.mod_lt _ (period_pos _)).trans_le (period_le hn)),Nat.mod_mod_of_dvd _ hkd]

theorem lift_periodic (r : ℕ → ℝ) {k : ℕ} (hk : 0 < k) :
    Function.Periodic (fun n => lift r n % k) k.factorial := by
  intro n
  change lift r (n+k.factorial) % k = lift r n % k
  rw [lift_residue r hk (n+k.factorial),Nat.add_mod_right]
  exact (lift_residue r hk n).symm

theorem lift_growth (r : ℕ → ℝ) (hr : ∀ n, 2 ≤ r n) (n : ℕ) : 2^n ≤ lift r n := by
  induction n with
  | zero => simp [lift]
  | succ n ih =>
    have non : 0 ≤ r n * lift r n := mul_nonneg (by linarith [hr n]) (Nat.cast_nonneg _)
    have h := (roundUp_bounds (period_pos (n+1)) (lift r ((n+1)%period (n+1))) non).1
    have hm := mul_le_mul_of_nonneg_right (hr n) (Nat.cast_nonneg (α:=ℝ) (lift r n))
    rw [lift]; norm_cast at hm ⊢
    have hh : 2*lift r n ≤ roundUp (period (n+1)) (lift r ((n+1)%period (n+1))) (r n*lift r n) := by
      exact_mod_cast hm.trans h
    rw [pow_succ]; omega

def ratio (x : ℕ → ℕ) (n : ℕ) : ℝ := x (n+1) / (x n : ℝ)

theorem lift_ratio_bounds (r : ℕ → ℝ) (hr : ∀ n, 2 ≤ r n) (n : ℕ) :
    0 ≤ ratio (lift r) n - r n ∧
    ratio (lift r) n - r n ≤ (2*(n:ℝ)+3)/2^n := by
  have hg : (2:ℝ)^n ≤ lift r n := by exact_mod_cast lift_growth r hr n
  have hx := (by positivity : 0 < (2:ℝ)^n).trans_le hg
  have hb := roundUp_bounds (period_pos (n+1)) (lift r ((n+1)%period (n+1)))
    (mul_nonneg (by linarith [hr n] : 0 ≤ r n) hx.le)
  have hper : (period (n+1):ℝ) ≤ (n:ℝ)+1 := by exact_mod_cast period_le (by omega : 0 < n+1)
  unfold ratio; rw [lift]
  constructor
  · exact sub_nonneg.mpr ((le_div_iff₀ hx).2 hb.1)
  · apply le_trans _ (div_le_div_of_nonneg_left (by positivity : 0 ≤ 2*(n:ℝ)+3) (by positivity) hg)
    apply sub_le_iff_le_add.mpr
    rw [div_add' _ _ _ hx.ne', div_le_div_iff_of_pos_right hx]
    linarith [hb.2]

theorem lift_approximates (r : ℕ → ℝ) (hr : ∀ n, 2 ≤ r n) :
    Tendsto (fun n => ratio (lift r) n - r n) atTop (𝓝 0) := by
  apply squeeze_zero (fun n => (lift_ratio_bounds r hr n).1) (fun n => (lift_ratio_bounds r hr n).2)
  have h1 := tendsto_pow_const_div_const_pow_of_one_lt 1 (r:=2) (by norm_num)
  have h0 := tendsto_pow_const_div_const_pow_of_one_lt 0 (r:=2) (by norm_num)
  convert! (h1.const_mul 2).add (h0.const_mul 3) using 1
  · ext n; simp [add_div]; ring
  · norm_num
end JointRatios

end
end

/-! ## UniformStep -/
section

noncomputable section
namespace JointRatios
open Set Finset MeasureTheory
open scoped unitInterval Interval BigOperators Classical Topology

def hit (a x : ℝ) : ℝ := if Int.fract x < a then 1 else 0
theorem hit_bounds (a x : ℝ) : 0 ≤ hit a x ∧ hit a x ≤ 1 := by unfold hit; split <;> norm_num
theorem hit_measurable (a : ℝ) : Measurable (hit a) :=
  Measurable.ite (measurableSet_lt measurable_fract measurable_const) measurable_const measurable_const

private theorem uniform_shift {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) (d : ℝ) :
    (∫ x : I, hit a ((x:ℝ)+d)) = a := by
  have hp : Function.Periodic (hit a) 1 := fun x => by simp [hit,Int.fract_add_one]
  rw [integral_subtype (s:=Icc (0:ℝ) 1) measurableSet_Icc (fun x => hit a (x+d)),integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
    intervalIntegral.integral_comp_add_right]
  rw [zero_add, add_comm 1 d, hp.intervalIntegral_add_eq d 0, zero_add,
    intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),integral_Ioc_eq_integral_Ioo]
  calc
    _ = ∫ x in Ioo (0:ℝ) 1, (Ioo 0 a).indicator (fun _ => (1:ℝ)) x := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro x hx
      simp [hit,Int.fract_eq_self.mpr ⟨hx.1.le,hx.2⟩,Set.indicator, hx.1]
    _ = a := by
      rw [setIntegral_indicator measurableSet_Ioo]
      have hsub : Ioo (0:ℝ) a ⊆ Ioo 0 1 := fun x hx => ⟨hx.1,hx.2.trans_le h1⟩
      rw [inter_eq_right.mpr hsub,setIntegral_const, Real.volume_real_Ioo_of_le h0]; simp

abbrev State := Set.Icc (2:ℝ) 4
abbrev Cut := {a : ℚ // 0 ≤ a ∧ a ≤ 1}
abbrev Obs := Cut ⊕ (Cut × Cut)
def threshold (a : Cut) : ℝ := (a.1 : ℝ)
theorem threshold_mem (a : Cut) : 0 ≤ threshold a ∧ threshold a ≤ 1 := by
  unfold threshold
  constructor
  · exact_mod_cast a.2.1
  · exact_mod_cast a.2.2

def feature : Obs → State → State → ℝ
  | .inl a, _, s => hit (threshold a) s - threshold a
  | .inr (a,b), r, s => hit (threshold a) r * (hit (threshold b) (r.1*s.1) - threshold b)

private theorem feature_bound (o : Obs) (r s : State) : |feature o r s| ≤ 1 := by
  cases o with
  | inl a =>
    rw [feature,abs_le]; have := threshold_mem a; have := hit_bounds (threshold a) s
    constructor <;> linarith
  | inr ab =>
    obtain ⟨a,b⟩ := ab
    rw [feature,abs_mul,abs_of_nonneg (hit_bounds _ _).1]
    apply mul_le_one₀ (hit_bounds _ _).2 (abs_nonneg _)
    rw [abs_le]; have := threshold_mem b; have := hit_bounds (threshold b) (r.1*s.1)
    constructor <;> linarith

private def nextState (r : State) (uv : I × I) : State :=
  ⟨2+(uv.1:ℝ)+(uv.2:ℝ)/r, by
    have hr := r.2.1
    have h0 : 0 ≤ (uv.2:ℝ)/r := div_nonneg uv.2.2.1 (by linarith)
    have h1 : (uv.2:ℝ)/r ≤ 1 := (div_le_one (by linarith)).mpr (by linarith [uv.2.2.2])
    constructor <;> linarith [uv.1.2.1,uv.1.2.2]⟩

private theorem feature_integrable (o : Obs) (r : State) :
    Integrable (fun uv : I × I => feature o r (nextState r uv)) := by
  apply Integrable.of_bound _ 1 (ae_of_all _ fun t => by
    rw [Real.norm_eq_abs]; exact feature_bound ..)
  apply Measurable.aestronglyMeasurable
  have hm : Measurable fun uv : I × I => (nextState r uv).1 := by
    dsimp [nextState]; fun_prop
  cases o with
  | inl a => exact ((hit_measurable _).comp hm).sub measurable_const
  | inr ab => exact measurable_const.mul (((hit_measurable _).comp (hm.const_mul _)).sub measurable_const)

private theorem shifted_integrable (a : Cut) (d : ℝ) :
    Integrable (fun x : I => hit (threshold a) ((x:ℝ)+d)) := by
  exact Integrable.of_bound (((hit_measurable _).comp (measurable_subtype_coe.add_const d)).aestronglyMeasurable) 1 (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs,abs_of_nonneg (hit_bounds _ _).1]; exact (hit_bounds _ _).2)

private theorem feature_mean (o : Obs) (r : State) :
    (∫ uv : I × I, feature o r (nextState r uv)) = 0 := by
  cases o with
  | inl a =>
    rw [show (volume : Measure (I × I)) = volume.prod volume from rfl,
      integral_prod_symm _ (feature_integrable (.inl a) r)]
    have hi (v : I) : (∫ u : I, feature (.inl a) r (nextState r (u,v))) = 0 := by
      have eq (u : I) : feature (.inl a) r (nextState r (u,v)) =
          hit (threshold a) ((u:ℝ)+(2+(v:ℝ)/r))-threshold a := by
        simp [feature,nextState,add_left_comm,add_comm]
      simp_rw [eq]
      rw [integral_sub (shifted_integrable a _) (integrable_const _),uniform_shift
        (threshold_mem a).1 (threshold_mem a).2]; simp
    simp [hi]
  | inr ab =>
    obtain ⟨a,b⟩ := ab
    rw [show (volume : Measure (I × I)) = volume.prod volume from rfl,
      integral_prod _ (feature_integrable (.inr (a,b)) r)]
    have hi (u : I) : (∫ v : I, feature (.inr (a,b)) r (nextState r (u,v))) = 0 := by
      have hr : (r:ℝ) ≠ 0 := by have := r.2.1; linarith
      have eq (v : I) : feature (.inr (a,b)) r (nextState r (u,v)) =
          hit (threshold a) r * (hit (threshold b) ((v:ℝ)+(2*r+r*(u:ℝ)))-threshold b) := by
        dsimp [feature,nextState]
        congr 3; field_simp; ring
      simp_rw [eq]
      rw [integral_const_mul,integral_sub (shifted_integrable b _) (integrable_const _),
        uniform_shift (threshold_mem b).1 (threshold_mem b).2]; simp
    simp [hi]

private noncomputable def obsAt (i : ℕ) : Obs :=
  (Encodable.decode (α:=Obs) i).getD (.inl ⟨0,by norm_num⟩)

theorem exists_balanced_ratios : ∃ r : ℕ → State, ∀ o : Obs,
    Filter.Tendsto (fun n => (∑ j ∈ range n, feature o (r j) (r (j+1)))/(n:ℝ))
      Filter.atTop (𝓝 0) := by
  let f := fun i => feature (obsAt i)
  have hc : Centerable f := by
    intro r n c
    let g := fun v : I × I => ∑ i ∈ range n, c i * f i r (nextState r v)
    have hi (i) : Integrable (fun v : I × I => c i * f i r (nextState r v)) :=
      (feature_integrable (obsAt i) r).const_mul _
    have h0 : (∫ v, g v) = 0 := by
      unfold g
      rw [integral_finsetSum _ (fun i _ => hi i)]
      simp [f,integral_const_mul,feature_mean]
    obtain ⟨v,hv⟩ := exists_le_integral (integrable_finsetSum _ (fun i _ => hi i))
    exact ⟨nextState r v,h0 ▸ hv⟩
  obtain ⟨r,hr⟩ := exists_centered_path f ⟨2,by norm_num⟩ hc (fun i => feature_bound (obsAt i))
  refine ⟨r,fun o => ?_⟩
  have he : obsAt (Encodable.encode o) = o := by
    unfold obsAt; rw [Encodable.encodek]; rfl
  simpa only [f,he] using hr (Encodable.encode o)

end JointRatios

end
end

/-! ## RatioLimits -/
section

noncomputable section
namespace JointRatios
open Filter Finset
open scoped Topology BigOperators Classical

def avg (f : ℕ → ℝ) (n : ℕ) := (∑ j ∈ range n, f j) / n

theorem avg_sub (f g : ℕ → ℝ) (n : ℕ) : avg (fun j => f j-g j) n = avg f n - avg g n := by
  simp [avg,sum_sub_distrib,sub_div]

theorem avg_mul_const (f : ℕ → ℝ) (a : ℝ) (n : ℕ) :
    avg (fun j => f j*a) n = avg f n * a := by simp [avg, ← Finset.sum_mul]; ring

theorem avg_add (f g : ℕ → ℝ) (n : ℕ) : avg (fun j => f j+g j) n = avg f n+avg g n := by
  simp [avg,sum_add_distrib,add_div]

theorem avg_const_limit (a : ℝ) : Tendsto (avg (fun _ => a)) atTop (𝓝 a) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h : (n:ℝ) ≠ 0 := by exact_mod_cast (by omega : n≠0)
  simp [avg,h]

private theorem shift_limit (f : ℕ → ℝ) (hb : ∀ n, |f n| ≤ 1) :
    Tendsto (fun n => avg (fun j => f (j+1)) n - avg f n) atTop (𝓝 0) := by
  have hid (n) : (∑ j ∈ range n, f (j+1)) - ∑ j ∈ range n, f j = f n-f 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ,sum_range_succ (f:=f)]; linarith
  refine squeeze_zero_norm (a:= fun n : ℕ => 2*(n:ℝ)⁻¹) (fun n => ?_) ?_
  · rw [Real.norm_eq_abs,avg,avg,← sub_div,hid,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n),← div_eq_mul_inv]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact (abs_sub _ _).trans (by linarith [hb n,hb 0])
  · simpa using (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul 2

/-- Anchored rational rectangles. Real endpoints will follow by monotonicity. -/
def rationalBoxes (u v : ℕ → ℝ) : Prop := ∀ a b : Cut,
  Tendsto (avg (fun j => hit (threshold a) (u j)*hit (threshold b) (v j))) atTop
    (𝓝 (threshold a*threshold b))

theorem real_ratio_model : ∃ r : ℕ → ℝ, (∀ n, 2 ≤ r n ∧ r n ≤ 4) ∧
    rationalBoxes r (fun j => r j*r (j+1)) := by
  obtain ⟨r,hr⟩ := exists_balanced_ratios
  refine ⟨fun n => (r n).1,fun n => (r n).2,?_⟩
  have hmar (a : Cut) : Tendsto (avg (fun j => hit (threshold a) (r j))) atTop (𝓝 (threshold a)) := by
    have h := (hr (.inl a)).add (avg_const_limit (threshold a))
    simp only [zero_add] at h
    have hshift : Tendsto (avg (fun j => hit (threshold a) (r (j+1)))) atTop (𝓝 (threshold a)) := by
      apply h.congr'
      filter_upwards with n
      change avg (fun j => hit (threshold a) (r (j+1))-threshold a) n + _ = _
      rw [avg_sub]; ring
    have hc := hshift.sub (shift_limit (fun j => hit (threshold a) (r j))
      (fun j => by rw [abs_of_nonneg (hit_bounds _ _).1]; exact (hit_bounds _ _).2))
    simp only [sub_zero] at hc
    exact hc.congr' (Eventually.of_forall fun n => by ring)
  intro a b
  have h := (hr (.inr (a,b))).add ((hmar a).mul_const (threshold b))
  simp only [zero_add] at h
  apply h.congr'
  filter_upwards with n
  change avg (fun j => hit (threshold a) (r j)*(hit (threshold b) ((r j).1*(r (j+1)).1)-threshold b)) n +
    avg (fun j => hit (threshold a) (r j)) n*threshold b = _
  simp only [mul_sub]
  rw [avg_sub,avg_mul_const]; ring

end JointRatios

end
end

/-! ## BoxStability -/
section

noncomputable section
namespace JointRatios
open Filter Finset
open scoped Topology BigOperators

theorem hit_one (x : ℝ) : hit 1 x = 1 := if_pos (Int.fract_lt_one _)
theorem hit_zero (x : ℝ) : hit 0 x = 0 := if_neg (not_lt_of_ge (Int.fract_nonneg _))
theorem hit_mono {a b : ℝ} (hab : a ≤ b) (x : ℝ) : hit a x ≤ hit b x := by
  unfold hit; split_ifs <;> linarith

private theorem avg_comp {f g : ℕ → ℝ} (h : ∀ᶠ i in atTop, f i ≤ g i) :
    ∃ C : ℝ, ∀ᶠ n in atTop, avg f n ≤ avg g n + C/(n:ℝ) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  let C := (∑ j ∈ range N, f j)-(∑ j ∈ range N, g j)
  refine ⟨C,?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  have hs : (∑ j ∈ range n, f j) ≤ (∑ j ∈ range n, g j)+C := by
    induction n, hn using Nat.le_induction with
    | base => dsimp [C]; linarith
    | succ n hn ih => rw [sum_range_succ,sum_range_succ (f:=g)]; linarith [hN n hn]
  simpa [avg,add_div] using div_le_div_of_nonneg_right hs (Nat.cast_nonneg (α:=ℝ) n)

theorem avg_lt_of_comp {f g : ℕ → ℝ} {L t : ℝ} (h : ∀ᶠ i in atTop, f i ≤ g i)
    (hg : Tendsto (avg g) atTop (𝓝 L)) (hlt : L<t) : ∀ᶠ n in atTop, avg f n<t := by
  obtain ⟨C,hC⟩ := avg_comp h
  have hc : Tendsto (fun n : ℕ => C/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R:=ℝ))
  have ht := (hg.add hc).eventually_lt_const (show L+0<t by linarith)
  filter_upwards [hC,ht] with n hn hlt'; exact hn.trans_lt hlt'

theorem lt_avg_of_comp {f g : ℕ → ℝ} {L t : ℝ} (h : ∀ᶠ i in atTop, f i ≤ g i)
    (hf : Tendsto (avg f) atTop (𝓝 L)) (hlt : t<L) : ∀ᶠ n in atTop, t<avg g n := by
  obtain ⟨C,hC⟩ := avg_comp h
  have hc : Tendsto (fun n : ℕ => C/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R:=ℝ))
  have ht := (hf.sub hc).eventually_const_lt (show t<L-0 by linarith)
  filter_upwards [hC,ht] with n hn hlt'
  change t < avg f n - C/n at hlt'; linarith

private theorem fract_equal {x y : ℝ} (hxy : 0 ≤ y-x) (h : Int.fract x + (y-x)<1) :
    Int.fract y = Int.fract x + (y-x) := by
  have he : y = (Int.fract x+(y-x))+(⌊x⌋:ℝ) := by rw [Int.fract]; ring
  conv_lhs => rw [he,Int.fract_add_intCast,Int.fract_eq_self.mpr ⟨add_nonneg (Int.fract_nonneg _) hxy,h⟩]

private theorem lower_hit {x y a l : ℝ} (ha : a ≤ 1) (hxy : 0 ≤ y-x) (h : y-x ≤ a-l) :
    hit l x ≤ hit a y := by
  by_cases hl : Int.fract x < l
  · have hfr := fract_equal hxy (show Int.fract x+(y-x)<1 by linarith)
    simp [hit,hl,show Int.fract y<a by linarith]
  · simp [hit,hl]; split_ifs <;> norm_num

private theorem upper_hit {x y a q : ℝ} (hxy : 0 ≤ y-x) (h : y-x ≤ q) :
    hit a y ≤ hit a x + (1-hit (1-q) x) := by
  by_cases hw : Int.fract x<1-q
  · have hfr := fract_equal hxy (show Int.fract x+(y-x)<1 by linarith)
    simp [hit,hw]; split_ifs <;> linarith
  · simp [hit,hw]; split_ifs <;> norm_num

private def capOne : Cut := ⟨1,by norm_num⟩

theorem rationalBoxes_stable {u v u' v' : ℕ → ℝ} (hu : ∀ j,0 ≤ u' j-u j)
    (hv : ∀ j,0 ≤ v' j-v j) (tu : Tendsto (fun j => u' j-u j) atTop (𝓝 0))
    (tv : Tendsto (fun j => v' j-v j) atTop (𝓝 0)) (h : rationalBoxes u v) :
    rationalBoxes u' v' := by
  intro a b
  let A := threshold a
  let B := threshold b
  have hA := threshold_mem a
  have hB := threshold_mem b
  change 0≤A ∧ A≤1 at hA
  change 0≤B ∧ B≤1 at hB
  change Tendsto (avg (fun j => hit A (u' j)*hit B (v' j))) atTop (𝓝 (A*B))
  rcases hA.1.eq_or_lt with ha|ha
  · rw [←ha]; simpa only [hit_zero,zero_mul] using (avg_const_limit 0)
  rcases hB.1.eq_or_lt with hb|hb
  · rw [←hb]; simpa only [hit_zero,mul_zero] using (avg_const_limit 0)
  apply Metric.tendsto_nhds.mpr; intro ε hε
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (lt_min (by norm_num : (0:ℝ)<1) (by positivity : 0<ε/4))
  have hq1 : (q:ℝ)<1 := hq'.trans_le (min_le_left ..)
  have hqε : (q:ℝ)<ε/4 := hq'.trans_le (min_le_right ..)
  have hqr : 0≤q := by exact_mod_cast hq.le
  have hqr1 : q≤1 := by exact_mod_cast hq1.le
  let c : Cut := ⟨1-q,⟨by linarith,by linarith⟩⟩
  let low (t : Cut) : Cut := ⟨t.1*(1-q),⟨mul_nonneg t.2.1 (by linarith),
    mul_le_one₀ t.2.2 (by linarith) (by linarith)⟩⟩
  have hlo (t : Cut) : threshold (low t) = threshold t*(1-(q:ℝ)) := by simp [low,threshold]
  have hc : threshold c = 1-(q:ℝ) := by simp [c,threshold]
  have lower : ∀ᶠ j in atTop, hit (threshold (low a)) (u j)*hit (threshold (low b)) (v j) ≤
      hit A (u' j)*hit B (v' j) := by
    filter_upwards [tu.eventually_lt_const (mul_pos ha hq),tv.eventually_lt_const (mul_pos hb hq)] with j hj hk
    rw [hlo,hlo]
    exact mul_le_mul (lower_hit hA.2 (hu j) (by dsimp [A] at *; linarith))
      (lower_hit hB.2 (hv j) (by dsimp [B] at *; linarith)) (hit_bounds _ _).1 (hit_bounds _ _).1
  have upper : ∀ᶠ j in atTop, hit A (u' j)*hit B (v' j) ≤
      hit A (u j)*hit B (v j) + (1-hit (threshold c) (u j)) + (1-hit (threshold c) (v j)) := by
    filter_upwards [tu.eventually_lt_const hq,tv.eventually_lt_const hq] with j hj hk
    rw [hc]
    have h₁ := upper_hit (a:=A) (hu j) hj.le
    have h₂ := upper_hit (a:=B) (hv j) hk.le
    have hm := mul_le_mul_of_nonneg_right h₁ (hit_bounds B (v' j)).1
    have hm' := mul_le_mul_of_nonneg_left h₂ (hit_bounds A (u j)).1
    nlinarith [mul_nonneg (sub_nonneg.mpr (hit_bounds (1-q) (u j)).2) (sub_nonneg.mpr (hit_bounds B (v' j)).2),
      mul_nonneg (sub_nonneg.mpr (hit_bounds (1-q) (v j)).2) (sub_nonneg.mpr (hit_bounds A (u j)).2)]
  have lo := lt_avg_of_comp lower (h (low a) (low b)) (t:=A*B-ε) (by
    rw [hlo,hlo]; change A*B-ε < A*(1-q)*(B*(1-q))
    have hab : A*B ≤ 1 := mul_le_one₀ hA.2 hB.1 hB.2
    nlinarith [mul_nonneg (sub_nonneg.mpr hab) hq.le, mul_nonneg (mul_nonneg hA.1 hB.1) (sq_nonneg (q:ℝ))])
  have hmu : Tendsto (avg (fun j => hit (threshold c) (u j))) atTop (𝓝 (threshold c)) := by
    simpa [capOne,threshold,hit_one] using h c capOne
  have hmv : Tendsto (avg (fun j => hit (threshold c) (v j))) atTop (𝓝 (threshold c)) := by
    simpa [capOne,threshold,hit_one] using h capOne c
  have hi := ((h a b).add ((avg_const_limit 1).sub hmu)).add ((avg_const_limit 1).sub hmv)
  have up := avg_lt_of_comp upper (L:=A*B+(1-threshold c)+(1-threshold c)) (by
    apply hi.congr'; filter_upwards with n
    rw [avg_add,avg_add,avg_sub,avg_sub])
    (t:=A*B+ε) (by rw [hc]; linarith)
  filter_upwards [lo,up] with n hn hn'
  rw [Real.dist_eq,abs_lt]; constructor <;> linarith
end JointRatios

end
end

/-! ## JointIntegerRatios -/
section

/-! # A counterexample to the integer joint-equidistribution conjecture of John C -/
noncomputable section
namespace JointRatios
open Filter Finset
open scoped Topology BigOperators Classical

/-- Every origin-anchored rectangle of the unit square has its area as limiting frequency.
The half-open convention includes fractional part zero. -/
def jointUniform (u v : ℕ → ℝ) : Prop :=
  ∀ a b : ℝ, a ∈ Set.Icc (0:ℝ) 1 → b ∈ Set.Icc (0:ℝ) 1 →
    Tendsto (avg (fun n => hit a (u n)*hit b (v n))) atTop (𝓝 (a*b))

private theorem rational_cuts {x δ : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hδ : 0 < δ) :
    ∃ l h : Cut, threshold l ≤ x ∧ x ≤ threshold h ∧ x-δ < threshold l ∧ threshold h < x+δ := by
  rcases hx with ⟨hx0,hx1⟩
  rcases hx0.eq_or_lt with he|h0
  · subst x; exact ⟨⟨0,by norm_num⟩,⟨0,by norm_num⟩,by simp [threshold]; linarith⟩
  rcases hx1.eq_or_lt with he|h1
  · subst x; exact ⟨⟨1,by norm_num⟩,⟨1,by norm_num⟩,by simp [threshold]; linarith⟩
  obtain ⟨l,hl₀,hlx⟩ := exists_rat_btwn (max_lt h0 (by linarith : x-δ<x))
  obtain ⟨h,hxh,hh₁⟩ := exists_rat_btwn (lt_min h1 (by linarith : x<x+δ))
  have hl0 : (0:ℝ) ≤ l := (le_max_left ..).trans hl₀.le
  have hl1 : (l:ℝ) ≤ 1 := hlx.le.trans hx1
  have hh0 : (0:ℝ) ≤ h := hx0.trans hxh.le
  have hh1 : (h:ℝ) ≤ 1 := hh₁.le.trans (min_le_left ..)
  exact ⟨⟨l,by exact_mod_cast And.intro hl0 hl1⟩,⟨h,by exact_mod_cast And.intro hh0 hh1⟩,
    hlx.le,hxh.le,lt_of_le_of_lt (le_max_right ..) hl₀,hh₁.trans_le (min_le_right ..)⟩

theorem jointUniform_of_rationalBoxes {u v : ℕ → ℝ} (h : rationalBoxes u v) : jointUniform u v := by
  intro a b ha hb
  apply Metric.tendsto_nhds.mpr; intro ε hε
  obtain ⟨al,ah,hal,hah,hal',hah'⟩ := rational_cuts ha (show 0<ε/3 by positivity)
  obtain ⟨bl,bh,hbl,hbh,hbl',hbh'⟩ := rational_cuts hb (show 0<ε/3 by positivity)
  have mono (a b c d : ℝ) (hac : a≤c) (hbd : b≤d) : ∀ᶠ j : ℕ in atTop,
      hit a (u j)*hit b (v j) ≤ hit c (u j)*hit d (v j) :=
    Eventually.of_forall fun j => mul_le_mul (hit_mono hac _) (hit_mono hbd _)
      (hit_bounds _ _).1 (hit_bounds _ _).1
  have diff (x y z t : ℝ) (hxy : x≤y) (hzt : z≤t) (hδ : y-x < ε/3) (hδ' : t-z < ε/3)
      (hx : x≤1) (ht : t≤1) : y*t - x*z < ε := by
    have h1 := mul_le_of_le_one_right (sub_nonneg.mpr hxy) ht
    have h2 := mul_le_of_le_one_left (sub_nonneg.mpr hzt) hx
    nlinarith
  have lo := lt_avg_of_comp (mono _ _ _ _ hal hbl) (h al bl) (t:=a*b-ε) (by
    linarith [diff _ _ _ _ hal hbl (by linarith) (by linarith) (threshold_mem al).2 hb.2])
  have hi := avg_lt_of_comp (mono _ _ _ _ hah hbh) (h ah bh) (t:=a*b+ε) (by
    linarith [diff _ _ _ _ hah hbh (by linarith) (by linarith) ha.2 (threshold_mem bh).2])
  filter_upwards [lo,hi] with n hn hn'
  rw [Real.dist_eq,abs_lt]; constructor <;> linarith

/-- The ordinary proportion of sampling indices in a half-open rectangle. -/
def rectangleFrequency (u v : ℕ → ℝ) (a b c d : ℝ) (n : ℕ) : ℝ :=
  (((range n).filter (fun j => Int.fract (u j) ∈ Set.Ico a b ∧
    Int.fract (v j) ∈ Set.Ico c d)).card : ℝ) / n

private theorem hit_interval {a b : ℝ} (hab : a≤b) (x : ℝ) :
    (if Int.fract x ∈ Set.Ico a b then (1:ℝ) else 0) = hit b x-hit a x := by
  simp only [Set.mem_Ico,hit]
  split_ifs <;> norm_num <;> grind

/-- The anchored criterion entails every real rectangle, with literal finite cardinalities. -/
theorem rectangle_frequency_limit {u v : ℕ → ℝ} (h : jointUniform u v)
    {a b c d : ℝ} (ha : 0≤a) (hab : a≤b) (hb : b≤1)
    (hc : 0≤c) (hcd : c≤d) (hd : d≤1) :
    Tendsto (rectangleFrequency u v a b c d) atTop (𝓝 ((b-a)*(d-c))) := by
  have aI : a ∈ Set.Icc (0:ℝ) 1 := ⟨ha,hab.trans hb⟩
  have bI : b ∈ Set.Icc (0:ℝ) 1 := ⟨ha.trans hab,hb⟩
  have cI : c ∈ Set.Icc (0:ℝ) 1 := ⟨hc,hcd.trans hd⟩
  have dI : d ∈ Set.Icc (0:ℝ) 1 := ⟨hc.trans hcd,hd⟩
  have ht := (((h b d bI dI).sub (h a d aI dI)).sub (h b c bI cI)).add (h a c aI cI)
  rw [show (b-a)*(d-c)=b*d-a*d-b*c+a*c by ring]
  apply ht.congr'
  filter_upwards with n
  rw [←avg_sub,←avg_sub,←avg_add]
  unfold avg rectangleFrequency
  rw [Finset.natCast_card_filter]
  congr 1
  apply Finset.sum_congr rfl; intro j _
  calc
    _ = (hit b (u j)-hit a (u j))*(hit d (v j)-hit c (v j)) := by ring
    _ = _ := by rw [←hit_interval hab,←hit_interval hcd]; split_ifs <;> simp_all

def secondRatio (x : ℕ → ℕ) (n : ℕ) : ℝ := x (n+2)/(x n : ℝ)

private theorem ratio_product {x : ℕ → ℕ} (hx : ∀ n,0<x n) (j : ℕ) :
    secondRatio x j = ratio x j * ratio x (j+1) := by
  unfold secondRatio ratio
  have h0 : (x j : ℝ) ≠ 0 := by exact_mod_cast (hx j).ne'
  have h1 : (x (j+1) : ℝ) ≠ 0 := by exact_mod_cast (hx (j+1)).ne'
  field_simp

/-- The source's integer hypotheses, including joint (two-dimensional) uniform distribution. -/
def qualifies (x : ℕ → ℕ) : Prop :=
  (∀ n, 0<x n) ∧ (∃ C : ℝ, ∀ n, ratio x n ≤ C) ∧ jointUniform (ratio x) (secondRatio x)

theorem integer_counterexample : ∃ x : ℕ → ℕ, qualifies x ∧ StrictMono x ∧
    ∀ k : ℕ, 0<k → Function.Periodic (fun n => x n % k) k.factorial := by
  obtain ⟨r,hr,hbox⟩ := real_ratio_model
  let x := lift r
  have hr0 := fun n => (hr n).1
  have hg (n) := lift_growth r hr0 n
  have hx (n) : 0<x n := (by positivity : 0<(2:ℕ)^n).trans_le (hg n)
  have hxR (n) : 0 < (x n : ℝ) := by exact_mod_cast hx n
  have hb (n) := lift_ratio_bounds r hr0 n
  let err := fun n => ratio x n-r n
  have he (n) : 0 ≤ err n := (hb n).1
  have he9 (n) : ratio x n ≤ 9 := by
    have hp : (n:ℝ) ≤ 2^n := by exact_mod_cast (Nat.lt_two_pow_self (n:=n)).le
    have h1 : (1:ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
    have hav : (2*(n:ℝ)+3)/2^n ≤ 5 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    have := (hb n).2.trans hav; dsimp [x]; linarith [(hr n).2]
  have te : Tendsto err atTop (𝓝 0) := lift_approximates r hr0
  have te' : Tendsto (fun n => err (n+1)) atTop (𝓝 0) := te.comp (tendsto_add_atTop_nat 1)
  have prod_diff (n) : secondRatio x n-r n*r (n+1) =
      err n*ratio x (n+1)+r n*err (n+1) := by rw [ratio_product hx]; dsimp [err]; ring
  have hpos (n) : 0 ≤ ratio x n := div_nonneg (Nat.cast_nonneg _) (hxR n).le
  have hp (n) : 0 ≤ secondRatio x n-r n*r (n+1) := by
    rw [prod_diff]; exact add_nonneg (mul_nonneg (he n) (hpos _))
      (mul_nonneg (le_trans (by norm_num) (hr n).1) (he _))
  have tp : Tendsto (fun n => secondRatio x n-r n*r (n+1)) atTop (𝓝 0) := by
    apply squeeze_zero hp (g:=fun n => err n*9 + 4*err (n+1))
    · intro n; rw [prod_diff]
      exact add_le_add (mul_le_mul_of_nonneg_left (he9 _) (he _))
        (mul_le_mul_of_nonneg_right (hr n).2 (he _))
    · simpa using (te.mul_const 9).add (te'.const_mul 4)
  have hu := rationalBoxes_stable he hp te tp hbox
  refine ⟨x,⟨hx,⟨9,he9⟩,jointUniform_of_rationalBoxes hu⟩,?_,fun k hk => lift_periodic r hk⟩
  apply strictMono_nat_of_lt_succ
  intro n
  have hh : (2:ℝ) ≤ ratio x n := by linarith [he n,(hr n).1]
  have hmul := (le_div_iff₀ (hxR n)).mp hh
  exact_mod_cast (by linarith [hxR n] : (x n : ℝ) < x (n+1))

/-- This stronger negation supplies a nontrivial modulus coprime to each proposed d. -/
theorem coprime_modular_conjecture_false : ∃ x : ℕ → ℕ, qualifies x ∧
    ∀ d : ℕ, 1 ≤ d → ∃ k : ℕ, 2 ≤ k ∧ Nat.Coprime k d ∧
      ∃ P : ℕ, 0<P ∧ Function.Periodic (fun n => x n % k) P := by
  obtain ⟨x,hx,_,hp⟩ := integer_counterexample
  refine ⟨x,hx,fun d hd => ⟨d+1,by omega,?_,(d+1).factorial,Nat.factorial_pos _,hp _ (by omega)⟩⟩
  simp

end JointRatios

end
end

theorem OMA.disproof : ¬ (type_of% @OMA.S_john_c_joint_ratios_integer_residue_periodicity.main) := by
  intro H
  obtain ⟨x, ⟨hx, hC, hdist⟩, hperiod⟩ := JointRatios.coprime_modular_conjecture_false
  obtain ⟨d, hd, hnone⟩ := H x hx hC (fun _ _ _ _ ha hab hb hc hcd hd =>
    JointRatios.rectangle_frequency_limit hdist ha hab hb hc hcd hd)
  obtain ⟨k, hk, hkd, hP⟩ := hperiod d hd
  exact hnone k hk hkd hP
