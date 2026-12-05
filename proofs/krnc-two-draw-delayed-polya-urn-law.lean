import OMAStatements.S_krnc_two_draw_delayed_polya_urn_law
import Mathlib

/-! Hrishikesh Huilgolkar, with AI assistance. Henry studied the two-draw example in Matjaž Krnc's question. Dev Singh previously obtained general convergence and variance bounds and explicitly asked for the exact law at fixed delay. -/

namespace OMA.S_krnc_two_draw_delayed_polya_urn_law

/-! Hrishikesh Huilgolkar. See README.md for the question, sources and prior work. -/

/-! ## BetaMoments -/
section

/-! The first two moments of the ordinary beta densities used for comparison. -/
noncomputable section
namespace DelayedUrn
open Real ProbabilityTheory MeasureTheory Set Filter
open scoped ENNReal

theorem beta_nonneg {a g : ℝ} (ha : 0<a) (hg : 0<g) (x : ℝ) : 0≤betaPDFReal a g x := by
  by_cases h : 0<x ∧ x<1
  · exact (betaPDFReal_pos h.1 h.2 ha hg).le
  · simp [betaPDFReal,h]

theorem beta_integrable {a g : ℝ} (ha : 0<a) (hg : 0<g) :
    Integrable (betaPDFReal a g) := by
  have h : ∫⁻ x, betaPDF a g x ≠ ⊤ := by rw [lintegral_betaPDF_eq_one ha hg]; simp
  refine (integrable_toReal_of_lintegral_ne_top
    ((measurable_betaPDFReal a g).ennreal_ofReal.aemeasurable) h).congr ?_
  exact ae_of_all _ fun x => ENNReal.toReal_ofReal (beta_nonneg ha hg x)

theorem beta_integral {a g : ℝ} (ha : 0<a) (hg : 0<g) : ∫ x, betaPDFReal a g x=1 := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (beta_nonneg ha hg))
    (measurable_betaPDFReal a g).aestronglyMeasurable]
  change (∫⁻ x, betaPDF a g x).toReal=1
  rw [lintegral_betaPDF_eq_one ha hg,ENNReal.toReal_one]

theorem beta_shift {a g : ℝ} (ha : 0<a) (hg : 0<g) (x : ℝ) :
    x*betaPDFReal a g x = a/(a+g)*betaPDFReal (a+1) g x := by
  by_cases h : 0<x ∧ x<1
  · simp only [betaPDFReal,if_pos h,beta]
    rw [show a+1+g=(a+g)+1 by ring,Gamma_add_one (add_pos ha hg).ne',Gamma_add_one ha.ne',
      show a+1-1=(a-1)+1 by ring,rpow_add_one h.1.ne']
    field_simp [ha.ne',(add_pos ha hg).ne',(Gamma_pos_of_pos ha).ne',(Gamma_pos_of_pos hg).ne',
      (Gamma_pos_of_pos (add_pos ha hg)).ne']
  · simp [betaPDFReal,h]

theorem beta_variance_at {a g : ℝ} (ha : 0<a) (hg : 0<g) (q : ℝ) :
    (∫ x, (x-q)^2*betaPDFReal a g x) =
      (a/(a+g))*(g/(a+g))/(a+g+1)+(a/(a+g)-q)^2 := by
  have ha' : 0<a+1 := by linarith
  have ha'' : 0<(a+1)+1 := by linarith
  let d := a/(a+g)
  let e := (a+1)/((a+1)+g)
  have hh (x : ℝ) : (x-q)^2*betaPDFReal a g x =
      (d*e)*betaPDFReal ((a+1)+1) g x + (-2*q*d)*betaPDFReal (a+1) g x +
      q^2*betaPDFReal a g x := by
    calc
      _ = x*(x*betaPDFReal a g x)+(-2*q)*(x*betaPDFReal a g x)+q^2*betaPDFReal a g x := by ring
      _ = _ := by
        rw [beta_shift ha hg]
        dsimp [d,e]
        rw [←mul_assoc x, mul_comm x (a/(a+g)), mul_assoc, beta_shift ha' hg]
        ring
  simp_rw [hh]
  rw [integral_add,integral_add,integral_const_mul,integral_const_mul,integral_const_mul,
    beta_integral ha hg,beta_integral ha' hg,beta_integral ha'' hg]
  · dsimp [d,e]; field_simp [show a+g≠0 by positivity,show a+g+1≠0 by positivity,
      show a+1+g≠0 by positivity]; ring
  · exact (beta_integrable ha'' hg).const_mul _
  · exact (beta_integrable ha' hg).const_mul _
  · exact ((beta_integrable ha'' hg).const_mul _).add ((beta_integrable ha' hg).const_mul _)
  · exact (beta_integrable ha hg).const_mul _

end DelayedUrn

end
end

/-! ## UrnKernel -/
section

/-! The positive-density kernel for the Pólya urn with a two-draw delay.
The color drawn today is pending for one more draw. -/
noncomputable section
namespace DelayedUrn
open Real

def factor (a x : ℝ) : ℝ := a * x ^ (a-1-x) / Gamma (a+1-x)

def kernel (a g x : ℝ) : ℝ := Gamma (a+g)/(a+g)*factor a x*factor g (1-x)

def pending (r : Bool) (a g x : ℝ) : ℝ :=
  if r then (a+g)*x/a*kernel a g x else (a+g)*(1-x)/g*kernel a g x

theorem kernel_symm (a g x : ℝ) : kernel g a (1-x)=kernel a g x := by
  unfold kernel; rw [show 1-(1-x)=x by ring,add_comm g a]; ring

private theorem factor_succ {a x : ℝ} (ha : 0<a) (hx : 0<x) (hx' : x<1) :
    factor (a+1) x = ((a+1)*x/(a*(a+1-x)))*factor a x := by
  have hp : 0<a+1-x := by linarith
  unfold factor
  rw [show a+1-1-x=(a-1-x)+1 by ring, rpow_add_one hx.ne',
      show a+1+1-x=(a+1-x)+1 by ring, Gamma_add_one hp.ne']
  field_simp [ha.ne',hp.ne',(Gamma_pos_of_pos hp).ne']

theorem kernel_add_red {a g x : ℝ} (ha : 0<a) (hg : 0<g) (hx : 0<x) (hx' : x<1) :
    kernel (a+1) g x=((a+g)^2/(a+g+1))*((a+1)*x/(a*(a+1-x)))*kernel a g x := by
  unfold kernel
  have hs : 0<a+g := by positivity
  rw [show a+1+g=(a+g)+1 by ring,Gamma_add_one hs.ne',factor_succ ha hx hx']
  field_simp [ha.ne',hs.ne',show a+1-x≠0 by linarith,show a+g+1≠0 by linarith]

def step (f : Bool → ℝ → ℝ → ℝ) (r : Bool) (a g : ℝ) : ℝ :=
  let a' := if r then a+1 else a
  let g' := if r then g else g+1
  a/(a+g)*f true a' g' + g/(a+g)*f false a' g'

private theorem red_step {a g x : ℝ} (ha : 0<a) (hg : 0<g) (hx : 0<x) (hx' : x<1) :
    step (fun r a g => pending r a g x) true a g = pending true a g x := by
  simp only [step,pending,if_true,Bool.false_eq_true,if_false]
  rw [kernel_add_red ha hg hx hx']
  field_simp [ha.ne',hg.ne',show a+g≠0 by linarith,show a+1-x≠0 by linarith,
      show a+g+1≠0 by linarith,show a+1≠0 by linarith]
  ring

theorem harmonic {a g x : ℝ} (ha : 0<a) (hg : 0<g) (hx : 0<x) (hx' : x<1)
    (r : Bool) : step (fun c a g => pending c a g x) r a g = pending r a g x := by
  cases r
  · have h := red_step hg ha (show 0<1-x by linarith) (show 1-x<1 by linarith)
    simp only [step,pending,if_true,Bool.false_eq_true,if_false] at h ⊢
    simpa only [kernel_symm,show 1-(1-x)=x by ring,add_comm g a,add_comm (g+1) a,
      add_comm (g/(a+g)*_) (a/(a+g)*_)] using h
  · exact red_step ha hg hx hx'

theorem first_draw {a g : ℝ} (ha : 0<a) (hg : 0<g) (x : ℝ) :
    a/(a+g)*pending true a g x + g/(a+g)*pending false a g x = kernel a g x := by
  simp only [pending,if_true,Bool.false_eq_true,if_false]
  field_simp [ha.ne',hg.ne',show a+g≠0 by linarith]
  ring

/-- Conditioning on the next draw uses the active masses. The waiting ball
enters only after that draw, and the drawn color then becomes pending. -/
def expectation (n : ℕ) (f : Bool → ℝ → ℝ → ℝ) : Bool → ℝ → ℝ → ℝ :=
  Nat.rec f (fun _ v => step v) n

theorem harmonic_iterate (n : ℕ) {a g x : ℝ} (ha : 0<a) (hg : 0<g)
    (hx : 0<x) (hx' : x<1) (r : Bool) :
    expectation n (fun c a g => pending c a g x) r a g = pending r a g x := by
  induction n generalizing a g r with
  | zero => rfl
  | succ n ih =>
    change step (expectation n _) r a g = _
    rw [←harmonic ha hg hx hx' r]
    cases r <;> simp only [step,if_true,Bool.false_eq_true,if_false]
    all_goals rw [ih (by positivity) (by positivity),ih (by positivity) (by positivity)]

end DelayedUrn

end
end

/-! ## FiniteUrn -/
section

/-! Stability of finite-horizon expectations under the actual delayed transition. -/
noncomputable section
namespace DelayedUrn

theorem equal_mass_bound (n : ℕ) (f h : Bool → ℝ → ℝ → ℝ) (L : ℝ)
    {a g : ℝ} (ha : 1≤a) (hg : 1≤g) (r : Bool)
    (H : ∀ c u v, 1≤u → 1≤v → u+v=a+g+n → |f c u v-h c u v| ≤ L) :
    |expectation n f r a g-expectation n h r a g| ≤ L := by
  induction n generalizing a g r with
  | zero => exact H r a g ha hg (by simp)
  | succ n ih =>
    have hb : 0<a+g := by linarith
    have hsum : a/(a+g)+g/(a+g)=1 := by rw [←add_div,div_self hb.ne']
    have comb (i j k l : ℝ) (hi : |i-k| ≤ L) (hj : |j-l| ≤ L) :
        |a/(a+g)*i+g/(a+g)*j-(a/(a+g)*k+g/(a+g)*l)| ≤ L := by
      have ha' : 0≤a/(a+g) := div_nonneg (by linarith) hb.le
      have hg' : 0≤g/(a+g) := div_nonneg (by linarith) hb.le
      rw [show a/(a+g)*i+g/(a+g)*j-(a/(a+g)*k+g/(a+g)*l)=
          a/(a+g)*(i-k)+g/(a+g)*(j-l) by ring]
      calc
        _ ≤ _ := abs_add_le _ _
        _ ≤ a/(a+g)*L+g/(a+g)*L := by
          rw [abs_mul,abs_mul,abs_of_nonneg ha',abs_of_nonneg hg']
          exact add_le_add (mul_le_mul_of_nonneg_left hi ha') (mul_le_mul_of_nonneg_left hj hg')
        _ = L := by rw [←add_mul,hsum,one_mul]
    cases r
    · change |step (expectation n f) false a g-step (expectation n h) false a g| ≤ L
      simp only [step,Bool.false_eq_true,if_false]
      apply comb <;> apply ih ha (by linarith) <;>
        intro c u v hu hv hh <;> apply H c u v hu hv <;> push_cast <;> linarith
    · change |step (expectation n f) true a g-step (expectation n h) true a g| ≤ L
      simp only [step,if_true]
      apply comb <;> apply ih (by linarith) hg <;>
        intro c u v hu hv hh <;> apply H c u v hu hv <;> push_cast <;> linarith

theorem iterate_stable {f : Bool → ℝ → ℝ → ℝ}
    (H : ∀ c a g, 1≤a → 1≤g → step f c a g=f c a g)
    (n : ℕ) (r : Bool) {a g : ℝ} (ha : 1≤a) (hg : 1≤g) :
    expectation n f r a g=f r a g := by
  induction n generalizing a g r with
  | zero => rfl
  | succ n ih =>
    change step (expectation n f) r a g=_
    rw [←H r a g ha hg]
    cases r <;> simp only [step,Bool.false_eq_true,if_false,if_true]
    all_goals rw [ih _ (by linarith) (by linarith),ih _ (by linarith) (by linarith)]

theorem expect_one (n : ℕ) (r : Bool) {a g : ℝ} (ha : 1≤a) (hg : 1≤g) :
    expectation n (fun _ _ _ => 1) r a g=1 := by
  apply iterate_stable _ n r ha hg
  intro c u v hu hv
  simp [step,←add_div,show u+v≠0 by linarith]

end DelayedUrn

end
end

/-! ## GammaBounds -/
section

/-! Uniform estimates for the correction to an ordinary beta density. -/
noncomputable section
namespace DelayedUrn
open Real

def logRatio (y u : ℝ) := log (Gamma (y+1)) - log (Gamma (y+1-u))

theorem gamma_bounds {y u : ℝ} (hy : 0<y) (hu : 0<u) (hv : u<1) :
    u*log y ≤ logRatio y u ∧ logRatio y u ≤ u*log (y+1-u) := by
  have hyu : 0<y+1-u := by linarith
  have interp (s t a b : ℝ) (hs : 0<s) (ht : 0<t) (ha : 0≤a) (hb : 0≤b)
      (hsum : a+b=1) : log (Gamma (a*s+b*t)) ≤ a*log (Gamma s)+b*log (Gamma t) :=
    convexOn_log_Gamma.2 hs ht ha hb hsum
  have lo := interp y (y+1) u (1-u) hy (by linarith) hu.le (by linarith) (by ring)
  rw [show u*y+(1-u)*(y+1)=y+1-u by ring,Gamma_add_one hy.ne',
      log_mul hy.ne' (Gamma_pos_of_pos hy).ne'] at lo
  have hi := interp (y+1-u) ((y+1-u)+1) (1-u) u hyu (by linarith) (by linarith) hu.le (by ring)
  rw [show (1-u)*(y+1-u)+u*((y+1-u)+1)=y+1 by ring,Gamma_add_one hyu.ne',
      log_mul hyu.ne' (Gamma_pos_of_pos hyu).ne'] at hi
  unfold logRatio
  constructor
  · rw [Gamma_add_one hy.ne',log_mul hy.ne' (Gamma_pos_of_pos hy).ne']
    nlinarith
  · nlinarith

def logCorrection (a g x : ℝ) :=
  logRatio a x - x*log ((a+g)*x) + logRatio g (1-x) - (1-x)*log ((a+g)*(1-x))

private theorem weighted_log_le (y b u : ℝ) (hy : 0<y) (hb : 0<b) (hu : 0<u) :
    u*(log y-log (b*u)) ≤ y/b-u := by
  have hr := log_le_sub_one_of_pos (div_pos hy (mul_pos hb hu))
  rw [log_div hy.ne' (mul_pos hb hu).ne'] at hr
  calc
    _ ≤ u*(y/(b*u)-1) := mul_le_mul_of_nonneg_left hr hu.le
    _ = _ := by field_simp

theorem correction_bounds {a g x : ℝ} (ha : 0<a) (hg : 0<g) (hx : 0<x) (hx' : x<1) :
    -((x-a/(a+g))^2/((a/(a+g))*(g/(a+g)))) ≤ logCorrection a g x ∧
    logCorrection a g x ≤ 1/(a+g) := by
  let b := a+g
  have hb : 0<b := add_pos ha hg
  have hy : 0<1-x := by linarith
  obtain ⟨la,ua⟩ := gamma_bounds ha hx hx'
  obtain ⟨lg,ug⟩ := gamma_bounds hg hy (show 1-x<1 by linarith)
  have low (c u : ℝ) (hc : 0<c) (hu : 0<u) :
      u*(log c-log (b*u)) ≥ u*(1-(b*u)/c) := by
    have h := log_le_sub_one_of_pos (div_pos (mul_pos hb hu) hc)
    rw [log_div (mul_pos hb hu).ne' hc.ne'] at h
    exact mul_le_mul_of_nonneg_left (by linarith : 1-b*u/c ≤ log c-log (b*u)) hu.le
  have lo₁ := low a x ha hx
  have lo₂ := low g (1-x) hg hy
  have up₁ := weighted_log_le (a+1-x) b x (by linarith) hb hx
  have up₂ := weighted_log_le (g+1-(1-x)) b (1-x) (by linarith) hb hy
  change -( (x-a/b)^2 / ((a/b)*(g/b))) ≤ _ ∧ _ ≤ 1/b
  have id₁ : -((x-a/b)^2 / ((a/b)*(g/b))) =
      x*(1-b*x/a)+(1-x)*(1-b*(1-x)/g) := by
    dsimp [b]; field_simp [ha.ne',hg.ne',show a+g≠0 by positivity]; ring
  have id₂ : (a+1-x)/b-x + ((g+1-(1-x))/b-(1-x))=1/b := by
    dsimp [b]; field_simp [show a+g≠0 by positivity]; ring
  rw [id₁,←id₂]
  change _ ≤ logRatio a x - x*log (b*x) + logRatio g (1-x) - (1-x)*log (b*(1-x)) ∧ _ ≤ _
  constructor
  · linarith
  · change logRatio a x - x*log (b*x) + logRatio g (1-x) - (1-x)*log (b*(1-x)) ≤ _
    linarith

end DelayedUrn

end
end

/-! ## BetaComparison -/
section

/-! The pending-color kernel as a perturbation of a beta distribution. -/
noncomputable section
namespace DelayedUrn
open Real ProbabilityTheory

def ordinary (r : Bool) (a g x : ℝ) := if r then betaPDFReal (a+1) g x else betaPDFReal a (g+1) x

theorem logCorrection_symm (a g x : ℝ) : logCorrection g a (1-x)=logCorrection a g x := by
  unfold logCorrection; rw [show 1-(1-x)=x by ring,add_comm g a]; ring

private theorem beta_symm (a g x : ℝ) : betaPDFReal g a (1-x)=betaPDFReal a g x := by
  by_cases h : 0<x ∧ x<1
  · have h' : 0<1-x ∧ 1-x<1 := by constructor <;> linarith [h.1,h.2]
    simp only [betaPDFReal,if_pos h,if_pos h',beta,show 1-(1-x)=x by ring,
      add_comm g a, mul_comm (Gamma g) (Gamma a)]; ring
  · have hn : ¬(0<1-x ∧ 1-x<1) := by intro hp; exact h ⟨by linarith [hp.2],by linarith [hp.1]⟩
    simp only [betaPDFReal,if_neg h,if_neg hn]

private theorem red_comparison {a g x : ℝ} (ha : 0<a) (hg : 0<g) (hx : 0<x) (hx' : x<1) :
    pending true a g x = betaPDFReal (a+1) g x * exp (logCorrection a g x) := by
  have hy : 0<1-x := by linarith
  have hs : 0<a+g := by positivity
  have h₁ : 0<a+1-x := by linarith
  have h₂ : 0<g+1-(1-x) := by linarith
  have g₁ := Gamma_pos_of_pos h₁
  have g₂ := Gamma_pos_of_pos h₂
  have ga := Gamma_pos_of_pos ha
  have gg := Gamma_pos_of_pos hg
  have gs := Gamma_pos_of_pos hs
  simp only [pending,if_true,kernel,factor,betaPDFReal,if_pos (And.intro hx hx'),beta,
    show a+1+g=(a+g)+1 by ring, Gamma_add_one ha.ne',Gamma_add_one hs.ne']
  refine strictMonoOn_log.injOn ?_ ?_ ?_
  · exact Set.mem_Ioi.mpr (by positivity)
  · exact Set.mem_Ioi.mpr (by positivity)
  simp (disch := positivity) only [log_mul,log_div,log_rpow,log_exp,log_one,logCorrection,logRatio,
    Gamma_add_one ha.ne',Gamma_add_one hg.ne']
  ring

theorem kernel_comparison {a g x : ℝ} (ha : 0<a) (hg : 0<g) (hx : 0<x) (hx' : x<1)
    (r : Bool) : pending r a g x = ordinary r a g x * exp (logCorrection a g x) := by
  cases r
  · have h := red_comparison hg ha (show 0<1-x by linarith) (show 1-x<1 by linarith)
    simpa only [pending,ordinary,if_true,Bool.false_eq_true,if_false,kernel_symm,logCorrection_symm,
      beta_symm,add_comm g a] using h
  · exact red_comparison ha hg hx hx'

end DelayedUrn

end
end

/-! ## Variance -/
section

namespace DelayedUrn
open Real ProbabilityTheory MeasureTheory

private theorem shifted_variance {a g : ℝ} (ha : 1≤a) (hg : 1≤g) :
    let b := a+g
    ((a+1)/(b+1))*(g/(b+1))/(b+2)+((a+1)/(b+1)-a/b)^2 ≤
      (3/b)*((a/b)*(g/b)) := by
  dsimp
  have h₁ : 0<a+g := by linarith
  have h₂ : 0<a+g+1 := by linarith
  have h₃ : 0<a+g+2 := by linarith
  field_simp
  obtain ⟨u,hu⟩ := exists_add_of_le ha
  obtain ⟨v,hv⟩ := exists_add_of_le hg
  have h₄ : 0≤u := by linarith
  have h₅ : 0≤v := by linarith
  subst a; subst g
  rw [←sub_nonneg]
  ring_nf
  positivity

theorem ordinary_variance {a g : ℝ} (ha : 1≤a) (hg : 1≤g) (r : Bool) :
    let b := a+g
    (∫ x, (x-a/b)^2 * ordinary r a g x) ≤ (3/b)*((a/b)*(g/b)) := by
  dsimp
  cases r
  · simp only [ordinary,Bool.false_eq_true,if_false]
    rw [beta_variance_at (by linarith) (by linarith)]
    have h := shifted_variance hg ha
    dsimp at h
    have h₁ : 0<a+g := by linarith
    have h₂ : 0<a+g+1 := by linarith
    have he : a/(a+(g+1))-a/(a+g) = -((g+1)/(g+a+1)-g/(g+a)) := by
      rw [add_comm g a]; field_simp [h₁.ne',h₂.ne',show a+(g+1)≠0 by linarith]; ring
    rw [he,neg_sq]
    simpa only [add_comm g a,show a+(g+1)=a+g+1 by ring,
      show a+g+1+1=a+g+2 by ring,mul_comm (a/_) ((g+1)/_),mul_comm (g/(a+g)) (a/(a+g))] using h
  · simp only [ordinary,if_true]
    rw [beta_variance_at (by linarith) (by linarith)]
    simpa only [show a+1+g=a+g+1 by ring,show a+g+1+1=a+g+2 by ring] using shifted_variance ha hg

end DelayedUrn

end

/-! ## Approximation -/
section

/-! Uniform total-variation and variance estimates for a state of the urn. -/
noncomputable section
namespace DelayedUrn
open Real ProbabilityTheory MeasureTheory Set Filter
open scoped ENNReal

def density (r : Bool) (a g x : ℝ) :=
  if 0<x ∧ x<1 then pending r a g x else 0

theorem ordinary_nonneg {a g : ℝ} (ha : 0<a) (hg : 0<g) (r : Bool) (x : ℝ) :
    0≤ordinary r a g x := by
  cases r <;> apply beta_nonneg <;> positivity

theorem ordinary_integrable {a g : ℝ} (ha : 0<a) (hg : 0<g) (r : Bool) :
    Integrable (ordinary r a g) := by
  cases r <;> apply beta_integrable <;> positivity

theorem ordinary_integral {a g : ℝ} (ha : 0<a) (hg : 0<g) (r : Bool) :
    ∫ x, ordinary r a g x = 1 := by
  cases r <;> apply beta_integral <;> positivity

theorem ordinary_zero {a g x : ℝ} (h : ¬(0<x ∧ x<1)) (r : Bool) :
    ordinary r a g x=0 := by
  cases r <;> simp [ordinary,betaPDFReal,h]

private theorem measurable_gamma : Measurable Gamma := by
  apply measurable_of_countable_not_continuousAt
  apply (countable_range (fun n : ℕ => -(n:ℝ))).mono
  intro x hx
  by_contra h
  exact hx ((differentiableAt_Gamma (fun n hn => h ⟨n,hn.symm⟩)).continuousAt)

theorem measurable_density (r : Bool) (a g : ℝ) : Measurable (density r a g) := by
  have hleft : Measurable (fun x : ℝ => Gamma (a+1-x)) :=
    measurable_gamma.comp (by fun_prop : Measurable (fun x : ℝ => a+1-x))
  have hright : Measurable (fun x : ℝ => Gamma (g+1-(1-x))) :=
    measurable_gamma.comp (by fun_prop : Measurable (fun x : ℝ => g+1-(1-x)))
  unfold density pending kernel factor
  cases r <;> simp only [Bool.false_eq_true,if_false,if_true] <;>
    apply Measurable.ite (measurableSet_Ioo (a:=0) (b:=1)) <;> fun_prop

private theorem exp_chord {u : ℝ} (h : 0≤u) (h' : u≤1) : exp u ≤ 1+u*(exp 1-1) := by
  have hl := convexOn_exp.2 (x:=0) (y:=1) (Set.mem_univ _) (Set.mem_univ _)
    (show 0≤1-u by linarith) h (show 1-u+u=1 by ring)
  simpa only [smul_eq_mul,mul_zero,mul_one,zero_add,exp_zero] using
    (show exp ((1-u) • (0:ℝ)+u • (1:ℝ)) ≤ 1+u*(exp 1-1) from hl.trans_eq (by simp; ring))

theorem pointwise_error {a g : ℝ} (ha : 1≤a) (hg : 1≤g) (r : Bool) (x : ℝ) :
    let b := a+g
    let w := (a/b)*(g/b)
    |density r a g x-ordinary r a g x| ≤
      (exp 1 / b)*ordinary r a g x + (1/w)*((x-a/b)^2*ordinary r a g x) := by
  dsimp only
  by_cases h : 0<x ∧ x<1
  · have hap : 0<a := by linarith
    have hgp : 0<g := by linarith
    have hb : 0<a+g := by positivity
    have hc := correction_bounds hap hgp h.1 h.2
    have hw : 0<(a/(a+g))*(g/(a+g)) := by positivity
    have ho := ordinary_nonneg hap hgp r x
    have hu : 1/(a+g) ≤ 1 := (div_le_one hb).mpr (by linarith)
    have hi := (exp_le_exp.mpr hc.2).trans (exp_chord (by positivity) hu)
    have lo := add_one_le_exp (logCorrection a g x)
    rw [density,if_pos h,kernel_comparison hap hgp h.1 h.2]
    have hnon : 0 ≤ (x-a/(a+g))^2/((a/(a+g))*(g/(a+g))) := by positivity
    have he : 0<exp 1/(a+g) := by positivity
    have hsmall : (1/(a+g))*(exp 1-1) ≤ exp 1/(a+g) := by
      field_simp; linarith
    have hdiff : |exp (logCorrection a g x)-1| ≤ exp 1/(a+g) +
        (x-a/(a+g))^2/((a/(a+g))*(g/(a+g))) := by
      rw [abs_le]; constructor <;> linarith [hc.1]
    calc
      _ = ordinary r a g x * |exp (logCorrection a g x)-1| := by
        rw [←mul_sub_one,abs_mul,abs_of_nonneg ho]
      _ ≤ _ := (mul_le_mul_of_nonneg_left hdiff ho).trans_eq (by ring)
  · simp [density,h,ordinary_zero h]

theorem variance_integrable {a g : ℝ} (ha : 0<a) (hg : 0<g) (r : Bool) :
    Integrable (fun x => (x-a/(a+g))^2*ordinary r a g x) := by
  have hm := (ordinary_integrable ha hg r).aestronglyMeasurable
  apply (ordinary_integrable ha hg r).mono' ((by fun_prop : Measurable
    (fun x : ℝ => (x-a/(a+g))^2)).aestronglyMeasurable.mul hm)
  apply ae_of_all
  intro x
  by_cases h : 0<x ∧ x<1
  · have hq : 0≤a/(a+g) := by positivity
    have hq' : a/(a+g)≤1 := (div_le_one (add_pos ha hg)).mpr (by linarith)
    have ht : (x-a/(a+g))^2 ≤ 1 := by
      have h1 : 0≤1-(x-a/(a+g)) := by linarith [h.2]
      have h2 : 0≤1+(x-a/(a+g)) := by linarith [h.1]
      nlinarith [mul_nonneg h1 h2]
    change |(x-a/(a+g))^2*ordinary r a g x| ≤ _
    rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (ordinary_nonneg ha hg r x))]
    simpa using mul_le_mul_of_nonneg_right ht (ordinary_nonneg ha hg r x)
  · simp [ordinary_zero h]

end DelayedUrn

end
end

/-! ## ErrorIntegral -/
section

noncomputable section
namespace DelayedUrn
open Real ProbabilityTheory MeasureTheory Filter

private def envelope (r : Bool) (a g x : ℝ) : ℝ :=
  (exp 1/(a+g))*ordinary r a g x +
  (1/((a/(a+g))*(g/(a+g))))*((x-a/(a+g))^2*ordinary r a g x)

private theorem envelope_integrable {a g : ℝ} (ha : 0<a) (hg : 0<g) (r : Bool) :
    Integrable (envelope r a g) :=
  ((ordinary_integrable ha hg r).const_mul _).add ((variance_integrable ha hg r).const_mul _)

theorem error_integrable {a g : ℝ} (ha : 1≤a) (hg : 1≤g) (r : Bool) :
    Integrable (fun x => density r a g x-ordinary r a g x) := by
  have hap : 0<a := by linarith
  have hgp : 0<g := by linarith
  apply (envelope_integrable hap hgp r).mono'
    ((measurable_density r a g).aestronglyMeasurable.sub (ordinary_integrable hap hgp r).1)
  exact ae_of_all _ (pointwise_error ha hg r)

theorem density_integrable {a g : ℝ} (ha : 1≤a) (hg : 1≤g) (r : Bool) :
    Integrable (density r a g) := by
  have h := (error_integrable ha hg r).add (ordinary_integrable (by linarith : 0<a) (by linarith : 0<g) r)
  simpa only [Pi.add_def,sub_add_cancel] using h

theorem integral_abs_error {a g : ℝ} (ha : 1≤a) (hg : 1≤g) (r : Bool) :
    (∫ x, |density r a g x-ordinary r a g x|) ≤ (exp 1+3)/(a+g) := by
  have hap : 0<a := by linarith
  have hgp : 0<g := by linarith
  let b := a+g
  let w := (a/b)*(g/b)
  have hb : 0<b := add_pos hap hgp
  have hw : 0<w := mul_pos (div_pos hap hb) (div_pos hgp hb)
  calc
    _ ≤ ∫ x, envelope r a g x :=
      integral_mono (error_integrable ha hg r).abs (envelope_integrable hap hgp r)
        (pointwise_error ha hg r)
    _ = exp 1/b + (1/w)*(∫ x, (x-a/b)^2*ordinary r a g x) := by
      unfold envelope
      rw [integral_add ((ordinary_integrable hap hgp r).const_mul _)
        ((variance_integrable hap hgp r).const_mul _),integral_const_mul,integral_const_mul,
        ordinary_integral hap hgp r,mul_one]
    _ ≤ exp 1/b + (1/w)*((3/b)*w) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (ordinary_variance ha hg r) (show 0≤1/w by positivity))
    _ = _ := by change _=(exp 1+3)/b; field_simp

theorem integral_abs_displacement {a g : ℝ} (ha : 1≤a) (hg : 1≤g) (r : Bool) (d : ℝ) (hd : 0<d) :
    (∫ x, |x-a/(a+g)| *ordinary r a g x) ≤ d+3/(d*(a+g)) := by
  have hap : 0<a := by linarith
  have hgp : 0<g := by linarith
  let b := a+g
  let q := a/b
  have hb : 0<b := add_pos hap hgp
  have hq : 0<q := div_pos hap hb
  have hq' : q≤1 := (div_le_one hb).mpr (by dsimp [b]; linarith)
  have hqg : g/b ≤ 1 := (div_le_one hb).mpr (by dsimp [b]; linarith)
  have hmass : q*(g/b)≤1 := (mul_le_mul_of_nonneg_left hqg hq.le).trans (by simpa using hq')
  let G := fun x : ℝ => d*ordinary r a g x+(1/d)*((x-q)^2*ordinary r a g x)
  have hG : Integrable G :=
    ((ordinary_integrable hap hgp r).const_mul d).add ((variance_integrable hap hgp r).const_mul (1/d))
  have hbnd (x : ℝ) : |x-q| *ordinary r a g x ≤ G x := by
    have h : |x-q| ≤ d+(x-q)^2/d := by
      rw [←sub_le_iff_le_add',le_div_iff₀ hd]
      nlinarith [sq_abs (x-q),sq_nonneg (d-|x-q|)]
    exact (mul_le_mul_of_nonneg_right h (ordinary_nonneg hap hgp r x)).trans_eq (by dsimp [G]; ring)
  have hf : Integrable (fun x => |x-q| *ordinary r a g x) := by
    refine hG.mono' ((by fun_prop : Measurable (fun x : ℝ => |x-q|)).aestronglyMeasurable.mul
      (ordinary_integrable hap hgp r).1) (ae_of_all _ ?_)
    intro x
    simpa only [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (abs_nonneg _) (ordinary_nonneg hap hgp r x))]
      using hbnd x
  calc
    _ ≤ ∫ x, G x := integral_mono hf hG hbnd
    _ = d+(1/d)*(∫ x, (x-q)^2*ordinary r a g x) := by
      dsimp [G]
      rw [integral_add ((ordinary_integrable hap hgp r).const_mul _)
        ((variance_integrable hap hgp r).const_mul _),integral_const_mul,integral_const_mul,
        ordinary_integral hap hgp r,mul_one]
    _ ≤ d+(1/d)*((3/b)*(q*(g/b))) := by
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (ordinary_variance ha hg r) (show 0≤1/d by positivity))
    _ ≤ d+(1/d)*((3/b)*1) := by gcongr
    _ = _ := by dsimp [b]; field_simp

end DelayedUrn

end
end

/-! ## TestFunctions -/
section

noncomputable section
namespace DelayedUrn
open Real ProbabilityTheory MeasureTheory Filter

def tested (f : ℝ → ℝ) (r : Bool) (a g : ℝ) := ∫ x, f x*density r a g x

theorem weighted_integrable {f g : ℝ → ℝ} {M : ℝ} (hf : Measurable f)
    (hM : ∀ x, |f x|≤M) (hg : Integrable g) : Integrable (fun x => f x*g x) := by
  apply (hg.norm.const_mul M).mono' (hf.aestronglyMeasurable.mul hg.1)
  exact ae_of_all _ fun x => by
    change |f x*g x|≤M*|g x|
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hM x) (abs_nonneg _)

private theorem kernel_step (r : Bool) {a g : ℝ} (ha : 0<a) (hg : 0<g) (x : ℝ) :
    step (fun c u v => density c u v x) r a g=density r a g x := by
  by_cases h : 0<x ∧ x<1
  · simpa only [density,if_pos h] using harmonic ha hg h.1 h.2 r
  · simp [density,h,step]

theorem tested_stable {f : ℝ → ℝ} {M : ℝ} (hf : Measurable f) (hM : ∀ x, |f x|≤M)
    (r : Bool) {a g : ℝ} (ha : 1≤a) (hg : 1≤g) :
    step (tested f) r a g=tested f r a g := by
  let u := if r then a+1 else a
  let v := if r then g else g+1
  have hu : 1≤u := by cases r <;> simp [u] <;> linarith
  have hv : 1≤v := by cases r <;> simp [v] <;> linarith
  have hred := weighted_integrable hf hM (density_integrable hu hv true)
  have hgreen := weighted_integrable hf hM (density_integrable hu hv false)
  change a/(a+g)*(∫ x, f x*density true u v x)+g/(a+g)*(∫ x, f x*density false u v x)=_
  rw [←integral_const_mul,←integral_const_mul,←integral_add (hred.const_mul _) (hgreen.const_mul _)]
  apply integral_congr_ae
  apply ae_of_all; intro x
  have h := kernel_step r (by linarith : 0<a) (by linarith : 0<g) x
  change a/(a+g)*density true u v x+g/(a+g)*density false u v x=_ at h
  change a/(a+g)*(f x*density true u v x)+g/(a+g)*(f x*density false u v x)=f x*density r a g x
  rw [←h]; ring

theorem local_error {f : ℝ → ℝ} {M L : ℝ} (hf : Measurable f) (hM : ∀ x, |f x|≤M)
    (hL : 0≤L) (hlip : ∀ x y, |f x-f y|≤L*|x-y|) {a g : ℝ} (ha : 1≤a) (hg : 1≤g)
    (r : Bool) {d : ℝ} (hd : 0<d) :
    |tested f r a g-f (a/(a+g))| ≤ M*((exp 1+3)/(a+g))+L*(d+3/(d*(a+g))) := by
  let q := a/(a+g)
  let R := ordinary r a g
  let K := density r a g
  have h₀ := ordinary_integrable (by linarith : 0<a) (by linarith : 0<g) r
  have hc := ordinary_integral (by linarith : 0<a) (by linarith : 0<g) r
  have he := error_integrable ha hg r
  have hnp (x : ℝ) : 0≤R x := ordinary_nonneg (by linarith) (by linarith) r x
  have hM0 := (abs_nonneg (f 0)).trans (hM 0)
  have hi₁ : Integrable (fun x => f x*(K x-R x)) := weighted_integrable hf hM he
  have hi₂ : Integrable (fun x => (f x-f q)*R x) := by
    apply weighted_integrable (hf.sub measurable_const) (M:=M+M) _ h₀
    intro x; exact (abs_sub _ _).trans (add_le_add (hM x) (hM q))
  have hi₃ : Integrable (fun x => f q*R x) := h₀.const_mul _
  have hi₄ : Integrable (fun x => f x*(K x-R x)+(f x-f q)*R x) := hi₁.add hi₂
  have h₁ : (∫ x, f x*K x) = (∫ x, f x*(K x-R x))+(∫ x, (f x-f q)*R x)+f q := by
    have ha₁ : ∀ x, f x*K x=(f x*(K x-R x)+(f x-f q)*R x)+f q*R x := by intro x; ring
    simp_rw [ha₁]
    rw [integral_add hi₄ hi₃,integral_add hi₁ hi₂,integral_const_mul]
    change _+_+f q*(∫ x, ordinary r a g x)=_
    rw [hc,mul_one]
  change |(∫ x, f x*K x)-f q| ≤ _
  rw [h₁,add_sub_cancel_right]
  apply (abs_add_le ..).trans
  apply add_le_add
  · calc
      _ ≤ ∫ x, |f x*(K x-R x)| := abs_integral_le_integral_abs
      _ ≤ ∫ x, M*|K x-R x| := integral_mono hi₁.abs (he.abs.const_mul M) (fun x => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hM x) (abs_nonneg _))
      _ ≤ _ := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (integral_abs_error ha hg r) hM0
  · have hdisp : Integrable (fun x => |x-q| *R x) := by
      apply h₀.mono' ((by fun_prop : Measurable (fun x : ℝ => |x-q|)).aestronglyMeasurable.mul h₀.1)
      apply ae_of_all; intro x
      by_cases H : 0<x ∧ x<1
      · have hq : 0≤q := div_nonneg (by linarith) (by linarith)
        have hq' : q≤1 := (div_le_one (by linarith : 0<a+g)).mpr (by linarith)
        have hn : |x-q|≤1 := abs_le.mpr ⟨by linarith [H.1],by linarith [H.2]⟩
        change abs (|x-q| *R x) ≤ R x
        rw [abs_of_nonneg (mul_nonneg (abs_nonneg _) (hnp x))]
        simpa using mul_le_mul_of_nonneg_right hn (hnp x)
      · change abs (|x-q| *R x) ≤ R x
        simp [R,ordinary_zero H]
    calc
      _ ≤ ∫ x, |(f x-f q)*R x| := abs_integral_le_integral_abs
      _ ≤ ∫ x, L*(|x-q| *R x) := integral_mono hi₂.abs (hdisp.const_mul L) (fun x => by
        rw [abs_mul,abs_of_nonneg (hnp x),←mul_assoc]
        exact mul_le_mul_of_nonneg_right (hlip x q) (hnp x))
      _ ≤ _ := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (integral_abs_displacement ha hg r d hd) hL

end DelayedUrn

end
end

/-! ## LimitingLaw -/
section

/-! The limiting red fraction for the two-color urn with deterministic delay two. -/
noncomputable section
namespace DelayedUrn
open Real Filter MeasureTheory
open scoped Topology

def observable (f : ℝ → ℝ) (_ : Bool) (a g : ℝ) := f (a/(a+g))

theorem finite_error {f : ℝ → ℝ} {M L d a g : ℝ} (hf : Measurable f)
    (hM : ∀ x, |f x|≤M) (hL : 0≤L) (hlip : ∀ x y, |f x-f y|≤L*|x-y|)
    (ha : 1≤a) (hg : 1≤g) (r : Bool) (n : ℕ) (hd : 0<d) :
    |expectation n (observable f) r a g-tested f r a g| ≤
      M*((exp 1+3)/(a+g+n))+L*(d+3/(d*(a+g+n))) := by
  rw [←iterate_stable (f:=tested f) (fun c u v hu hv => tested_stable hf hM c hu hv) n r ha hg]
  apply equal_mass_bound n (observable f) (tested f) _ ha hg r
  intro c u v hu hv hb
  rw [←hb,abs_sub_comm]
  exact local_error hf hM hL hlip hu hv c hd

theorem limit_pending {f : ℝ → ℝ} {M L a g : ℝ} (hf : Measurable f)
    (hM : ∀ x, |f x|≤M) (hL : 0≤L) (hlip : ∀ x y, |f x-f y|≤L*|x-y|)
    (ha : 1≤a) (hg : 1≤g) (r : Bool) :
    Tendsto (fun n => expectation n (observable f) r a g) atTop (𝓝 (tested f r a g)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let d := ε/(2*(L+1))
  have hd : 0<d := by dsimp [d]; positivity
  have he : L*d<ε := by
    have hh : d*(2*(L+1))=ε := div_mul_cancel₀ ε (by positivity)
    nlinarith
  have hB : Tendsto (fun n : ℕ => a+g+(n:ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun n => show (n:ℝ)≤a+g+n by linarith) tendsto_natCast_atTop_atTop
  have hA : Tendsto (fun n : ℕ => (exp 1+3)/(a+g+n)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hB
  have hC : Tendsto (fun n : ℕ => (3/d)/(a+g+n)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hB
  have hF : Tendsto (fun n : ℕ => M*((exp 1+3)/(a+g+n))+L*(d+3/(d*(a+g+n))))
      atTop (𝓝 (L*d)) := by
    simpa only [mul_zero,add_zero,zero_add,div_div] using (hA.const_mul M).add ((hC.const_add d).const_mul L)
  filter_upwards [(tendsto_order.mp hF).2 ε he] with n hn
  rw [Real.dist_eq]
  exact (finite_error hf hM hL hlip ha hg r n hd).trans_lt hn

/-- Expected value of a test function of the active red fraction after the first
draw has determined a pending color and a further n draws have taken place. -/
def urnExpectation (n : ℕ) (f : ℝ → ℝ) (a g : ℝ) :=
  a/(a+g)*expectation n (observable f) true a g+g/(a+g)*expectation n (observable f) false a g

def initialDensity (a g x : ℝ) := if 0<x ∧ x<1 then kernel a g x else 0

theorem initial_mixture {a g : ℝ} (ha : 0<a) (hg : 0<g) (x : ℝ) :
    a/(a+g)*density true a g x+g/(a+g)*density false a g x=initialDensity a g x := by
  by_cases h : 0<x ∧ x<1
  · simpa only [density,initialDensity,if_pos h] using first_draw ha hg x
  · simp [density,initialDensity,h]

/-- Weak limiting law in bounded Lipschitz test functions. Masses include
every pair of positive integer starting counts. The displayed kernel has no
mass at the endpoints, and is explicitly expressed with the real Gamma function. -/
theorem red_fraction_limiting_law {a g : ℝ} (ha : 1≤a) (hg : 1≤g)
    (f : ℝ → ℝ) {M L : ℝ} (hf : Measurable f) (hM : ∀ x, |f x|≤M)
    (hL : 0≤L) (hlip : ∀ x y, |f x-f y|≤L*|x-y|) :
    Tendsto (fun n => urnExpectation n f a g) atTop (𝓝 (∫ x, f x*initialDensity a g x)) := by
  have h := ((limit_pending hf hM hL hlip ha hg true).const_mul (a/(a+g))).add
    ((limit_pending hf hM hL hlip ha hg false).const_mul (g/(a+g)))
  have hred := weighted_integrable hf hM (density_integrable ha hg true)
  have hgreen := weighted_integrable hf hM (density_integrable ha hg false)
  have he : a/(a+g)*tested f true a g+g/(a+g)*tested f false a g=∫ x, f x*initialDensity a g x := by
    unfold tested
    rw [←integral_const_mul,←integral_const_mul,←integral_add (hred.const_mul _) (hgreen.const_mul _)]
    apply integral_congr_ae; apply ae_of_all; intro x
    change a/(a+g)*(f x*density true a g x)+g/(a+g)*(f x*density false a g x)=f x*initialDensity a g x
    rw [←initial_mixture (by linarith : 0<a) (by linarith : 0<g)]
    ring
  exact he ▸ h

theorem initialDensity_integral {a g : ℝ} (ha : 1≤a) (hg : 1≤g) :
    (∫ x, initialDensity a g x)=1 := by
  have h := red_fraction_limiting_law ha hg (fun _ => 1) (M:=1) (L:=0) measurable_const
    (fun x => by norm_num) (by norm_num) (fun x y => by simp)
  have he (n : ℕ) : urnExpectation n (fun _ => 1) a g=1 := by
    change a/(a+g)*expectation n (fun _ _ _ => 1) true a g+
      g/(a+g)*expectation n (fun _ _ _ => 1) false a g=1
    rw [expect_one n true ha hg,expect_one n false ha hg,mul_one,mul_one,←add_div,div_self (by linarith)]
  simp only [he,one_mul] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

end DelayedUrn

end
end

/-! ## UrnMeasure -/
section

/-! Weak convergence of the actual finite-time probability measures. -/
noncomputable section
namespace DelayedUrn
open MeasureTheory Real Filter
open scoped ENNReal Topology

private theorem integrate_mix (f : ℝ → ℝ) (hf : Measurable f) {M : ℝ} (hM : ∀ x, |f x|≤M)
    (a g : ℝ) (ha : 1≤a) (hg : 1≤g) (μ ν : ProbabilityMeasure ℝ) :
    ∫ x, f x ∂(mixLaw a g ha hg μ ν) =
      a/(a+g)*(∫ x, f x ∂μ)+g/(a+g)*(∫ x, f x ∂ν) := by
  have i (m : ProbabilityMeasure ℝ) : Integrable f (m : Measure ℝ) :=
    Integrable.of_bound hf.aestronglyMeasurable M (ae_of_all _ hM)
  have hap : 0≤a/(a+g) := div_nonneg (by linarith) (by linarith)
  have hgp : 0≤g/(a+g) := div_nonneg (by linarith) (by linarith)
  change (∫ x, f x ∂(ENNReal.ofReal (a/(a+g)) • (μ : Measure ℝ) + ENNReal.ofReal (g/(a+g)) • (ν : Measure ℝ)))=_
  rw [integral_add_measure ((i μ).smul_measure ENNReal.ofReal_ne_top) ((i ν).smul_measure ENNReal.ofReal_ne_top)]
  simp only [integral_smul_measure,ENNReal.toReal_ofReal hap,ENNReal.toReal_ofReal hgp,smul_eq_mul]

private theorem integrate_drawLaw (f : ℝ → ℝ) (hf : Measurable f) {M : ℝ} (hM : ∀ x, |f x|≤M)
    (n : ℕ) (r : Bool) (a g : ℝ) (ha : 1≤a) (hg : 1≤g) :
    ∫ x, f x ∂(drawLaw n r a g ha hg)=expectation n (observable f) r a g := by
  induction n generalizing r a g with
  | zero => exact integral_dirac f _
  | succ n ih =>
    cases r <;> simp only [drawLaw,integrate_mix f hf hM,ih,expectation,step,if_true,
      Bool.false_eq_true,if_false]

private theorem initial_measurable {a g : ℝ} (ha : 1≤a) (hg : 1≤g) : Measurable (initialDensity a g) := by
  have h : initialDensity a g = fun x =>
      a/(a+g)*density true a g x+g/(a+g)*density false a g x :=
    funext fun x => (initial_mixture (by linarith : 0<a) (by linarith : 0<g) x).symm
  rw [h]
  exact ((measurable_density true a g).const_mul _).add ((measurable_density false a g).const_mul _)

private theorem initial_nonneg {a g : ℝ} (ha : 1≤a) (hg : 1≤g) (x : ℝ) : 0 ≤ initialDensity a g x := by
  by_cases h : 0<x ∧ x<1
  · have g₀ := Gamma_pos_of_pos (show 0<a+g by linarith)
    have g₁ := Gamma_pos_of_pos (show 0<a+1-x by linarith [h.2])
    have g₂ := Gamma_pos_of_pos (show 0<g+1-(1-x) by linarith [h.1])
    have hx := h.1
    have hy : 0<1-x := by linarith [h.2]
    simp only [initialDensity,if_pos h,kernel,factor]
    positivity
  · simp [initialDensity,h]

def limitLaw (a g : ℝ) (ha : 1≤a) (hg : 1≤g) : ProbabilityMeasure ℝ := by
  refine ⟨volume.withDensity (fun x => ENNReal.ofReal (initialDensity a g x)),⟨?_⟩⟩
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  have hi : Integrable (initialDensity a g) := by
    by_contra hh
    have h := integral_undef hh
    rw [initialDensity_integral ha hg] at h
    exact one_ne_zero h
  rw [←ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (initial_nonneg ha hg)),
    initialDensity_integral ha hg,ENNReal.ofReal_one]

theorem density_formula (a g x : ℝ) (hx : 0<x) (hx' : x<1) :
    initialDensity a g x = (a*g*Gamma (a+g)/(a+g)) *
      (x^(a-1-x)*(1-x)^(g-2+x))/(Gamma (a+1-x)*Gamma (g+x)) := by
  simp only [initialDensity,if_pos (And.intro hx hx'),kernel,factor,
    show g-1-(1-x)=g-2+x by ring,show g+1-(1-x)=g+x by ring]
  rw [div_mul_eq_div_div]
  ring

/-- The distribution of the active red fraction converges weakly to the
probability measure with the given Gamma density, for every pair of positive
integer initial counts (and all real starting masses at least one). -/
theorem weak_convergence (a g : ℝ) (ha : 1≤a) (hg : 1≤g) :
    Tendsto (fun n => urnLaw n a g ha hg) atTop (𝓝 (limitLaw a g ha hg)) := by
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  rintro f ⟨C,hC⟩ ⟨L,hL⟩
  have hM (x : ℝ) : |f x| ≤ C+|f 0| := by
    have h := hC x 0
    rw [Real.dist_eq] at h
    simpa only [sub_add_cancel] using (abs_add_le (f x-f 0) (f 0)).trans (add_le_add h (le_refl |f 0|))
  have lim := red_fraction_limiting_law ha hg f hL.continuous.measurable hM L.coe_nonneg
    (fun x y => by simpa only [Real.dist_eq] using hL.dist_le_mul x y)
  have he (n : ℕ) : (∫ x, f x ∂(urnLaw n a g ha hg))=urnExpectation n f a g := by
    unfold urnLaw urnExpectation
    rw [integrate_mix f hL.continuous.measurable hM,integrate_drawLaw f hL.continuous.measurable hM,
      integrate_drawLaw f hL.continuous.measurable hM]
  simp_rw [he]
  change Tendsto _ _ (𝓝 (∫ x, f x ∂volume.withDensity (fun x => ENNReal.ofReal (initialDensity a g x))))
  rw [integral_withDensity_eq_integral_toReal_smul (initial_measurable ha hg).ennreal_ofReal
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)) f]
  simpa only [ENNReal.toReal_ofReal (initial_nonneg ha hg _),smul_eq_mul,mul_comm] using lim

end DelayedUrn

end
end

end OMA.S_krnc_two_draw_delayed_polya_urn_law

open OMA.S_krnc_two_draw_delayed_polya_urn_law

theorem OMA.solution : type_of% @OMA.S_krnc_two_draw_delayed_polya_urn_law.main := by
  intro a g ha hg
  refine ⟨DelayedUrn.limitLaw a g ha hg, ?_, DelayedUrn.weak_convergence a g ha hg⟩
  change MeasureTheory.volume.withDensity (fun x => ENNReal.ofReal (DelayedUrn.initialDensity a g x)) = _
  congr 1
  funext x
  by_cases hx : 0<x ∧ x<1
  · simp only [explicitDensity, if_pos hx, DelayedUrn.density_formula a g x hx.1 hx.2]
  · simp [explicitDensity, DelayedUrn.initialDensity, hx]

