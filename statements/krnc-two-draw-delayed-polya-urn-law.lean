import Mathlib

/-! Exact limiting law for the constant two-draw delay in MathOverflow 347210.
The first two draws use the original urn. The waiting ball from draw i joins before draw i+2. -/

namespace OMA.S_krnc_two_draw_delayed_polya_urn_law

noncomputable section

open MeasureTheory Real Filter
open scoped ENNReal Topology

def mixLaw (a g : ℝ) (ha : 1≤a) (hg : 1≤g) (μ ν : ProbabilityMeasure ℝ) :
    ProbabilityMeasure ℝ := by
  refine ⟨ENNReal.ofReal (a/(a+g)) • (μ : Measure ℝ) + ENNReal.ofReal (g/(a+g)) • (ν : Measure ℝ), ⟨?_⟩⟩
  have hp : 0<a+g := by linarith
  simp only [Measure.add_apply,Measure.smul_apply,measure_univ,smul_eq_mul,mul_one]
  rw [←ENNReal.ofReal_add (div_nonneg (by linarith) hp.le) (div_nonneg (by linarith) hp.le),
    ←add_div,div_self hp.ne',ENNReal.ofReal_one]

/-- Finite law of the active red proportion from a state with one waiting ball.
Each transition samples from the active masses and then incorporates the waiting color. -/
def drawLaw : (n : ℕ) → Bool → (a g : ℝ) → 1≤a → 1≤g → ProbabilityMeasure ℝ
  | 0, _, a, g, _, _ => ⟨Measure.dirac (a/(a+g)),inferInstance⟩
  | n+1, true, a, g, ha, hg =>
    mixLaw a g ha hg (drawLaw n true (a+1) g (by linarith) hg) (drawLaw n false (a+1) g (by linarith) hg)
  | n+1, false, a, g, ha, hg =>
    mixLaw a g ha hg (drawLaw n true a (g+1) ha (by linarith)) (drawLaw n false a (g+1) ha (by linarith))

def urnLaw (n : ℕ) (a g : ℝ) (ha : 1≤a) (hg : 1≤g) : ProbabilityMeasure ℝ :=
  mixLaw a g ha hg (drawLaw n true a g ha hg) (drawLaw n false a g ha hg)

def explicitDensity (a g x : ℝ) : ℝ :=
  if 0<x ∧ x<1 then
    (a*g*Gamma (a+g)/(a+g)) *
    (x^(a-1-x)*(1-x)^(g-2+x))/(Gamma (a+1-x)*Gamma (g+x))
  else 0

theorem main : ∀ a g : ℕ, ∀ (ha : (1:ℝ) ≤ a) (hg : (1:ℝ) ≤ g),
    ∃ μ : ProbabilityMeasure ℝ,
      (μ : Measure ℝ) = volume.withDensity (fun x => ENNReal.ofReal (explicitDensity a g x)) ∧
      Tendsto (fun n => urnLaw n a g ha hg) atTop (𝓝 μ) := by
  sorry

end

end OMA.S_krnc_two_draw_delayed_polya_urn_law

