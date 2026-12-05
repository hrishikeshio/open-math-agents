import Mathlib.Probability.Distributions.Beta
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic

/-! Nguyen and Gupta, Remark 25, arXiv:2603.21914. The integer m is J-2,
where J is the number of categories. The last share is determined by the
displayed shares. The Boolean selects generalized Dirichlet (false) or
Beta–Liouville (true). The latter uses Dirichlet angular breaks.
Formalization by Hrishikesh Huilgolkar with AI assistance. -/
namespace TwoComponentMixtures
open ProbabilityTheory MeasureTheory

/-- Proportions left by successive beta stick breaks, including the final remainder. -/
def share : (m : ℕ) → (Fin m → ℝ) → Fin (m+1) → ℝ
  | 0, _, _ => 1
  | m+1, z, i => Fin.cases (z 0) (fun j => (1-z 0)*share m (fun k => z k.succ) j) i

/-- Generalized Dirichlet uses the beta coordinate for its first share.
Beta–Liouville uses it for the sum of the displayed shares. In both cases
the omitted last share is one minus the sum of the displayed coordinates. -/
def observeShares (isLiouville : Bool) (m : ℕ) (z : ℝ × (Fin m → ℝ)) (i : Fin (m+1)) : ℝ :=
  if isLiouville then z.1*share m z.2 i else
    Fin.cases z.1 (fun j : Fin m => (1-z.1)*share m z.2 j.castSucc) i

/-- The first beta law and the independent breaks of the remaining share. -/
structure Shapes (m : ℕ) where
  firstA : ℝ
  firstB : ℝ
  breakA : Fin m → ℝ
  breakB : Fin m → ℝ

/-- For the Dirichlet angular law, the second shape of a break is the
sum of the later angular shapes. Consecutive second shapes therefore differ
by the next first shape, with the last second shape the last angular shape. -/
def admissible (liouville : Bool) (m : ℕ) (p : Shapes m) : Prop :=
  0 < p.firstA ∧ 0 < p.firstB ∧ (∀ i, 0 < p.breakA i ∧ 0 < p.breakB i) ∧
  (liouville = true → ∀ i j : Fin m, j.val = i.val+1 → p.breakB i = p.breakA j+p.breakB j)

noncomputable def familyLaw (b : Bool) (m : ℕ) (p : Shapes m) : Measure (Fin (m+1) → ℝ) :=
  ((betaMeasure p.firstA p.firstB).prod
    (Measure.pi (fun i => betaMeasure (p.breakA i) (p.breakB i)))).map (observeShares b m)

/-- Identifiability of mixtures with fewer than the number of categories. -/
def Identifiable (b : Bool) (m : ℕ) : Prop :=
  ∀ (k l : ℕ), 0 < k → k < m+2 → 0 < l → l < m+2 →
    ∀ (P : Fin k → Shapes m) (Q : Fin l → Shapes m),
      (∀ i, admissible b m (P i)) → (∀ i, admissible b m (Q i)) →
      Function.Injective P → Function.Injective Q →
      ∀ (w : Fin k → ℝ) (v : Fin l → ℝ),
        (∀ i, 0 < w i) → (∀ i, 0 < v i) → (∑ i, w i)=1 → (∑ i, v i)=1 →
        (∑ i, ENNReal.ofReal (w i) • familyLaw b m (P i)) =
        (∑ i, ENNReal.ofReal (v i) • familyLaw b m (Q i)) →
        ∃ e : Fin k ≃ Fin l, ∀ i, P i=Q (e i) ∧ w i=v (e i)
end TwoComponentMixtures

namespace OMA.S_nguyen_gupta_small_generalized_dirichlet_mixtures
open TwoComponentMixtures

theorem main : ∀ (b : Bool) (m : ℕ), 0 < m → ¬ Identifiable b m := by
  sorry

end OMA.S_nguyen_gupta_small_generalized_dirichlet_mixtures
