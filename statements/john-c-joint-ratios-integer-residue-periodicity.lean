import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.ModEq
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! John C’s integer conjecture, with nontrivial moduli. Frequencies count visits to every half-open rectangle of the unit square.
Formalization by Hrishikesh Huilgolkar with AI assistance. -/

namespace OMA.S_john_c_joint_ratios_integer_residue_periodicity
open Filter Finset
open scoped Topology Classical

noncomputable def ratio (x : ℕ → ℕ) (s n : ℕ) : ℝ := x (n+s) / (x n : ℝ)

noncomputable def frequency (x : ℕ → ℕ) (a b c d : ℝ) (n : ℕ) : ℝ :=
  (((range n).filter (fun j => Int.fract (ratio x 1 j) ∈ Set.Ico a b ∧
    Int.fract (ratio x 2 j) ∈ Set.Ico c d)).card : ℝ) / n

theorem main :
    ∀ x : ℕ → ℕ, (∀ n, 0 < x n) → (∃ C : ℝ, ∀ n, ratio x 1 n ≤ C) →
      (∀ a b c d : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → 0 ≤ c → c ≤ d → d ≤ 1 →
        Tendsto (frequency x a b c d) atTop (𝓝 ((b-a)*(d-c)))) →
      ∃ d : ℕ, 1 ≤ d ∧ ∀ k : ℕ, 2 ≤ k → Nat.Coprime k d →
        ¬ ∃ P : ℕ, 0 < P ∧ Function.Periodic (fun n => x n % k) P := by
  sorry

end OMA.S_john_c_joint_ratios_integer_residue_periodicity
