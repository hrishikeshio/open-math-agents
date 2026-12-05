import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Tactic

/-! Bender and Canfield’s maximum-degree question for the edge overlap with a uniformly chosen labeled tree. Option (Fin n) supplies n+1 vertices.
Formalization by Hrishikesh Huilgolkar with AI assistance. -/

namespace OMA.S_bender_canfield_degree_scale_tree_overlap
open Filter
open scoped Classical Topology

abbrev Graphs := (n : ℕ) → SimpleGraph (Option (Fin n))

noncomputable def vertices (n : ℕ) : ℝ := (Fintype.card (Fin n) : ℝ) + 1
noncomputable def mean (G : Graphs) (n : ℕ) : ℝ := (2*((G n).edgeFinset.card : ℝ))/vertices n
noncomputable def degreeFraction (G : Graphs) (n : ℕ) : ℝ := ((G n).maxDegree : ℝ)/vertices n

noncomputable def probability (G : Graphs) (n k : ℕ) : ℝ :=
  (Nat.card {T : {S : SimpleGraph (Option (Fin n)) // S.IsTree} //
    Nat.card (T.1 ⊓ G n).edgeSet=k} : ℝ) / Nat.card {S : SimpleGraph (Option (Fin n)) // S.IsTree}

noncomputable def discrepancy (G : Graphs) (k n : ℕ) : ℝ :=
  probability G n k - Real.exp (-(mean G n)) * (mean G n)^k / k.factorial

theorem main :
    (∀ G : Graphs, (∀ k : ℕ, Tendsto (discrepancy G k) atTop (𝓝 0)) ↔
      ∀ M ε : ℝ, 0 < ε → ∀ᶠ n in atTop, mean G n ≤ M → degreeFraction G n < ε) ∧
    (∀ α : ℝ, 0 < α → ∃ G : Graphs, (∀ n, degreeFraction G n ≤ α) ∧
      (∀ n, mean G n ≤ 2) ∧ ¬ Tendsto (discrepancy G 0) atTop (𝓝 0)) := by
  sorry

end OMA.S_bender_canfield_degree_scale_tree_overlap
