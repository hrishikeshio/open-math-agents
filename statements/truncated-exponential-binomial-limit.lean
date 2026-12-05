import Mathlib

/-! The binomial sum in MathOverflow 490122, its explicit fixed-parameter limit and both iterated limits.
Formalization by Hrishikesh Huilgolkar with AI assistance. -/

namespace OMA.S_truncated_exponential_binomial_limit
open Filter Finset MeasureTheory Set
open scoped Topology

noncomputable def finiteSum (n : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ range n, (-1:ℝ)^(i+1) * n.choose (i+1) / (i+1) *
    ((∑ m ∈ range (i+2), x^((m:ℤ)-(i+1)) / m.factorial) - 1)

noncomputable def exponentialIntegral (x : ℝ) : ℝ :=
  ∫ s in Ioi x, Real.exp (-s)/s

theorem main :
    (∀ x : ℝ, 1 ≤ x → Tendsto (fun n => finiteSum n x) atTop
      (𝓝 (-Real.eulerMascheroniConstant - Real.exp x * exponentialIntegral x))) ∧
    Tendsto (fun x : ℝ => -Real.eulerMascheroniConstant - Real.exp x * exponentialIntegral x)
      atTop (𝓝 (-Real.eulerMascheroniConstant)) ∧
    ∃ f : ℕ → ℝ, (∀ n, Tendsto (finiteSum n) atTop (𝓝 (f n))) ∧
      Tendsto f atTop (𝓝 (-Real.eulerMascheroniConstant)) := by
  sorry

end OMA.S_truncated_exponential_binomial_limit
