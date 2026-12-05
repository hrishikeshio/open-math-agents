import Mathlib

/-! Igor asked which transformations preserve the von Mises family on the circle.
This is the common-map question in the first paragraph of MathOverflow 173099.
The subsequent equation for a specified pair has different quantifiers. In 2014
whuber proposed rotations and reflections for the family-wide question.
https://mathoverflow.net/questions/173099
https://stats.stackexchange.com/questions/105905/
-/

namespace OMA.S_common_map_von_mises_rigidity
open MeasureTheory Filter

noncomputable scoped instance : MeasurableSpace Circle := borel Circle
scoped instance : BorelSpace Circle := ⟨rfl⟩

/-- A normalized exponential tilt of circle Haar measure.
A nonzero Cartesian parameter has strictly positive concentration. -/
noncomputable def law (p : ℝ × ℝ) : Measure Circle :=
  (Measure.haar : Measure Circle).tilted (fun x : Circle =>
    p.1 * (x : ℂ).re + p.2 * (x : ℂ).im)

theorem main : ∀ T : Circle → Circle, Measurable T →
    ((∀ p : ℝ × ℝ, p ≠ 0 → ∃ q : ℝ × ℝ, q ≠ 0 ∧ (law p).map T = law q) ↔
      ∃ w : Circle,
        (∀ᵐ (x : Circle) ∂(Measure.haar : Measure Circle), T x = w * x) ∨
        (∀ᵐ (x : Circle) ∂(Measure.haar : Measure Circle), T x = w * x⁻¹)) := by
  sorry
end OMA.S_common_map_von_mises_rigidity
