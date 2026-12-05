import Mathlib

/-! Vamshi Jandhyala, *Does the smallest enclosing copy fit?*, version 4,
Corollary 2 and Conjecture 4. Corollary 2 identifies the large-sample
containment probability with the explicit integral below. This statement
asks for its exact range over all nondegenerate side triples and all cases
of equality at the minimum. The kernel checks the range from the integral.
The sampling-limit identification is the author's published result.
https://doi.org/10.5281/zenodo.24406642
The three integral definitions come from the author's MIT-licensed code.
https://github.com/jvvk/mathematics/blob/f52fbecf065ff886db58cd2d6d1a3c9e25c2e336/smallest-enclosing-copy/lean/EnclosingCopy/Enclosing/Triangle.lean
Formalization of the range result by Hrishikesh Huilgolkar, with AI assistance. -/

/-
MIT License

Copyright (c) 2026 Vamshi Jandhyala

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

namespace OMA.S_jandhyala_triangle_containment_range

namespace Enclosing

open intervalIntegral Real

/-- `f(x) = (1 - x²)₊`. -/
noncomputable def fpos (x : ℝ) : ℝ := max 0 (1 - x ^ 2)

/-- `g(α, β) = E[(1 - (α U₁ + β U₂)²)₊]`. -/
noncomputable def gfun (α β : ℝ) : ℝ :=
  (1 / 4) * ∫ u in (-1 : ℝ)..1, ∫ v in (-1 : ℝ)..1, fpos (α * u + β * v)

/-- The triangle formula of Corollary 2, as a function of the squared side lengths. -/
noncomputable def ptri (A B C : ℝ) : ℝ :=
  (1 / (2 * (A + B + C))) * (A * gfun (B / A) (C / A) + B * gfun (A / B) (C / B) +
    C * gfun (A / C) (B / C))

end Enclosing

/-- Strict triangle inequalities and positive ordinary side lengths; any ordering is allowed. -/
def TriangleSides (x y z : ℝ) : Prop :=
  0<x ∧ 0<y ∧ 0<z ∧ x<y+z ∧ y<x+z ∧ z<x+y

/-- Jandhyala's integral uses the squares of the three side lengths. -/
noncomputable def probability (x y z : ℝ) : ℝ := Enclosing.ptri (x^2) (y^2) (z^2)

theorem main :
    (∀ p : ℝ, (∃ x y z : ℝ, TriangleSides x y z ∧ probability x y z=p) ↔
      p ∈ Set.Ico (13/48) (25/72)) ∧
    (∀ x y z : ℝ, TriangleSides x y z → (probability x y z=13/48 ↔ x=y ∧ y=z)) := by
  sorry

end OMA.S_jandhyala_triangle_containment_range

