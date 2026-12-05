import Mathlib

/-! Dan’s sharp area-ratio conjecture. The two arcs share their chord and their length. The polygon closes along the chord.
Formalized by Hrishikesh Huilgolkar with AI assistance. -/

namespace OMA.S_polygonal_arc_circular_segment_area_ratio
open Real Set
noncomputable section
def segmentNumerator (x : ℝ) := x - sin x * cos x

/-- Four times the unit-length circular segment area as a function of its half-angle. -/
def circleArea (x : ℝ) := segmentNumerator x / x^2

def cross (u v : ℂ) : ℝ := u.re*v.im-u.im*v.re

/-- Four times the signed shoelace area of a chain of displacement
vectors closed by the straight segment back to its initial point. -/
def signedArea4 : List ℂ → ℝ
  | [] => 0
  | u :: edges => 2*cross u edges.sum + signedArea4 edges

def steps (n : ℕ) (p : ℕ → ℂ) := List.ofFn (fun i : Fin n => p (i.val+1)-p i.val)

/-- Distinct vertices and disjoint edge interiors, including the closing base. -/
def SimplePolygon (n : ℕ) (p : ℕ → ℂ) : Prop :=
  (∀ i j, i<j → j≤n → p i ≠ p j) ∧
  (∀ i j, i<n → j<n → i ≠ j →
    Disjoint (openSegment ℝ (p i) (p (i+1))) (segment ℝ (p j) (p (j+1)))) ∧
  (∀ i, i<n → Disjoint (openSegment ℝ (p i) (p (i+1))) (segment ℝ (p 0) (p n))) ∧
  (∀ i, 0 < i → i<n → p i ∉ segment ℝ (p 0) (p n))

/-- The common free length is normalized to one. The numerator and
denominator use the same factor of four in their respective area formulas. -/
def areaRatios (n : ℕ) : Set ℝ :=
  {s | ∃ (p : ℕ → ℂ) (θ : ℝ), SimplePolygon n p ∧ θ ∈ Ioo 0 π ∧
    (∑ i : Fin n, ‖p (i.val+1)-p i.val‖) = 1 ∧ ‖p n-p 0‖=sinc θ ∧
    s = |signedArea4 (steps n p)| / circleArea θ}

theorem main :
    ∀ n : ℕ, 2 ≤ n → IsLUB (areaRatios n) (sqrt (1-(1/(n:ℝ))^2)) := by
  sorry

end
end OMA.S_polygonal_arc_circular_segment_area_ratio
