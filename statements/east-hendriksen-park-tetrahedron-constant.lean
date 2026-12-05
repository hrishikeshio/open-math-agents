import Mathlib

/-! James East, Michael Hendriksen and Laurence Park, *On the enumeration of
integer tetrahedra* (2023), Conjecture 4.1. The authors propose the leading
coefficient 1/229024 for the number of congruence classes at each perimeter.
https://arxiv.org/pdf/2112.00899#page=12

Formalization by Hrishikesh Huilgolkar with AI assistance. -/

namespace OMA.S_east_hendriksen_park_tetrahedron_constant
open Matrix Finset Filter
open scoped Matrix Topology

abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ
abbrev IntEdges (n : ℕ) := Fin 6 → Fin (n+1)

/-- Squared edge lengths of four labeled vertices after translating the
first vertex to zero. The three columns of M are the remaining vertices. -/
def squaredEdges (M : Mat) : Fin 6 → ℝ :=
  let fromOrigin (j : Fin 3) := ∑ k, (M k j)^2
  let between (i j : Fin 3) := ∑ k, (M k i-M k j)^2
  ![fromOrigin 0,fromOrigin 1,fromOrigin 2,between 0 1,between 0 2,between 1 2]

/-- Six positive integer lengths of perimeter n which occur in a
nondegenerate Euclidean tetrahedron. -/
def valid (n : ℕ) (l : IntEdges n) : Prop :=
  (∑ i, (l i).val)=n ∧ (∀ i, 0 < ((l i).val:ℝ)) ∧
    ∃ M : Mat, M.det ≠ 0 ∧ squaredEdges M = fun i => ((l i).val:ℝ)^2

abbrev Marked (n : ℕ) := {l : IntEdges n // valid n l}

/-- The edge with the permuted endpoints. The edge order is 01,02,03,12,13,23. -/
def movedEdge (g : Equiv.Perm (Fin 4)) (e : Fin 6) : Fin 6 :=
  let left : Fin 6 → Fin 4 := ![0,0,0,1,1,2]
  let right : Fin 6 → Fin 4 := ![1,2,3,2,3,3]
  let index : Fin 4 → Fin 4 → Fin 6 := !![0,0,1,2; 0,0,3,4; 1,3,0,5; 2,4,5,0]
  index (g (left e)) (g (right e))

/-- Modulo permutations of four vertices, the six distances determine
a nondegenerate Euclidean tetrahedron up to isometry, including reflection. -/
noncomputable def unlabeledCount (n : ℕ) : ℕ := Nat.card
  (Quot (fun l l' : Marked n => ∃ g : Equiv.Perm (Fin 4),
    ∀ e : Fin 6, l.val (movedEdge g e)=l'.val e))

theorem main :
    Tendsto (fun n : ℕ => (unlabeledCount n:ℝ)/(n:ℝ)^5) atTop (𝓝 (1/(229024:ℝ))) := by
  sorry

end OMA.S_east_hendriksen_park_tetrahedron_constant
