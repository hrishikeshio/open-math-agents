import Mathlib

/-! Adin, Hegedüs and Roichman, Conjecture 7.12. CycleType records the nontrivial cycles of a permutation.
Formalization by Hrishikesh Huilgolkar with AI assistance. -/

namespace OMA.S_cellini_cyclic_descent_support_rotation
open Equiv Equiv.Perm Finset

def successor {k : ℕ} (i : Fin (k+1)) : Fin (k+1) :=
  if h : i.val+1 < k+1 then ⟨i.val+1,h⟩ else 0

def descents {k : ℕ} (p : Perm (Fin (k+1))) : Finset (Fin (k+1)) :=
  univ.filter fun i => p (successor i) < p i

def closedUnderRotation {k : ℕ} (p : Perm (Fin (k+1))) : Prop :=
  ∀ q, IsConj p q → ∃ t, IsConj p t ∧ ∀ i, successor i ∈ descents t ↔ i ∈ descents q

theorem main :
    ∀ k : ℕ, 0 < k → ∀ p : Perm (Fin (k+1)),
      closedUnderRotation p ↔ (k=2 ∨ k=3) ∧ p.cycleType={k} := by
  sorry

end OMA.S_cellini_cyclic_descent_support_rotation
