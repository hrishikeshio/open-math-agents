import Mathlib

/-! MathOverflow question 516096. The rows and columns start at one. A permutation assigns a letter to each position.
Formalization by Hrishikesh Huilgolkar with AI assistance. -/

namespace OMA.S_barred_permutation_diagonal_a137550
open scoped Classical

def qualifies {n : ℕ} (p : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j k, i<j → j<k → p j<p k → p k<p i →
    ∃ u v, j<u ∧ u<v ∧ v<k ∧ p i<p v ∧ p v<p u

theorem main :
    ∀ T : ℕ → ℕ → ℤ, T 1 1=1 →
      (∀ n, T (n+2) 1=T (n+1) (n+1)) →
      (∀ n, T (n+2) 2=2*T (n+1) 1) →
      (∀ n j, j+3≤n+2 → T (n+2) (j+3)=T (n+2) (j+2)+2*T (n+1) (j+2)-T (n+1) (j+1)) →
      ∀ n : ℕ, T (n+1) (n+1)=(Fintype.card {p : Equiv.Perm (Fin (n+1)) // qualifies p} : ℤ) := by
  sorry

end OMA.S_barred_permutation_diagonal_a137550
