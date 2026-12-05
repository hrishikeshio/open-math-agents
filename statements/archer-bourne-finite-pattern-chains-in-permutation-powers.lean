import Mathlib

/-! Archer and Bourne’s higher-power pattern-counting question, for permutations avoiding 312 and 321. Each of finitely many tests specifies a positive power and a forbidden classical pattern.
Formalization by Hrishikesh Huilgolkar with AI assistance. -/

namespace OMA.S_archer_bourne_finite_pattern_chains_in_permutation_powers
open scoped Polynomial PowerSeries

def containsPattern {k n : ℕ} (σ : Equiv.Perm (Fin k)) (p : Equiv.Perm (Fin n)) : Prop :=
  ∃ f : Fin k ↪o Fin n, ∀ i j, σ i < σ j ↔ p (f i) < p (f j)

noncomputable def p312 : Equiv.Perm (Fin 3) :=
  Equiv.ofBijective (fun i : Fin 3 => ![2, 0, 1] i) (by decide)
noncomputable def p321 : Equiv.Perm (Fin 3) :=
  Equiv.ofBijective (fun i : Fin 3 => ![2, 1, 0] i) (by decide)

noncomputable def choices {t : ℕ} (k e : Fin t → ℕ)
    (σ : (i : Fin t) → Equiv.Perm (Fin (k i))) (n : ℕ) : Finset (Equiv.Perm (Fin n)) := by
  classical
  exact Finset.univ.filter fun p => ¬ containsPattern p312 p ∧ ¬ containsPattern p321 p ∧
    ∀ i, ¬ containsPattern (σ i) (p^(e i))

theorem main :
    ∀ (t : ℕ) (k e : Fin t → ℕ) (σ : (i : Fin t) → Equiv.Perm (Fin (k i))),
      (∀ i, 0 < e i) → ∃ Q P : ℚ[X], Q.eval 0=1 ∧
      (Q : ℚ⟦X⟧) * PowerSeries.mk (fun n => ((choices k e σ n).card : ℚ)) = (P : ℚ⟦X⟧) := by
  sorry

end OMA.S_archer_bourne_finite_pattern_chains_in_permutation_powers
