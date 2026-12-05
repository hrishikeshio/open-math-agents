import Mathlib

/-! Vincent Vatter asks which limiting derangement probabilities are attainable
in the first follow-up immediately after Question 4.3 in "An Assortment of
Problems in Permutation Patterns" (DMTCS, printed p. 18). An infinite
class of finite permutations has at least one permutation at every length:
any longer member contains patterns of every shorter length.
https://dmtcs.episciences.org/en/articles/17543/download#page=18
-/

namespace OMA.S_vatter_attainable_derangement_limits
open Filter
open scoped Topology

abbrev Permutation (n : ℕ) := Equiv.Perm (Fin n)

/-- Classical containment by an order-preserving selection of positions. -/
def contains {m n : ℕ} (σ : Permutation m) (π : Permutation n) : Prop :=
  ∃ f : Fin m ↪o Fin n, ∀ i j, σ i < σ j ↔ π (f i) < π (f j)

/-- The counting proportion of permutations without fixed points. -/
noncomputable def proportion (C : (n : ℕ) → Set (Permutation n)) (n : ℕ) : ℝ :=
  (Nat.card {π : Permutation n // π ∈ C n ∧ ∀ i, π i ≠ i} : ℝ) / Nat.card (C n)

theorem main : ∀ p : ℝ, p ∈ Set.Icc (0 : ℝ) 1 ↔
    ∃ C : (n : ℕ) → Set (Permutation n),
      (∀ {m n : ℕ} {σ : Permutation m} {π : Permutation n},
        π ∈ C n → contains σ π → σ ∈ C m) ∧
      (∀ n : ℕ, (C n).Nonempty) ∧
      Tendsto (proportion C) atTop (𝓝 p) := by
  sorry

end OMA.S_vatter_attainable_derangement_limits
