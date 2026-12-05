import Mathlib

/-! Cowan, Conjectures 11 and 12. The class of separable permutations avoids
2413 and 3142. The probability is uniform over the entire class at each n.
Formalization by Hrishikesh Huilgolkar with AI assistance. -/

open Filter
open scoped Topology

namespace SeparableSource

def WordAvoids {n : ℕ} {α : Type*} [LT α] (f : Fin n → α) : Prop :=
  ∀ i j k l, i < j → j < k → k < l →
    ¬ (f k < f i ∧ f i < f l ∧ f l < f j) ∧
    ¬ (f j < f l ∧ f l < f i ∧ f i < f k)

def Separable {n : ℕ} (π : Equiv.Perm (Fin n)) : Prop := WordAvoids π

def miss {n : ℕ} (π : Equiv.Perm (Fin n)) (d : ℤ) : Prop :=
  ∀ i, (π i : ℤ) - (i : ℤ) ≠ d

noncomputable def sepCount (n : ℕ) : ℕ :=
  Nat.card {π : Equiv.Perm (Fin n) // Separable π}

noncomputable def missCount (n : ℕ) (d : ℤ) : ℕ :=
  Nat.card {π : Equiv.Perm (Fin n) // Separable π ∧ miss π d}

noncomputable def q (n : ℕ) (d : ℤ) : ℝ := (missCount n d : ℝ) / (sepCount n : ℝ)

noncomputable def cowanConstant : ℝ := 1 / (Real.pi * (3 * Real.sqrt 2 - 4))

def PositiveLogLaw : Prop :=
  ∃ C : ℝ, 0 < C ∧ Tendsto (fun n : ℕ => Real.log n * q n 0) atTop (𝓝 C)

noncomputable def ExactLogLaw : Prop :=
  Tendsto (fun n : ℕ => Real.log n * q n 0) atTop (𝓝 cowanConstant)

end SeparableSource

namespace OMA.S_cowan_separable_derangements_logarithmic_law

theorem main : SeparableSource.PositiveLogLaw := by
  sorry

end OMA.S_cowan_separable_derangements_logarithmic_law
