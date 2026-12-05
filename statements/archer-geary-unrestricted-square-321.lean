import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic

/-! The Archer–Geary unrestricted square-321 counting question. A fully explicit recurrence gives the proposed counts.
Formalized by Hrishikesh Huilgolkar with AI assistance. -/

namespace OMA.S_archer_geary_unrestricted_square_321

def Avoids312 {n : ℕ} (p : Fin n → Fin n) : Prop :=
  ∀ i j k, i < j → j < k → ¬(p j < p k ∧ p k < p i)

def Avoids321 {n : ℕ} (p : Fin n → Fin n) : Prop :=
  ∀ i j k, i < j → j < k → ¬(p k < p j ∧ p j < p i)

/-- Number predicted for a nonempty indecomposable of length n. The three
terms count a reversal, the three-block family and equal-packet rotations. -/
def componentCount (n : ℕ) : ℕ :=
  if n = 0 then 0 else
    1 + ((Finset.range n).sum fun s =>
      ((Finset.range n).filter fun m =>
        0 < s ∧ 0 < m ∧ s + m < n ∧ s ≤ n - (s + m) ∧ m ≤ n - (s + m)).card) +
      ((Finset.Icc 1 n).filter fun q => q ∣ n ∧ 4 * q ≤ n).card

/-- Convolution for an ordered sum of nonempty components. -/
def predictedCount : ℕ → ℕ
  | 0 => 1
  | n + 1 => (Finset.range (n + 1)).sum fun i =>
      componentCount (i + 1) * predictedCount (n - i)
termination_by n => n
decreasing_by omega

theorem main :
    ∀ n : ℕ, Nat.card {p : Equiv.Perm (Fin n) //
      Avoids312 p ∧ Avoids321 (fun i => p (p i))} = predictedCount n := by
  sorry

end OMA.S_archer_geary_unrestricted_square_321
