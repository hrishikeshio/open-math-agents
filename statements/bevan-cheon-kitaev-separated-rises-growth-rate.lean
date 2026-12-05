import Mathlib

/-! Bevan, Cheon and Kitaev, Conjecture 13 in "On naturally labelled posets
and permutations avoiding 12–34", European Journal of Combinatorics 126
(2025), 104117. https://doi.org/10.1016/j.ejc.2024.104117 -/

namespace OMA.S_bevan_cheon_kitaev_separated_rises_growth_rate

/-- Two disjoint adjacent increasing pairs in the ordinary one-line word.
The middle word may be empty, so consecutive disjoint pairs are included. -/
def containsSeparatedRises {n : ℕ} (p : Equiv.Perm (Fin n)) : Prop :=
  ∃ (l m r : List ℕ) (a b c d : ℕ),
    List.ofFn (fun i => (p i).val) = l ++ a :: b :: (m ++ c :: d :: r) ∧
    a < b ∧ b < c ∧ c < d

/-- The normalized exponential growth rate of the number of 12–34-avoiders. -/
theorem main :
    Filter.Tendsto (fun n : ℕ =>
      ((Nat.card {p : Equiv.Perm (Fin n) // ¬containsSeparatedRises p} : ℝ) /
        n.factorial)^((n:ℝ)⁻¹))
    Filter.atTop (nhds (Real.log 4)⁻¹) := by
  sorry

end OMA.S_bevan_cheon_kitaev_separated_rises_growth_rate
