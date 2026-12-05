import Mathlib

/-! David Bevan, Gi-Sang Cheon and Sergey Kitaev, Conjecture 14 in
“On naturally labelled posets and permutations avoiding 12–34”, European
Journal of Combinatorics 126 (2025), 104117.
https://doi.org/10.1016/j.ejc.2024.104117

The authors give numerical estimates for the three constants from their
series data. The statement expresses the proposed multiplicative equivalent.
-/

namespace OMA.S_bevan_cheon_kitaev_separated_rises_full_asymptotic

/-- Two disjoint adjacent ascents with all four values increasing from left
to right. The word between the pairs may be empty. -/
def containsSeparatedRises {n : ℕ} (p : Equiv.Perm (Fin n)) : Prop :=
  ∃ (l m r : List ℕ) (a b c d : ℕ),
    List.ofFn (fun i => (p i).val) = l ++ a :: b :: (m ++ c :: d :: r) ∧
    a < b ∧ b < c ∧ c < d

theorem main :
    ∃ A μ β : ℝ, 0 < A ∧ 1 < μ ∧
      Filter.Tendsto (fun n : ℕ =>
        (Nat.card {p : Equiv.Perm (Fin n) // ¬containsSeparatedRises p} : ℝ) /
          (A * (Real.log 4)⁻¹ ^ n * μ ^ ((n : ℝ) ^ (1/3 : ℝ)) * (n : ℝ)^β * n.factorial))
        Filter.atTop (nhds 1) := by
  sorry

end OMA.S_bevan_cheon_kitaev_separated_rises_full_asymptotic
