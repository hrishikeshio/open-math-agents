import Mathlib

/-! Sergi Elizalde asked for the precise asymptotic enumeration of permutations
avoiding 1–23–4. The two middle positions in the forbidden increasing
subsequence must be adjacent. T is the classical finite Touchard polynomial.
Formalization by Hrishikesh Huilgolkar with AI assistance. -/

namespace PoweredCatalanDyadic
def Avoids {n : ℕ} (π : Equiv.Perm (Fin n)) : Prop :=
  ¬ ∃ i j k l : Fin n, i < j ∧ k.val = j.val+1 ∧ k < l ∧
      π i < π j ∧ π j < π k ∧ π k < π l

noncomputable def avoidanceCount (n : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => Avoids π)).card
end PoweredCatalanDyadic

namespace PoweredCatalanSeries
open Finset
noncomputable def touchard (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k∈range (n+1), (Nat.stirlingSecond n k:ℝ)*x^k
end PoweredCatalanSeries

namespace OMA.S_elizalde_asymptotic_1_23_4_avoidance
open Real Filter PoweredCatalanDyadic PoweredCatalanSeries
open scoped Topology

theorem main :
    Tendsto (fun n : ℕ => (avoidanceCount (n+2):ℝ) /
      sqrt (touchard n (exp 1)*touchard (n+1) (exp 1))) atTop
      (𝓝 (exp (exp 1-2)/sqrt (2*Real.pi))) := by
  sorry
end OMA.S_elizalde_asymptotic_1_23_4_avoidance
