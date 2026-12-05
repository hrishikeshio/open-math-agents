import Mathlib

/-! Robert Laudone, §4, Question 4.13, asks whether final-singleton
cyclic 132/213 avoiders have the same exponential growth rate as the
whole class and whether their proportion has positive lower limit.
The index m denotes permutations of positive size m+1.
https://arxiv.org/html/2607.21466v1#S4.SS1 -/

namespace OMA.S_laudone_final_singleton_cyclic_permutations
open Equiv Filter Topology

def Avoids {n : ℕ} (p : Perm (Fin n)) : Prop := ∀ i j k, i < j → j < k →
  ¬ (p i < p k ∧ p k < p j) ∧ ¬ (p j < p i ∧ p i < p k)

def Eligible {n : ℕ} (p : Perm (Fin n)) : Prop :=
  Avoids p ∧ ∀ i j, p.SameCycle i j

noncomputable def total (n : ℕ) : Finset (Perm (Fin n)) := by
  classical exact Finset.univ.filter Eligible

/-- In a skew sum of increasing blocks a final singleton is equivalent to
the last entry being the minimum. -/
noncomputable def finalBlock (m : ℕ) : Finset (Perm (Fin (m+1))) :=
  (total (m+1)).filter (fun p => p (Fin.last m) = 0)

theorem main :
    (∃ G : ℝ, 0<G ∧
      Tendsto (fun m : ℕ => ((finalBlock m).card:ℝ)^(1/((m:ℝ)+1))) atTop (𝓝 G) ∧
      Tendsto (fun m : ℕ => ((total (m+1)).card:ℝ)^(1/((m:ℝ)+1))) atTop (𝓝 G)) ∧
    0 < liminf (fun m : ℕ => ((finalBlock m).card:ℝ)/(total (m+1)).card) atTop := by
  sorry

end OMA.S_laudone_final_singleton_cyclic_permutations
