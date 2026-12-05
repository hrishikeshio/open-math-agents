import Mathlib

/-! Addona, Wagon and Wilf ask for the first cutoff and for growth estimates. The proposed answer gives the least cutoff explicitly at every index from twelve.
Formalization by Hrishikesh Huilgolkar with AI assistance. -/

namespace OMA.S_addona_wagon_wilf_last_intersection_cutoff
open Finset

/-- A binomial mass before dividing by the nth power of a common denominator. -/
def mass {R : Type*} [CommRing R] (n k : ℕ) (head tail : R) : R :=
  (n.choose k : R) * head^k * tail^(n-k)

def winWeight {R : Type*} [CommRing R] (n : ℕ) (qh qt ph pt : R) : R :=
  ∑ i ∈ range (n+1), mass n i qh qt * ∑ k ∈ range i, mass n k ph pt

noncomputable def win (n : ℕ) (q p : ℝ) : ℝ := winWeight n q (1-q) p (1-p)

noncomputable def weak (j : ℕ) : ℝ := (1 - Real.sqrt (j / ((j:ℝ)+1))) / 2
noncomputable def strong (j n : ℕ) : ℝ := weak j + 1 / (2*(n:ℝ)+2*j-1)
def rounds (j n : ℕ) := n + 2*j - 1

def success (j n : ℕ) : Prop :=
  win (rounds j n + 1) (weak j) (strong j n) < win (rounds j n) (weak j) (strong j n)

def IsCutoff (j N : ℕ) : Prop :=
  1 ≤ N ∧ (∀ n ≥ N, success j n) ∧ ∀ k, 1 ≤ k → k < N → ∃ n ≥ k, ¬ success j n



theorem main :
    IsCutoff 1 1 ∧ (∀ j : ℕ, 0 < j → ∃ N, IsCutoff j N) ∧
      (∀ j : ℕ, 12 ≤ j → IsCutoff j (2*j^2+5*j/2+5)) := by
  sorry

end OMA.S_addona_wagon_wilf_last_intersection_cutoff
