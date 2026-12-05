import Mathlib

/-! The dyadic sum of the sequence in MathOverflow question 445425.
An occurrence of 1–23–4 consists of four increasing entries in positional order,
with the middle two adjacent. See https://mathoverflow.net/q/445425 . -/

namespace OMA.S_powered_catalan_dyadic_binary_sums

open Finset

def Avoids {n : ℕ} (π : Equiv.Perm (Fin n)) : Prop :=
  ¬ ∃ i j k l : Fin n, i < j ∧ k.val = j.val+1 ∧ k < l ∧
      π i < π j ∧ π j < π k ∧ π k < π l

noncomputable def avoidanceCount (n : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => Avoids π)).card

theorem main :
    ∀ b : ℕ → ℕ, b 0=1 →
    (∀ h t, b (2^h*(2*t+1)) = ∑ i∈range (h+1), (i+1)*b (2^i*t)) →
    ∀ n : ℕ, (∑ k∈range (2^n), b k)=avoidanceCount (n+1) := by
  sorry

end OMA.S_powered_catalan_dyadic_binary_sums

