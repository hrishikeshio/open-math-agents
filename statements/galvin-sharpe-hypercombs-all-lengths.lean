import Mathlib

/-! David Galvin and Courtney Sharpe, Question 1.10(4).
The spine has n edges of size ell. Its n+1 joints each carry a tooth.
The recursive coordinates list the joint, tooth-private and spine-private vertices.
Hrishikesh Huilgolkar, with AI assistance. -/

namespace OMA.S_galvin_sharpe_hypercombs_all_lengths

def VertexSubset (s : ℕ) : ℕ → Type
  | 0 => Bool × Finset (Fin s)
  | n+1 => VertexSubset s n × Bool × Finset (Fin s) × Finset (Fin (s-1))

def bit : Bool → ℕ | false => 0 | true => 1
def lastJoint (s : ℕ) : (n : ℕ) → VertexSubset s n → Bool
  | 0,a => a.1
  | _+1,a => a.2.1
def strongIndependent (s : ℕ) : (n : ℕ) → VertexSubset s n → Prop
  | 0,a => bit a.1+a.2.card ≤ 1
  | n+1,(old,j,t,v) => strongIndependent s n old ∧ bit j+t.card ≤ 1 ∧
      bit (lastJoint s n old)+bit j+v.card ≤ 1
def vertexCard (s : ℕ) : (n : ℕ) → VertexSubset s n → ℕ
  | 0,(j,t) => bit j+t.card
  | n+1,(a,j,t,v) => vertexCard s n a+bit j+t.card+v.card

noncomputable def actualCount (s n k : ℕ) : ℕ :=
  Nat.card {a : VertexSubset s n // strongIndependent s n a ∧ vertexCard s n a=k}


/-- The cardinalities of strong independent sets form a unimodal sequence. -/
theorem main :
    ∀ ell n : ℕ, 3 ≤ ell → 1 ≤ n →
      ∃ m : ℕ, (∀ j < m, actualCount (ell-1) n j ≤ actualCount (ell-1) n (j+1)) ∧
        (∀ j, m ≤ j → actualCount (ell-1) n (j+1) ≤ actualCount (ell-1) n j) := by
  sorry

end OMA.S_galvin_sharpe_hypercombs_all_lengths
