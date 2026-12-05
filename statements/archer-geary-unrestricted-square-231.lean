import Mathlib.Data.Fintype.Perm
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic

/-! The Archer–Geary unrestricted square-231 counting question. The formal power series counts all qualifying permutations.
Formalized by Hrishikesh Huilgolkar with AI assistance. -/

namespace OMA.S_archer_geary_unrestricted_square_231

def Avoids312 {n : ℕ} (p : Fin n → Fin n) : Prop :=
  ∀ i j k, i < j → j < k → ¬(p j < p k ∧ p k < p i)

def Avoids231 {n : ℕ} (p : Fin n → Fin n) : Prop :=
  ∀ i j k, i < j → j < k → ¬(p k < p i ∧ p i < p j)

theorem main :
    let x : PowerSeries ℤ := PowerSeries.X
    let C : PowerSeries ℤ := PowerSeries.mk fun n => (Nat.card {p : Equiv.Perm (Fin n) //
      Avoids312 p ∧ Avoids231 (fun i => p (p i))} : ℤ)
    (1-2*x-x^2-x^3+2*x^4+3*x^5-x^6+x^7-x^8)*C=(1-x)*(1-x^2)*(1-2*x^3) := by
  sorry

end OMA.S_archer_geary_unrestricted_square_231
