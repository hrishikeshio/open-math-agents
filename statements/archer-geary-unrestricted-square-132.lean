import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Preorder.Finite
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic

/-! Archer and Geary, §4; Archer and Bourne, §5. Count unrestricted
312-avoiding permutations whose square avoids 132. Both classical tests range
over arbitrary triples of increasing indices. The formula on the right uses
only integer arithmetic. The three flags tell which marked subwords are
required to be decreasing at each stage of its interval recurrence.
Formalization by Hrishikesh Huilgolkar with AI assistance. -/

namespace OMA.S_archer_geary_unrestricted_square_132

def Avoids312 {n : ℕ} (p : Fin n → Fin n) : Prop :=
  ∀ i j k, i < j → j < k → ¬(p j < p k ∧ p k < p i)

def Avoids132 {n : ℕ} (p : Fin n → Fin n) : Prop :=
  ∀ i j k, i < j → j < k → ¬(p i < p k ∧ p k < p j)

def Good {n : ℕ} (p : Equiv.Perm (Fin n)) : Prop :=
  Avoids312 p ∧ Avoids132 (fun i => p (p i))

abbrev GoodDeck (n : ℕ) := {p : Equiv.Perm (Fin n) // Good p}

namespace EqualBlocks

/-- Allowed widths of the equal descending blocks at a fixed seed size. -/
def widths (b h : ℕ) : Finset ℕ :=
  (Finset.Ioc b (h+b)).filter fun B => 3*B≤h+b ∧ B ∣ h+b

end EqualBlocks

namespace AllFamilies

def indices (b N : ℕ) := {r : Fin b // r.val≤N}
def shortTags (b N : ℕ) := {r : indices b N // N-r.val.val<b}
def periodicTags (b N : ℕ) := {r : indices b N // b≤N-r.val.val}
def longTags (b N : ℕ) := {q : Fin N // b≤q.val}

def halfIndices (n : ℕ) := {b : Fin (n+1) // 0<b.val ∧ 3*b.val<n+1}

end AllFamilies

namespace ShortMiddleDP

open AllFamilies

/-- All intervals throughout are half open. -/
structure Range where
  left : ℕ
  right : ℕ

def Range.mem (I : Range) (i : ℕ) : Prop := I.left≤ i ∧ i<I.right
instance (I : Range) (i : ℕ) : Decidable (I.mem i) := inferInstanceAs (Decidable (_ ∧ _))

def guard (I : Range) (d : Bool) (root hi : ℕ) :=
  d=true → I.mem root → ¬(root+1<hi ∧ I.mem (root+1))

abbrev Marks := Fin 3 → Range
abbrev Modes := Fin 3 → Bool

def descend (I : Marks) (m : Modes) (pos : ℕ) : Modes :=
  fun j => m j || decide ((I j).mem pos)

def allowed (I : Marks) (m : Modes) (cut pos hi : ℕ) :=
  cut≤pos ∧ ∀ j,guard (I j) (m j) pos hi

instance (I : Marks) (m : Modes) (cut pos hi : ℕ) : Decidable (allowed I m cut pos hi) := by
  unfold allowed guard
  infer_instance

/-- Integer recurrence on a subinterval: three marked intervals,
eight mode lists, and the two endpoints. -/
def intervalCount (I : Fin 3 → Range) (n : ℕ) (m : Fin 3 → Bool) (cut lo : ℕ) : ℕ :=
  match n with
  | 0 => 1
  | n+1 =>
    ∑ i : Fin (n+1), if allowed I m cut (lo+i.val) (lo+(n+1)) then
      intervalCount I i.val (descend I m (lo+i.val)) 0 lo *
      intervalCount I (n-i.val) m 0 (lo+i.val+1) else 0
termination_by n
decreasing_by all_goals have := i.isLt;omega

/-- Three fixed half-open intervals for the short-core subword tests. -/
def shortMarks (b u r : ℕ) : Fin 3 → Range := ![⟨0,b-u⟩,⟨b-u,b⟩,⟨0,r⟩]

abbrev shortFinite (b n : ℕ) : Fintype (shortTags b n) := by unfold shortTags indices;infer_instance
abbrev periodFinite (b n : ℕ) : Fintype (periodicTags b n) := by unfold periodicTags indices;infer_instance
abbrev longFinite (b n : ℕ) : Fintype (longTags b n) := by unfold longTags;infer_instance
abbrev halfFinite (n : ℕ) : Fintype (halfIndices n) := by unfold halfIndices;infer_instance

/-- The executable contribution of the three kinds of core for one
half-size and one remaining size. Divisibility and interval recurrences
are the only tests. -/
def coreCoefficient (b n : ℕ) : ℕ :=
  let _ := shortFinite b n
  let _ := periodFinite b n
  let _ := longFinite b n
  (∑ r : shortTags b n, intervalCount (shortMarks b (n-r.val.val.val) r.val.val.val)
    b (fun _ => false) r.val.val.val 0) +
  (∑ r : periodicTags b n, 2^(b-r.val.val.val-1)) +
  ∑ q : longTags b n,(2^(b-1)+(EqualBlocks.widths b (q.val.val+1)).card)

/-- The number of indecomposable shuffles of size n+1, using only
natural-number arithmetic. -/
def headNumber (n : ℕ) : ℕ :=
  let _ := halfFinite n
  2^((n+1)/3)+∑ b : halfIndices n,coreCoefficient b.val.val (n+1-3*b.val.val)

/-- The permutation-free count, including the empty shuffle. -/
def count (n : ℕ) : ℕ :=
  match n with
  | 0 => 1
  | n+1 => ∑ j : Fin (n+1),headNumber j.val * (if n=j.val then 1 else 2^(n-j.val-1))

end ShortMiddleDP

theorem main : ∀ n : ℕ, Nat.card (GoodDeck n) = ShortMiddleDP.count n := by
  sorry

end OMA.S_archer_geary_unrestricted_square_132

