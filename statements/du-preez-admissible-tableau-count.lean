import Mathlib

/-!
# A determinant sum for the number of admissible tableaux

Du Preez et al., Problem 6.8 (arXiv:2412.18058). Group the columns of the Young
diagram into consecutive runs of the same height. The sum of products of
Aitken's factorial determinants uses one residual partition at each change
of height. Formalization by Hrishikesh Huilgolkar with AI assistance.
-/

namespace AdmissibleTableaux

/-- A list records the position of each label in increasing label order.
Filtering the permutations of the cell set gives precisely the bijective
fillings respecting the prescribed comparisons. -/
noncomputable def labelOrders {C : Type} [DecidableEq C] (before : C → C → Prop)
    [DecidableRel before] (s : Finset C) : Finset (List C) :=
  s.toList.permutations.toFinset.filter (List.Pairwise fun x y => ¬ before y x)

/-- A cell is indexed by its column from the left and its row from the top. -/
abbrev Cell {w : ℕ} (h : Fin w → ℕ) := (j : Fin w) × Fin (h j)

/-- The entry in `a` precedes the entry in `b` if the cells lie in that order
down a column, along an ordinary row, or along a row after bottom alignment. -/
def tableauBefore {w : ℕ} (h : Fin w → ℕ) (a b : Cell h) : Prop :=
  (a.1 = b.1 ∧ a.2.val < b.2.val) ∨
  (a.1 < b.1 ∧ (a.2.val = b.2.val ∨ h a.1 - a.2.val = h b.1 - b.2.val))

instance {w : ℕ} (h : Fin w → ℕ) : DecidableRel (tableauBefore h) :=
  fun _ _ => by unfold tableauBefore; infer_instance

namespace Aitken

/-- Reciprocal factorial, with value zero at a negative argument. -/
def invFactorial (z : ℤ) : ℚ := if 0 ≤ z then 1 / (z.toNat.factorial : ℚ) else 0

end Aitken

namespace Residual
open scoped BigOperators Classical

/-- Append `m + 1` consecutive columns of height `H`. -/
def group {k m : ℕ} (H : ℕ) (h : Fin k → ℕ) : Fin (k + (m + 1)) → ℕ :=
  Fin.append h (fun _ => H)

/-- The combined residual profile when the first cell of the new run has
been filled. The profile is written in column order, so the first new
component is `H - 1` and the other new components are `H`. -/
def enter {k m : ℕ} (H : ℕ) (a : Fin k → ℕ) : Fin (k + (m + 1)) → ℕ :=
  Fin.append a (Fin.cons (H - 1) (fun _ => H))

/-- Restrict a residual profile to the columns preceding the last run. -/
def left {k m : ℕ} (b : Fin (k + (m + 1)) → ℕ) (i : Fin k) : ℕ :=
  b (i.castAdd (m + 1))

/-- The skew factorial matrix. Read the profiles right to left as
partition parts and retain trailing zeros as determinant padding. -/
def skewMatrix {w : ℕ} (a b : Fin w → ℕ) : Matrix (Fin w) (Fin w) ℚ :=
  fun i j => Aitken.invFactorial
    ((a i.rev : ℤ) - (b j.rev : ℤ) - (i.val : ℤ) + (j.val : ℤ))

def skewWeight {w : ℕ} (a b : Fin w → ℕ) : ℚ :=
  (((∑ i, a i) - ∑ i, b i).factorial : ℚ) * (skewMatrix a b).det

/-- Before entering the new height `H`, the old residual partition has
parts below `H`. Each of its parts is at least the corresponding final
residual part. Since the profile is in column order, it is nondecreasing. -/
noncomputable def groupChoices {k m : ℕ} (H : ℕ) (b : Fin (k + (m + 1)) → ℕ) :
    Finset (Fin k → Fin H) :=
  Finset.univ.filter fun q => Monotone q ∧ ∀ i, left b i ≤ (q i).val

/-- A nonempty diagram built from consecutive column runs of equal height.
Each multiplicity is one plus the supplied natural number. -/
inductive HeightGroups : ℕ → Type where
  | rectangle (H m : ℕ) : HeightGroups (m + 1)
  | append {k : ℕ} (old : HeightGroups k) (H m : ℕ) : HeightGroups (k + (m + 1))

namespace HeightGroups

def heights : {k : ℕ} → HeightGroups k → Fin k → ℕ
  | _, .rectangle H _ => fun _ => H
  | _, .append old H _ => group H old.heights

def lastHeight : {k : ℕ} → HeightGroups k → ℕ
  | _, .rectangle H _ => H
  | _, .append _ H _ => H

/-- Run heights are positive and strictly decrease between consecutive runs. -/
def proper : {k : ℕ} → HeightGroups k → Prop
  | _, .rectangle H _ => 0 < H
  | _, .append old H _ => old.proper ∧ 0 < H ∧ H < old.lastHeight

/-- The finite determinant sum, evaluated starting from the last run. The
argument `b` is the final residual partition. Summing over the preceding
residual partition and multiplying by the last skew determinant gives the
sum over all intermediate partitions. Use `b = 0` for the full diagram. -/
noncomputable def stagedCount :
    {k : ℕ} → HeightGroups k → (Fin k → ℕ) → ℚ
  | _, .rectangle H _, b => skewWeight (fun _ => H) b
  | _, .append old H _, b =>
      ∑ q ∈ groupChoices H b,
        stagedCount old (fun i => (q i).val) * skewWeight (enter H (fun i => (q i).val)) b

end HeightGroups
end Residual
end AdmissibleTableaux

namespace OMA.S_du_preez_admissible_tableau_count
open AdmissibleTableaux AdmissibleTableaux.Residual

theorem main :
    (∀ (k : ℕ) (g : HeightGroups k), g.proper →
      ((labelOrders (tableauBefore g.heights) Finset.univ).card : ℚ) = g.stagedCount 0) ∧
    (∀ (w : ℕ) (h : Fin (w + 1) → ℕ), Antitone h → (∀ i, 0 < h i) →
      ∃ g : HeightGroups (w + 1), g.proper ∧ g.heights = h ∧
        ((labelOrders (tableauBefore h) Finset.univ).card : ℚ) = g.stagedCount 0) ∧
    (∀ h : Fin 0 → ℕ, (labelOrders (tableauBefore h) Finset.univ).card = 1) := by
  sorry

end OMA.S_du_preez_admissible_tableau_count
