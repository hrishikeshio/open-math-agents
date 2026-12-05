import OMAStatements.S_archer_geary_unrestricted_square_321
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic

/-!
# Item 12. A 312-avoiding permutation and its square

Formalization by Hrishikesh Huilgolkar, with AI assistance. The unrestricted
counts decompose at the position of the minimum. The proof classifies and
counts the terminal-minimum permutations and obtains the recurrence for all
sizes. All positions and values are zero-based. The original enumeration
question is due to Archer and Geary. Archer and Bourne studied a bounded case.
-/

namespace SquareAvoids321
open OMA.S_archer_geary_unrestricted_square_321





/-- Three decreasing blocks on the middle, high and low values, respectively. -/
def cardAt (s m t x : ℕ) : ℕ :=
  if x < s then s + t - 1 - x
  else if x < s + m then (s + m + t) + s - 1 - x
  else s + m + t - 1 - x

private def siteOf (s m t x : ℕ) : ℕ :=
  if x < t then s + m + t - 1 - x
  else if x < t + s then s + t - 1 - x
  else (s + m + t) + s - 1 - x

def threeBlocks (s m t : ℕ) : Equiv.Perm (Fin (s + m + t)) where
  toFun x := ⟨cardAt s m t x, by
    have := x.isLt
    unfold cardAt
    split_ifs <;> omega⟩
  invFun x := ⟨siteOf s m t x, by
    have := x.isLt
    unfold siteOf
    split_ifs <;> omega⟩
  left_inv x := by
    apply Fin.ext
    change siteOf s m t (cardAt s m t x.val) = x.val
    have := x.isLt
    unfold cardAt siteOf
    split_ifs <;> omega
  right_inv x := by
    apply Fin.ext
    change cardAt s m t (siteOf s m t x.val) = x.val
    have := x.isLt
    unfold cardAt siteOf
    split_ifs <;> omega

theorem threeBlocks_avoids312 (s m t : ℕ) : Avoids312 (threeBlocks s m t) := by
  intro i j k hij hjk h
  change i.val < j.val at hij
  change j.val < k.val at hjk
  change cardAt s m t j.val < cardAt s m t k.val ∧
    cardAt s m t k.val < cardAt s m t i.val at h
  have := k.isLt
  unfold cardAt at h
  split_ifs at h <;> omega

private def chainOne (s m t x : ℕ) : Prop :=
  x < s ∨ (s + m ≤ x ∧ x < t + m)

private def squareAt (s m t x : ℕ) : ℕ := cardAt s m t (cardAt s m t x)

/-- The square separates into two increasing subsequences. -/
private theorem sameChain (s m t x y : ℕ) (hs : s ≤ t) (hm : m ≤ t)
    (hxy : x < y) (hy : y < s + m + t)
    (hc : chainOne s m t x ↔ chainOne s m t y) :
    squareAt s m t x < squareAt s m t y := by
  unfold chainOne at hc
  unfold squareAt cardAt
  split_ifs <;> omega

/-- Exact membership of the whole three-block family, valid for every size. -/
theorem threeBlocks_square_avoids321_iff (s m t : ℕ)
    (hs : 0 < s) (hm : 0 < m) (ht : 0 < t) :
    Avoids321 (fun x => threeBlocks s m t (threeBlocks s m t x)) ↔
      s ≤ t ∧ m ≤ t := by
  constructor
  · intro avoid
    have noTriple (x y z : ℕ) (hxy : x < y) (hyz : y < z) (hz : z < s + m + t) :
        ¬(squareAt s m t z < squareAt s m t y ∧
          squareAt s m t y < squareAt s m t x) := by
      exact avoid ⟨x, by omega⟩ ⟨y, by omega⟩ ⟨z, hz⟩ hxy hyz
    have hmt : m ≤ t := by
      by_contra! hbad
      apply noTriple 0 (s + m - 1) (s + m + t - 1) (by omega) (by omega) (by omega)
      have e₁ : squareAt s m t 0 = s + m := by
        unfold squareAt cardAt; split_ifs <;> omega
      have e₂ : squareAt s m t (s + m - 1) = s + m - 1 := by
        unfold squareAt cardAt; split_ifs <;> omega
      have e₃ : squareAt s m t (s + m + t - 1) = s + t - 1 := by
        unfold squareAt cardAt; split_ifs <;> omega
      rw [e₁, e₂, e₃]
      omega
    refine ⟨?_, hmt⟩
    by_contra! hbad
    apply noTriple (t - 1) t s (by omega) (by omega) (by omega)
    have e₁ : squareAt s m t (t - 1) = s + m + t - 1 := by
      unfold squareAt cardAt; split_ifs <;> omega
    have e₂ : squareAt s m t t = t := by
      unfold squareAt cardAt; split_ifs <;> omega
    have e₃ : squareAt s m t s = 0 := by
      unfold squareAt cardAt; split_ifs <;> omega
    rw [e₁, e₂, e₃]
    omega
  · rintro ⟨hst, hmt⟩ i j k hij hjk hbad
    change i.val < j.val at hij
    change j.val < k.val at hjk
    change squareAt s m t k.val < squareAt s m t j.val ∧
      squareAt s m t j.val < squareAt s m t i.val at hbad
    have h₁ := sameChain s m t i.val j.val hst hmt hij j.isLt
    have h₂ := sameChain s m t j.val k.val hst hmt hjk k.isLt
    have h₃ := sameChain s m t i.val k.val hst hmt (lt_trans hij hjk) k.isLt
    by_cases hi : chainOne s m t i.val <;> by_cases hj : chainOne s m t j.val <;>
      by_cases hk : chainOne s m t k.val <;> simp_all <;> omega





/-- Full manuscript target for permutations without a decreasing-subsequence bound. -/
def UnrestrictedEnumeration : Prop :=
  ∀ n : ℕ, Nat.card {p : Equiv.Perm (Fin n) //
    Avoids312 p ∧ Avoids321 (fun i => p (p i))} = predictedCount n

/-- The positions up to and including b contain precisely the same labels. -/
def IsCut {n : ℕ} (p : Equiv.Perm (Fin n)) (b : Fin n) : Prop :=
  ∀ i, p i ≤ b ↔ i ≤ b

/-- Everything before the minimum of a 312-avoider is below everything after it. -/
theorem boundary_order {n : ℕ} [NeZero n] {p : Equiv.Perm (Fin n)}
    (ha : Avoids312 p) {z i j : Fin n} (hz : p z = 0)
    (hi : i ≤ z) (hj : z < j) : p i < p j := by
  have hne : p z ≠ p j := fun h => (ne_of_lt hj) (p.injective h)
  have hpos : p z < p j := lt_of_le_of_ne (by rw [hz]; exact Fin.zero_le _) hne
  rcases lt_or_eq_of_le hi with hi | rfl
  · by_contra! hle
    have hji : p j < p i := lt_of_le_of_ne hle (fun h => (ne_of_gt (hi.trans hj)) (p.injective h))
    exact ha i z j hi hj ⟨hpos, hji⟩
  · exact hpos

/-- For every 312-avoider the first component ends at the minimum.
The equality of the two sides of the cut uses bijectivity of the deck. -/
theorem minimum_is_cut {n : ℕ} [NeZero n] {p : Equiv.Perm (Fin n)}
    (ha : Avoids312 p) {z : Fin n} (hz : p z = 0) : IsCut p z := by
  classical
  let S := Finset.Iic z
  let T := S.image p
  have card : T.card = S.card := Finset.card_image_of_injective S p.injective
  have heq : T = S := by
    by_contra bad
    have ht : ¬T ⊆ S := fun h => bad (Finset.eq_of_subset_of_card_le h card.ge)
    have hs : ¬S ⊆ T := fun h => bad (Finset.eq_of_subset_of_card_le h card.le).symm
    obtain ⟨x, hx, hxs⟩ := Finset.not_subset.mp ht
    obtain ⟨y, hy, hyt⟩ := Finset.not_subset.mp hs
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have hj : z < p.symm y := by
      by_contra! h
      exact hyt (Finset.mem_image.mpr ⟨p.symm y, Finset.mem_Iic.mpr h, p.apply_symm_apply y⟩)
    have sep := boundary_order ha hz (Finset.mem_Iic.mp hi) hj
    rw [p.apply_symm_apply] at sep
    exact hxs (Finset.mem_Iic.mpr (sep.le.trans (Finset.mem_Iic.mp hy)))
  intro i
  calc
    p i ≤ z ↔ p i ∈ S := Finset.mem_Iic.symm
    _ ↔ p i ∈ T := by rw [heq]
    _ ↔ i ∈ S := by
      constructor
      · intro h
        obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp h
        exact p.injective hji ▸ hj
      · intro h
        exact Finset.mem_image.mpr ⟨i, h, rfl⟩
    _ ↔ i ≤ z := Finset.mem_Iic

/-- Equivalently, among nonempty prefixes invariant under p, the shortest
one is the prefix through its minimum. -/
theorem minimum_le_every_cut {n : ℕ} {p : Equiv.Perm (Fin (n + 1))}
    {z b : Fin (n + 1)} (hz : p z = 0) (hb : IsCut p b) : z ≤ b :=
  (hb z).mp (by rw [hz]; exact Fin.zero_le _)

def Indecomposable {n : ℕ} (p : Equiv.Perm (Fin (n + 1))) : Prop :=
  ∀ b, IsCut p b → b = Fin.last n

theorem indecomposable_iff_last_zero {n : ℕ} {p : Equiv.Perm (Fin (n + 1))}
    (ha : Avoids312 p) : Indecomposable p ↔ p (Fin.last n) = 0 := by
  constructor
  · intro hind
    have h := hind (p.symm 0) (minimum_is_cut ha (p.apply_symm_apply 0))
    rw [← h, p.apply_symm_apply]
  · intro h b hb
    exact le_antisymm (Fin.le_last b) (minimum_le_every_cut h hb)

def Good {n : ℕ} (p : Equiv.Perm (Fin n)) : Prop :=
  Avoids312 p ∧ Avoids321 (fun i => p (p i))

/-- The ordinary direct sum on successive blocks of indices and values. -/
def directSum {m n : ℕ} (p : Equiv.Perm (Fin m)) (q : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (m + n)) :=
  (finSumFinEquiv.symm.trans (p.sumCongr q)).trans finSumFinEquiv

@[simp] theorem directSum_left {m n : ℕ} (p : Equiv.Perm (Fin m))
    (q : Equiv.Perm (Fin n)) (i : Fin m) :
    directSum p q (i.castAdd n) = (p i).castAdd n := by simp [directSum]

@[simp] theorem directSum_right {m n : ℕ} (p : Equiv.Perm (Fin m))
    (q : Equiv.Perm (Fin n)) (i : Fin n) :
    directSum p q (i.natAdd m) = (q i).natAdd m := by simp [directSum]

private theorem left_lt_right {m n : ℕ} (i : Fin m) (j : Fin n) :
    i.castAdd n < j.natAdd m := by
  change i.val < m + j.val
  omega

private theorem castAdd_lt {m n : ℕ} {i j : Fin m} :
    i.castAdd n < j.castAdd n ↔ i < j := Iff.rfl

/-- Both avoidance requirements separate exactly across a direct-sum cut. -/
theorem good_directSum_iff {m n : ℕ} (p : Equiv.Perm (Fin m))
    (q : Equiv.Perm (Fin n)) : Good (directSum p q) ↔ Good p ∧ Good q := by
  simp only [Good, Avoids312, Avoids321, Fin.forall_fin_add, directSum_left,
    directSum_right, castAdd_lt, Fin.natAdd_lt_natAdd_iff,
    left_lt_right, not_lt_of_ge (le_of_lt (left_lt_right _ _))]
  aesop

/-! The high part of an arbitrary indecomposable solution must be layered. -/

/-- In the square, the values greater than the last one appear in order. -/
private theorem rises_above_last {n : ℕ} {f : Fin (n + 1) → Fin (n + 1)}
    (hf : Function.Injective f) (h : Avoids321 f) {i j : Fin (n + 1)}
    (hij : i < j) (hj : f (Fin.last n) < f j) : f i < f j := by
  have hjl : j < Fin.last n := lt_of_le_of_ne (Fin.le_last j) (by
    rintro rfl; exact (lt_irrefl _) hj)
  by_contra! hji
  exact h i j (Fin.last n) hij hjl ⟨hj, lt_of_le_of_ne hji (fun e => (ne_of_gt hij) (hf e))⟩

/-- Above the first value of a solution ending at zero, the order of its
values is precisely the order of the preimages of their positions. -/
theorem high_preimage_order {n : ℕ} {p : Equiv.Perm (Fin (n + 1))}
    (hp : Good p) (hl : p (Fin.last n) = 0) {i j : Fin (n + 1)}
    (hi : p 0 < p i) (hj : p 0 < p j) : p.symm i < p.symm j ↔ p i < p j := by
  have lift {u v : Fin (n + 1)} (hc : p 0 < p v) (huv : p.symm u < p.symm v) :
      p u < p v := by
    have hc' : p (p (Fin.last n)) < p (p (p.symm v)) := by simpa [hl] using hc
    have h := rises_above_last (f := fun x => p (p x)) (p.injective.comp p.injective)
      hp.2 huv hc'
    simpa using h
  constructor
  · exact lift hj
  · intro hij
    rcases lt_trichotomy (p.symm i) (p.symm j) with h | h | h
    · exact h
    · exact False.elim ((ne_of_lt hij) (congrArg p (p.symm.injective h)))
    · exact False.elim ((not_lt_of_ge (lift hi h).le) hij)

/-- A 231 in the high subword would produce a 312 in the original
permutation. The high subword inherits 312-avoidance directly. -/
theorem high_subword_avoids231 {n : ℕ} {p : Equiv.Perm (Fin (n + 1))}
    (hp : Good p) (hl : p (Fin.last n) = 0) {i j k : Fin (n + 1)}
    (hij : i < j) (hjk : j < k) (hk : p 0 < p k) :
    ¬(p k < p i ∧ p i < p j) := by
  rintro ⟨hki, hpij⟩
  have hi := hk.trans hki
  have hj := hi.trans hpij
  have h₁ := (high_preimage_order hp hl hk hi).mpr hki
  have h₂ := (high_preimage_order hp hl hi hj).mpr hpij
  exact hp.1 (p.symm k) (p.symm i) (p.symm j) h₁ h₂ (by simpa using And.intro hij hjk)

/-- A lower card cannot interrupt any descending pair of high cards. -/
theorem no_low_between_high_inversion {n : ℕ} {p : Equiv.Perm (Fin (n + 1))}
    (ha : Avoids312 p) {i j k : Fin (n + 1)} (hij : i < j) (hjk : j < k)
    (hki : p k < p i) (hk : p 0 < p k) : p 0 < p j := by
  by_contra! hlow
  exact ha i j k hij hjk ⟨lt_of_le_of_lt hlow hk, hki⟩

/-- The low values, including the initial value, occur in descending order. -/
theorem low_values_decrease {n : ℕ} {p : Equiv.Perm (Fin (n + 1))}
    (ha : Avoids312 p) {i j : Fin (n + 1)} (hij : i < j) (hj : p j ≤ p 0) :
    p j < p i := by
  have hj0 : p j < p 0 := lt_of_le_of_ne hj (fun h =>
    (not_le_of_gt (lt_of_le_of_lt (Fin.zero_le _) hij)) ((p.injective h).le))
  rcases eq_or_lt_of_le (Fin.zero_le i) with hi | hi
  · simpa [← hi] using hj0
  · by_contra! h
    exact ha 0 i j hi hij ⟨lt_of_le_of_ne h (fun e => (ne_of_lt hij) (p.injective e)), hj0⟩

/-! Splitting and counting at a specified component boundary. -/

private def prefixIndices (m n : ℕ) :
    Fin m ≃ {i : Fin (m+n) // i.val < m} where
  toFun i := ⟨i.castAdd n, i.isLt⟩
  invFun i := ⟨i.val.val, i.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def suffixIndices (m n : ℕ) :
    Fin n ≃ {i : Fin (m+n) // m ≤ i.val} where
  toFun i := ⟨i.natAdd m, by change m ≤ m + i.val; omega⟩
  invFun i := ⟨i.val.val - m, by have := i.val.isLt; omega⟩
  left_inv i := Fin.ext (by change m + i.val - m = i.val; omega)
  right_inv i := Subtype.ext (Fin.ext (by change m + (i.val.val - m) = i.val.val; have := i.2; omega))

private def prefixPart {m n : ℕ} (p : Equiv.Perm (Fin (m+n)))
    (h : ∀ i, (p i).val < m ↔ i.val < m) : Equiv.Perm (Fin m) :=
  (prefixIndices m n).symm.permCongr (p.subtypeEquiv (fun i => (h i).symm))

private def suffixPart {m n : ℕ} (p : Equiv.Perm (Fin (m+n)))
    (h : ∀ i, (p i).val < m ↔ i.val < m) : Equiv.Perm (Fin n) :=
  (suffixIndices m n).symm.permCongr (p.subtypeEquiv (fun i => by
    have := h i
    change m ≤ i.val ↔ m ≤ (p i).val
    omega))

private theorem prefixPart_lift {m n : ℕ} (p : Equiv.Perm (Fin (m+n)))
    (h : ∀ i, (p i).val < m ↔ i.val < m) (i : Fin m) :
    (prefixPart p h i).castAdd n = p (i.castAdd n) := Fin.ext rfl

private theorem suffixPart_lift {m n : ℕ} (p : Equiv.Perm (Fin (m+n)))
    (h : ∀ i, (p i).val < m ↔ i.val < m) (i : Fin n) :
    (suffixPart p h i).natAdd m = p (i.natAdd m) := by
  apply Fin.ext
  change m + ((p (i.natAdd m)).val - m) = (p (i.natAdd m)).val
  have hh := h (i.natAdd m)
  change (p (i.natAdd m)).val < m ↔ m + i.val < m at hh
  omega

/-- Every invariant initial interval gives a direct sum of two definite
permutations. There are no choices in the two standardized blocks. -/
theorem split_at_boundary {m n : ℕ} (p : Equiv.Perm (Fin (m+n)))
    (h : ∀ i, (p i).val < m ↔ i.val < m) :
    ∃! a : Equiv.Perm (Fin m) × Equiv.Perm (Fin n), directSum a.1 a.2 = p := by
  refine ⟨⟨prefixPart p h, suffixPart p h⟩, ?_, ?_⟩
  · apply Equiv.ext
    refine Fin.addCases ?_ ?_
    · intro i
      simpa only [directSum_left] using prefixPart_lift p h i
    · intro i
      simpa only [directSum_right] using suffixPart_lift p h i
  · rintro ⟨a,b⟩ e
    apply Prod.ext
    · apply Equiv.ext
      intro i
      have hi := congrArg (fun v : Equiv.Perm _ => v (i.castAdd n)) e
      have hl := prefixPart_lift p h i
      simp only [directSum_left] at hi
      have e' := congrArg Fin.val (hi.trans hl.symm)
      exact Fin.ext e'
    · apply Equiv.ext
      intro i
      have hi := congrArg (fun v : Equiv.Perm _ => v (i.natAdd m)) e
      have hl := suffixPart_lift p h i
      simp only [directSum_right] at hi
      have e' := congrArg Fin.val (hi.trans hl.symm)
      change m + (b i).val = m + (suffixPart p h i).val at e'
      exact Fin.ext (Nat.add_left_cancel e')

abbrev GoodDeck (n : ℕ) := {p : Equiv.Perm (Fin n) // Good p}

abbrev HeadDeck (m : ℕ) := {p : Equiv.Perm (Fin (m+1)) // Good p ∧ p (Fin.last m) = 0}

/-- A fixed minimum position, expressed with a natural index so that equal
ambient deck lengths can be substituted without any casts of permutations. -/
abbrev MinimumFiber (n m : ℕ) :=
  {p : GoodDeck n // ∃ i : Fin n, i.val = m ∧ (p.val i).val = 0}

private def joinAt (m n : ℕ) (parts : HeadDeck m × GoodDeck n) :
    MinimumFiber ((m+1)+n) m :=
  ⟨⟨directSum parts.1.val parts.2.val,
      (good_directSum_iff _ _).mpr ⟨parts.1.property.1, parts.2.property⟩⟩,
      ⟨(Fin.last m).castAdd n, rfl, by simp [parts.1.property.2]⟩⟩

/-- The exact bijection behind the convolution: fixing the minimum position
leaves an indecomposable of the prescribed size and an independent suffix. -/
theorem joinAt_bijective (m n : ℕ) : Function.Bijective (joinAt m n) := by
  classical
  constructor
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩ ⟨⟨c,hc⟩,⟨d,hd⟩⟩ e
    have eq : directSum a b = directSum c d := congrArg (fun p => p.val.val) e
    apply Prod.ext
    · apply Subtype.ext
      apply Equiv.ext
      intro i
      have e' := congrArg (fun p : Equiv.Perm _ => (p (i.castAdd n)).val) eq
      exact Fin.ext (by simpa using e')
    · apply Subtype.ext
      apply Equiv.ext
      intro i
      have e' := congrArg (fun p : Equiv.Perm _ => (p (i.natAdd (m+1))).val) eq
      have ee : (m+1) + (b i).val = (m+1) + (d i).val := by simpa using e'
      exact Fin.ext (Nat.add_left_cancel ee)
  · rintro ⟨⟨p,hp⟩,i,hi,hpi⟩
    let : NeZero ((m+1)+n) := ⟨by omega⟩
    have cut := minimum_is_cut hp.1 (show p i = 0 from Fin.ext hpi)
    have hcut (j : Fin ((m+1)+n)) : (p j).val < m+1 ↔ j.val < m+1 := by
      have h := cut j
      change (p j).val ≤ i.val ↔ j.val ≤ i.val at h
      omega
    obtain ⟨⟨a,b⟩,hab,_⟩ := split_at_boundary p hcut
    change directSum a b = p at hab
    have good := (good_directSum_iff a b).mp (hab ▸ hp)
    have ieq : i = (Fin.last m).castAdd n := Fin.ext hi
    have hz : a (Fin.last m) = 0 := by
      change (p i).val = 0 at hpi
      rw [ieq, ← hab, directSum_left] at hpi
      exact Fin.ext hpi
    exact ⟨⟨⟨a,good.1,hz⟩,⟨b,good.2⟩⟩, Subtype.ext (Subtype.ext hab)⟩

theorem card_minimumFiber (m n : ℕ) :
    Nat.card (MinimumFiber ((m+1)+n) m) =
      Nat.card (HeadDeck m) * Nat.card (GoodDeck n) := by
  rw [← Nat.card_prod]
  exact Nat.card_congr (Equiv.ofBijective _ (joinAt_bijective m n)).symm

private def minFiberEquiv (n : ℕ) :
    (Σ j : Fin (n+1), MinimumFiber (n+1) j.val) ≃ GoodDeck (n+1) where
  toFun f := f.2.val
  invFun p := ⟨p.val.symm 0, ⟨p, p.val.symm 0, rfl, by simp⟩⟩
  left_inv := by
    rintro ⟨m,⟨p,i,him,hi⟩⟩
    have h0 : p.val i = 0 := Fin.ext hi
    have em : p.val.symm 0 = m := by
      rw [← h0,p.val.symm_apply_apply]
      exact Fin.ext him
    subst m
    rfl
  right_inv _ := rfl

/-- Unconditional convolution for the actual permutation counts. -/
theorem actual_renewal (n : ℕ) :
    Nat.card (GoodDeck (n+1)) = ∑ j : Fin (n+1),
      Nat.card (HeadDeck j.val) * Nat.card (GoodDeck (n-j.val)) := by
  classical
  rw [Nat.card_congr (minFiberEquiv n).symm, Nat.card_sigma]
  apply Finset.sum_congr rfl
  intro j _
  have ee : n+1 = (j.val+1)+(n-j.val) := by have := j.isLt; omega
  calc
    Nat.card (MinimumFiber (n+1) j.val) =
      Nat.card (MinimumFiber ((j.val+1)+(n-j.val)) j.val) :=
        congrArg (fun t => Nat.card (MinimumFiber t j.val)) ee
    _ = _ := card_minimumFiber _ _

theorem actual_empty : Nat.card (GoodDeck 0) = 1 := by
  let p : GoodDeck 0 := ⟨1, ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩⟩
  let : Nonempty (GoodDeck 0) := ⟨p⟩
  apply Nat.card_unique

theorem unrestrictedEnumeration_of_component_counts
    (hh : ∀ j, Nat.card (HeadDeck j) = componentCount (j+1)) :
    UnrestrictedEnumeration := by
  intro n
  change Nat.card (GoodDeck n) = predictedCount n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simpa [predictedCount] using actual_empty
    | succ n =>
      rw [actual_renewal, predictedCount, ← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro j _
      rw [hh, ih (n-j.val) (by omega)]


/-- A first card equal to the maximum forces the reversal. -/
theorem reversal_iff {n : ℕ} {p : Equiv.Perm (Fin (n+1))} (ha : Avoids312 p) :
    p 0 = Fin.last n ↔ p = Fin.revPerm := by
  constructor
  · intro h
    have hanti : StrictAnti p := by
      intro i j hij
      exact low_values_decrease ha hij (h ▸ Fin.le_last _)
    have mono : StrictMono (fun i => (p i).rev) := by
      intro i j hij
      exact Fin.rev_lt_rev.mpr (hanti hij)
    have e := mono.eq_id
    apply Equiv.ext
    intro i
    have hi : (p i).rev = i := congrFun e i
    simpa using congrArg Fin.rev hi
  · rintro rfl
    simp

theorem reversal_good (n : ℕ) : Good (@Fin.revPerm n) := by
  constructor
  · intro i j k _ hjk h
    exact (not_lt_of_gt hjk) (Fin.rev_lt_rev.mp h.1)
  · intro i j k _ hjk h
    have hk : k < j := by simpa using h.1
    exact (not_lt_of_gt hjk) hk

private def packetStep (k : ℕ) : Equiv.Perm (Fin (k+1)) where
  toFun x := ⟨if x.val < k then x.val+1 else 0, by split <;> omega⟩
  invFun x := ⟨if x.val = 0 then k else x.val-1, by have := x.isLt; split <;> omega⟩
  left_inv x := by
    apply Fin.ext
    change (if (if x.val < k then x.val+1 else 0) = 0 then k
      else (if x.val < k then x.val+1 else 0)-1) = x.val
    by_cases h : x.val < k
    · simp [h]
    · simp [show k = x.val by have := x.isLt; omega]
  right_inv x := by
    apply Fin.ext
    dsimp only
    have := x.isLt
    split_ifs <;> omega

/-- There are k+1 packets. Advance the packet by one, and reverse its cards. -/
def packetRotation (k q : ℕ) : Equiv.Perm (Fin ((k+1)*q)) :=
  finProdFinEquiv.permCongr ((packetStep k).prodCongr (@Fin.revPerm q))

private theorem packetRotation_apply {k q : ℕ} (i : Fin (k+1)) (r : Fin q) :
    packetRotation k q (finProdFinEquiv (i,r)) =
      finProdFinEquiv (packetStep k i,r.rev) := by
  simp [packetRotation, Equiv.permCongr]

private theorem packed_lt {k q : ℕ} (i j : Fin k) (r s : Fin q) :
    finProdFinEquiv (i,r) < finProdFinEquiv (j,s) ↔
      i.val < j.val ∨ (i.val = j.val ∧ r.val < s.val) := by
  change r.val + q*i.val < s.val + q*j.val ↔ _
  have before (a b : ℕ) (hab : a < b) : q*a + q ≤ q*b := by
    simpa [Nat.mul_succ] using Nat.mul_le_mul_left q hab
  rcases lt_trichotomy i.val j.val with h|h|h
  · have hb := before _ _ h
    have := r.isLt
    omega
  · simp [h]
  · have hb := before _ _ h
    have := s.isLt
    omega

private theorem packetStep_val {k : ℕ} (x : Fin (k+1)) :
    (packetStep k x).val = if x.val < k then x.val+1 else 0 := rfl

private theorem packetStep_twice {k : ℕ} (hk : 0 < k) (x : Fin (k+1)) :
    (packetStep k (packetStep k x)).val =
      if x.val+1 < k then x.val+2 else x.val+1-k := by
  simp only [packetStep_val]
  have := x.isLt
  split_ifs <;> omega

/-- All equal-packet rotations in the third family obey both classical
avoidance tests. The proof also works with two or three packets. -/
theorem packetRotation_good (k q : ℕ) (hk : 0 < k) : Good (packetRotation k q) := by
  constructor
  · intro x y z
    obtain ⟨⟨i,r⟩,rfl⟩ := finProdFinEquiv.surjective x
    obtain ⟨⟨j,s⟩,rfl⟩ := finProdFinEquiv.surjective y
    obtain ⟨⟨l,t⟩,rfl⟩ := finProdFinEquiv.surjective z
    have hr (a b : Fin q) : a.rev.val < b.rev.val ↔ b.val < a.val := Fin.rev_lt_rev
    simp only [packetRotation_apply, packed_lt, packetStep_val, hr]
    have hi := i.isLt
    have hj := j.isLt
    have hl := l.isLt
    by_cases a : i.val < k <;> by_cases b : j.val < k <;> by_cases c : l.val < k <;>
      simp only [a,b,c,if_true,if_false] <;> omega
  · intro x y z
    obtain ⟨⟨i,r⟩,rfl⟩ := finProdFinEquiv.surjective x
    obtain ⟨⟨j,s⟩,rfl⟩ := finProdFinEquiv.surjective y
    obtain ⟨⟨l,t⟩,rfl⟩ := finProdFinEquiv.surjective z
    simp only [packetRotation_apply, Fin.rev_rev, packed_lt, packetStep_twice hk]
    have := i.isLt; have := j.isLt; have := l.isLt
    split_ifs <;> omega


/-- A finite permutation is determined by comparisons of its values. -/
private theorem compare_ext {N : ℕ} {p q : Equiv.Perm (Fin N)}
    (h : ∀ i j, p i < p j ↔ q i < q j) : p = q := by
  have mono : StrictMono (fun x => p (q.symm x)) := by
    intro x y hxy
    exact (h _ _).mpr (by simpa using hxy)
  have e := mono.eq_id
  apply Equiv.ext
  intro i
  simpa using congrFun e (q i)

/-- The actual high positions, measured relative to the first card, consist
of a single interval if the high word has just one decreasing layer. -/
theorem oneHighLayer_interval {n : ℕ} {p : Equiv.Perm (Fin (n+1))}
    (ha : Avoids312 p) (hl : p (Fin.last n) = 0)
    (hex : ∃ i, p 0 < p i)
    (desc : ∀ i j, i < j → p 0 < p i → p 0 < p j → p j < p i) :
    ∃ s m t : ℕ, 0 < s ∧ 0 < m ∧ 0 < t ∧ s+m+t = n+1 ∧
      ∀ i : Fin (n+1), p 0 < p i ↔ s ≤ i.val ∧ i.val < s+m := by
  classical
  let S := Finset.univ.filter (fun i : Fin (n+1) => p 0 < p i)
  have mem (i : Fin (n+1)) : i ∈ S ↔ p 0 < p i := by simp [S]
  obtain ⟨w,hw⟩ := hex
  have ne : S.Nonempty := ⟨w,(mem w).mpr hw⟩
  let l := S.min' ne
  let u := S.max' ne
  have lh : p 0 < p l := (mem l).mp (S.min'_mem ne)
  have uh : p 0 < p u := (mem u).mp (S.max'_mem ne)
  have lu : l.val ≤ u.val := S.min'_le u (S.max'_mem ne)
  have ls : 0 < l.val := by
    by_contra! hh
    have eq : l = 0 := Fin.ext (by change l.val = 0; omega)
    exact (lt_irrefl _) (eq ▸ lh)
  have us : u.val < n := by
    have hle := u.isLt
    by_contra! hh
    have eq : u = Fin.last n := Fin.ext (by simpa using (show u.val = n by omega))
    rw [eq, hl] at uh
    exact (not_lt_of_ge (Fin.zero_le _)) uh
  refine ⟨l.val,u.val+1-l.val,n-u.val,ls,by omega,by omega,by omega,?_⟩
  intro i
  constructor
  · intro hi
    have hm := (mem i).mpr hi
    have hv : l.val ≤ i.val := S.min'_le i hm
    have hw : i.val ≤ u.val := S.le_max' i hm
    omega
  · rintro ⟨hli,hiu⟩
    by_cases e : i = l
    · simpa [e] using lh
    by_cases f : i = u
    · simpa [f] using uh
    have il : l < i := lt_of_le_of_ne (show l ≤ i from hli) (Ne.symm e)
    have iu : i < u := lt_of_le_of_ne (show i ≤ u by change i.val ≤ u.val; omega) f
    exact no_low_between_high_inversion ha il iu (desc l u (il.trans iu) lh uh) uh

private theorem cardAt_order (s m t x y : ℕ) (hx : x < s+m+t) (hy : y < s+m+t) :
    cardAt s m t x < cardAt s m t y ↔
      ((¬ (s ≤ x ∧ x < s+m)) ∧ (s ≤ y ∧ y < s+m)) ∨
      (((s ≤ x ∧ x < s+m) ↔ (s ≤ y ∧ y < s+m)) ∧ y < x) := by
  unfold cardAt
  split_ifs <;> omega

/-- A decreasing high interval forces the exact three-block permutation,
not merely a permutation with the same square avoidance. -/
theorem threeBlocks_of_high_interval {s m t : ℕ} [NeZero (s+m+t)]
    {p : Equiv.Perm (Fin (s+m+t))} (ha : Avoids312 p)
    (hint : ∀ i : Fin (s+m+t), p 0 < p i ↔ s ≤ i.val ∧ i.val < s+m)
    (desc : ∀ i j, i < j → p 0 < p i → p 0 < p j → p j < p i) :
    p = threeBlocks s m t := by
  apply compare_ext
  intro i j
  change p i < p j ↔ cardAt s m t i.val < cardAt s m t j.val
  rw [cardAt_order s m t i.val j.val i.isLt j.isLt, ← hint i, ← hint j]
  have low {x y : Fin (s+m+t)} (hxy : x < y) (hy : p y ≤ p 0) : p y < p x := by
    have hy0 : p y < p 0 := lt_of_le_of_ne hy (fun e =>
      (ne_of_gt ((Fin.zero_le x).trans_lt hxy)) (p.injective e))
    rcases eq_or_lt_of_le (Fin.zero_le x) with hx|hx
    · simpa [← hx] using hy0
    · by_contra! h
      exact ha 0 x y hx hxy ⟨lt_of_le_of_ne h (fun e => hxy.ne (p.injective e)),hy0⟩
  by_cases hi : p 0 < p i <;> by_cases hj : p 0 < p j
  · simp only [hi,hj,not_true_eq_false, false_and, true_and, false_or]
    change p i < p j ↔ j < i
    constructor
    · intro h
      by_contra! le
      exact (not_lt_of_ge (desc i j (lt_of_le_of_ne le (fun e => h.ne (congrArg p e))) hi hj).le) h
    · intro h
      exact desc j i h hj hi
  · simp [hi,hj,not_lt_of_ge ((not_lt.mp hj).trans hi.le)]
  · simp [hi,hj,(not_lt.mp hi).trans_lt hj]
  · simp only [hi,hj,and_false, iff_self, true_and, false_or]
    change p i < p j ↔ j < i
    constructor
    · intro h
      by_contra! le
      exact (not_lt_of_ge (low (lt_of_le_of_ne le (fun e => h.ne (congrArg p e))) (not_lt.mp hj)).le) h
    · intro h
      exact low h (not_lt.mp hi)


/-- On high positions, two cards are in the same decreasing layer when
their index order is the reverse of their value order. -/
def SameLayer {N : ℕ} (p : Equiv.Perm (Fin N)) (i j : Fin N) : Prop :=
  (i ≤ j ∧ p j ≤ p i) ∨ (j ≤ i ∧ p i ≤ p j)

private theorem layer_chain {n : ℕ} {p : Equiv.Perm (Fin (n+1))}
    (hp : Good p) (hl : p (Fin.last n) = 0) {i j k : Fin (n+1)} (hj : p 0 < p j)
    (hij : SameLayer p i j) (hjk : SameLayer p j k) : SameLayer p i k := by
  by_cases a : i = j
  · simpa [a] using hjk
  by_cases b : j = k
  · simpa [← b] using hij
  by_cases c : i = k
  · simp [c,SameLayer]
  have va : p i ≠ p j := fun e => a (p.injective e)
  have vb : p j ≠ p k := fun e => b (p.injective e)
  rcases hij with ⟨ij,ji'⟩ | ⟨ji,ij'⟩ <;> rcases hjk with ⟨jk,kj'⟩ | ⟨kj,jk'⟩
  · exact Or.inl ⟨ij.trans jk, kj'.trans ji'⟩
  · rcases lt_or_gt_of_ne c with ik|ki
    · refine Or.inl ⟨ik.le, le_of_not_gt ?_⟩
      intro bad
      exact high_subword_avoids231 hp hl ik (kj.lt_of_ne (Ne.symm b)) hj
        ⟨ji'.lt_of_ne va.symm,bad⟩
    · refine Or.inr ⟨ki.le, le_of_not_gt ?_⟩
      intro bad
      exact high_subword_avoids231 hp hl ki (ij.lt_of_ne a) hj
        ⟨jk'.lt_of_ne vb,bad⟩
  · rcases lt_or_gt_of_ne c with ik|ki
    · refine Or.inl ⟨ik.le, le_of_not_gt ?_⟩
      intro bad
      exact hp.1 j i k (ji.lt_of_ne (Ne.symm a)) ik ⟨bad,kj'.lt_of_ne vb.symm⟩
    · refine Or.inr ⟨ki.le, le_of_not_gt ?_⟩
      intro bad
      exact hp.1 j k i (jk.lt_of_ne b) ki ⟨bad,ij'.lt_of_ne va⟩
  · exact Or.inr ⟨kj.trans ji,ij'.trans jk'⟩

/-- The high cards split canonically into decreasing layers. -/
def highLayers {n : ℕ} {p : Equiv.Perm (Fin (n+1))}
    (hp : Good p) (hl : p (Fin.last n) = 0) : Setoid {i // p 0 < p i} where
  r i j := SameLayer p i.val j.val
  iseqv := {
    refl := fun _ => Or.inl ⟨le_rfl,le_rfl⟩
    symm := fun h => Or.symm h
    trans := fun {_i j _k} => layer_chain hp hl j.property }

/-- Each high layer is contiguous even in the original deck (lows cannot
intervene), and all three of its values are in strictly decreasing order. -/
theorem layer_interval {n : ℕ} {p : Equiv.Perm (Fin (n+1))}
    (hp : Good p) (hl : p (Fin.last n) = 0) {i j k : Fin (n+1)}
    (hij : i < j) (hjk : j < k) (hk : p 0 < p k)
    (inv : p k < p i) : p 0 < p j ∧ p k < p j ∧ p j < p i := by
  have h := no_low_between_high_inversion hp.1 hij hjk inv hk
  have neq₁ : p i ≠ p j := fun e => hij.ne (p.injective e)
  have neq₂ : p j ≠ p k := fun e => hjk.ne (p.injective e)
  have h₁ := hp.1 i j k hij hjk
  have h₂ := high_subword_avoids231 hp hl hij hjk hk
  exact ⟨h,by omega,by omega⟩


private theorem transport_single_layer {N s m t : ℕ} [NeZero N]
    (e : N = s+m+t) (hs : 0 < s) (hm : 0 < m) (ht : 0 < t)
    {p : Equiv.Perm (Fin N)} (hp : Good p)
    (hint : ∀ i : Fin N, p 0 < p i ↔ s ≤ i.val ∧ i.val < s+m)
    (desc : ∀ i j, i < j → p 0 < p i → p 0 < p j → p j < p i) :
    s ≤ t ∧ m ≤ t ∧ ∀ i : Fin N, (p i).val = cardAt s m t i.val := by
  subst N
  obtain rfl := threeBlocks_of_high_interval hp.1 hint desc
  obtain ⟨hst,hmt⟩ := (threeBlocks_square_avoids321_iff s m t hs hm ht).mp hp.2
  exact ⟨hst,hmt,fun _ => rfl⟩

/-- Every actual terminal-minimum permutation having a nonempty decreasing
high part is precisely a member of the admissible three-block family. -/
theorem one_high_layer_classification {n : ℕ} {p : Equiv.Perm (Fin (n+1))}
    (hp : Good p) (hl : p (Fin.last n) = 0) (hex : ∃ i, p 0 < p i)
    (desc : ∀ i j, i < j → p 0 < p i → p 0 < p j → p j < p i) :
    ∃ s m t : ℕ, 0 < s ∧ 0 < m ∧ 0 < t ∧ s+m+t = n+1 ∧ s ≤ t ∧ m ≤ t ∧
      ∀ i : Fin (n+1), (p i).val = cardAt s m t i.val := by
  obtain ⟨s,m,t,hs,hm,ht,e,hint⟩ := oneHighLayer_interval hp.1 hl hex desc
  exact ⟨s,m,t,hs,hm,ht,e,transport_single_layer e.symm hs hm ht hp hint desc⟩


/-- The unrestricted target and the explicit normalized counting formula
are equivalent. This locates the exact remaining enumeration problem. -/
theorem unrestrictedEnumeration_iff_component_counts :
    UnrestrictedEnumeration ↔ ∀ j, Nat.card (HeadDeck j) = componentCount (j+1) := by
  refine ⟨?_, unrestrictedEnumeration_of_component_counts⟩
  intro target n
  have actual (n : ℕ) : Nat.card (GoodDeck n) = predictedCount n := target n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have total := actual (n+1)
    rw [actual_renewal, predictedCount, ← Fin.sum_univ_eq_sum_range] at total
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at total
    have pref : (∑ i : Fin n, Nat.card (HeadDeck i.val) * Nat.card (GoodDeck (n-i.val))) =
                ∑ i : Fin n, componentCount (i.val+1) * predictedCount (n-i.val) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [ih i.val i.isLt,actual]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.sub_self, actual_empty,
      Nat.mul_one, predictedCount] at total
    rw [pref] at total
    exact Nat.add_left_cancel total


abbrev High {n : ℕ} (p : Equiv.Perm (Fin (n+1))) := {i // p 0 < p i}

/-- All high positions lying at or below the first card belong to the
same layer. Their preimages occur in the reverse order of their labels. -/
theorem early_high_layer {n : ℕ} {p : Equiv.Perm (Fin (n+1))}
    (hp : Good p) (hl : p (Fin.last n) = 0) {i j : High p}
    (ei : i.val ≤ p 0) (ej : j.val ≤ p 0) : SameLayer p i.val j.val := by
  have descending (u v : High p) (_eu : u.val ≤ p 0) (ev : v.val ≤ p 0)
      (h : u < v) : p v.val < p u.val := by
    apply (high_preimage_order hp hl v.property u.property).mp
    by_contra! rev
    have ne : p.symm u.val ≠ p.symm v.val := fun e => h.ne (Subtype.ext (p.symm.injective e))
    have hlow := low_values_decrease hp.1 (rev.lt_of_ne ne)
      (show p (p.symm v.val) ≤ p 0 by simpa)
    have := (show v.val < u.val by simpa using hlow)
    exact (not_lt_of_gt h) this
  rcases lt_trichotomy i j with ij | rfl | ji
  · exact Or.inl ⟨ij.le, (descending i j ei ej ij).le⟩
  · exact Or.inl ⟨le_rfl,le_rfl⟩
  · exact Or.inr ⟨ji.le, (descending j i ej ei ji).le⟩

/-- Every nonreversal terminal-minimum deck has an early high position. -/
theorem exists_early_high {n : ℕ} {p : Equiv.Perm (Fin (n+1))}
    (hl : p (Fin.last n) = 0) (ha : p 0 < Fin.last n) :
    ∃ i : High p, i.val ≤ p 0 := by
  classical
  by_contra! h
  let S := Finset.Iic (p 0)
  have sub : S.image p ⊆ S := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    apply Finset.mem_Iic.mpr
    by_contra! high
    exact (not_lt_of_ge (Finset.mem_Iic.mp hi)) (h ⟨i,high⟩)
  have eq : S.image p = S := Finset.eq_of_subset_of_card_le sub
    (Finset.card_image_of_injective S p.injective).ge
  have hz : (0 : Fin (n+1)) ∈ S.image p := by
    rw [eq]
    exact Finset.mem_Iic.mpr (Fin.zero_le _)
  obtain ⟨i,hi,h0⟩ := Finset.mem_image.mp hz
  have ei : i = Fin.last n := p.injective (h0.trans hl.symm)
  exact (not_le_of_gt ha) (ei ▸ Finset.mem_Iic.mp hi)

private theorem high_preimage_weak {n : ℕ} {p : Equiv.Perm (Fin (n+1))}
    (hp : Good p) (hl : p (Fin.last n) = 0) (i j : High p) :
    p.symm i.val ≤ p.symm j.val ↔ p i.val ≤ p j.val := by
  simpa only [not_lt] using not_congr (high_preimage_order hp hl j.property i.property)

/-- Pulling a pair of late high positions back by the permutation
preserves and reflects layer equivalence. -/
theorem preimage_layer_iff {n : ℕ} {p : Equiv.Perm (Fin (n+1))}
    (hp : Good p) (hl : p (Fin.last n) = 0) (i j : High p) :
    SameLayer p (p.symm i.val) (p.symm j.val) ↔ SameLayer p i.val j.val := by
  simp only [SameLayer, p.apply_symm_apply, high_preimage_weak hp hl i j,
    high_preimage_weak hp hl j i]
  tauto

namespace Layers

variable {n : ℕ} {p : Equiv.Perm (Fin (n+1))}

private def related (x y : High p) := SameLayer p x.val y.val

private theorem related_refl (x : High p) : related x x := Or.inl ⟨le_rfl,le_rfl⟩
private theorem related_symm {x y : High p} (h : related x y) : related y x := Or.symm h

private noncomputable def start (x : High p) : High p := by
  classical
  exact (Finset.univ.filter (fun y => related x y)).min'
    ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,related_refl x⟩⟩

private theorem start_mem (x : High p) : related x (start x) := by
  classical
  unfold start
  exact (Finset.mem_filter.mp (Finset.min'_mem _ _)).2

private theorem start_le {x y : High p} (h : related x y) : start x ≤ y := by
  classical
  unfold start
  exact Finset.min'_le _ y (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)

variable (hp : Good p) (hl : p (Fin.last n) = 0)
include hp hl

private theorem start_eq_iff (x y : High p) : start x = start y ↔ related x y := by
  constructor
  · intro h
    have a := start_mem x
    rw [h] at a
    exact layer_chain hp hl (start y).property a (related_symm (start_mem y))
  · intro h
    apply le_antisymm
    · exact start_le (layer_chain hp hl y.property h (start_mem y))
    · exact start_le (layer_chain hp hl x.property (related_symm h) (start_mem x))

private theorem start_mono : Monotone (@start n p) := by
  intro x y hxy
  by_contra! bad
  have lo : start y < x := lt_of_lt_of_le bad (start_le (related_refl x))
  have xy : x < y := hxy.lt_of_ne (fun e => bad.ne (by rw [e]))
  have sy : related (start y) y := related_symm (start_mem y)
  have inv : p y.val < p (start y).val := by
    rcases sy with sy | sy
    · exact sy.2.lt_of_ne (fun e => ((lo.trans xy).ne) (Subtype.ext (p.injective e.symm)))
    · exact False.elim ((not_le_of_gt (lo.trans xy)) sy.1)
  have v := layer_interval hp hl lo xy y.property inv
  have eq := (start_eq_iff hp hl x y).mpr (Or.inl ⟨hxy,v.2.1.le⟩)
  exact bad.ne eq.symm

private theorem cross_order {x y : High p} (h : start x < start y) :
    x < y ∧ p x.val < p y.val := by
  have hxy : x < y := lt_of_not_ge (fun yx => (not_le_of_gt h) (start_mono hp hl yx))
  constructor
  · exact hxy
  · apply lt_of_not_ge
    intro bad
    exact h.ne ((start_eq_iff hp hl x y).mpr (Or.inl ⟨hxy.le, bad⟩))

/-- Pulling every layer back using one eligible representative gives a
strictly increasing endomorphism of the ordered layer starts, hence the
identity. This is the finite layer-matching step. -/
private theorem late_preimage_stays
    (rep : ∀ x : High p, ∃ y : High p, related x y ∧ p 0 < y.val)
    {u : High p} (hu : p 0 < u.val) :
    related u (⟨p.symm u.val,by simpa using hu⟩ : High p) := by
  classical
  let K := {x : High p // start x = x}
  have idemp (x : High p) : start (start x) = start x :=
    (start_eq_iff hp hl _ _).mpr (related_symm (start_mem x))
  let loc (x : High p) : K := ⟨start x,idemp x⟩
  let lift (x : High p) (hx : p 0 < x.val) : High p := ⟨p.symm x.val,by simpa using hx⟩
  choose take htake held using rep
  let f (a : K) : K := loc (lift (take a.val) (held a.val))
  have loc_take (a : K) : start (take a.val) = a.val :=
    ((start_eq_iff hp hl _ _).mpr (htake a.val)).symm.trans a.property
  have mono : StrictMono f := by
    intro a b hab
    have h : start (take a.val) < start (take b.val) := by
      rw [loc_take,loc_take]
      exact hab
    have ho := cross_order hp hl h
    have hi := (high_preimage_order hp hl (take a.val).property (take b.val).property).mpr ho.2
    have le := start_mono hp hl (show lift (take a.val) (held a.val) ≤ lift (take b.val) (held b.val) from hi.le)
    refine le.lt_of_ne ?_
    intro e
    have pair := (start_eq_iff hp hl _ _).mp e
    exact h.ne ((start_eq_iff hp hl _ _).mpr ((preimage_layer_iff hp hl _ _).mp pair))
  have fixed := congrFun mono.eq_id (loc u)
  have eq : start (lift (take (loc u).val) (held (loc u).val)) = start u :=
    congrArg Subtype.val fixed
  have sam : related (take (loc u).val) u :=
    (start_eq_iff hp hl _ _).mp (loc_take (loc u))
  have samen : related (lift (take (loc u).val) (held (loc u).val)) (lift u hu) :=
    (preimage_layer_iff hp hl _ _).mpr sam
  exact (start_eq_iff hp hl _ _).mp (eq.symm.trans ((start_eq_iff hp hl _ _).mpr samen))

/-- When there is more than one layer, the layer containing the largest
card has no positions at or below the first card. -/
private theorem top_layer_late
    (many : ∃ x y : High p, ¬related x y) {top u : High p}
    (htop : p top.val = Fin.last n) (hu : related top u) :
    p 0 < u.val := by
  by_contra! hearly
  have eq := (start_eq_iff hp hl _ _).mpr hu
  have alltop (x : High p) : start x = start top := by
    have bound : start x ≤ start top := by
      apply le_of_not_gt
      intro bad
      have v := (cross_order hp hl bad).2
      rw [htop] at v
      exact (not_lt_of_ge (Fin.le_last _)) v
    by_cases hx : x.val ≤ p 0
    · exact ((start_eq_iff hp hl _ _).mpr (early_high_layer hp hl hx hearly)).trans eq.symm
    · exact le_antisymm bound (eq ▸ start_mono hp hl
        (show u ≤ x from (hearly.trans (le_of_not_ge hx))))
  obtain ⟨x,y,xy⟩ := many
  exact xy ((start_eq_iff hp hl x y).mp ((alltop x).trans (alltop y).symm))

omit hp in
private theorem not_top_invariant {top : High p} (maxval : p top.val = Fin.last n)
    (closed : ∀ x : High p, related top x →
      ∃ y : High p, y.val = p.symm x.val ∧ related top y) : False := by
  classical
  let S := Finset.univ.filter (fun i : Fin (n+1) => ∃ x : High p, x.val = i ∧ related top x)
  have sub : S.image p.symm ⊆ S := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨x,rfl,hx⟩ := (Finset.mem_filter.mp hj).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,closed x hx⟩
  have eq : S.image p.symm = S := Finset.eq_of_subset_of_card_le sub
    (Finset.card_image_of_injective S p.symm.injective).ge
  have ht : top.val ∈ S.image p.symm := by
    rw [eq]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,top,rfl,related_refl top⟩
  obtain ⟨j,hj,e⟩ := Finset.mem_image.mp ht
  have lastj : j = Fin.last n := by simpa [maxval] using congrArg p e
  obtain ⟨x,hx,_⟩ := (Finset.mem_filter.mp hj).2
  have impossible := x.property
  rw [hx,lastj,hl] at impossible
  exact (not_lt_of_ge (Fin.zero_le _)) impossible

/-- With at least two high layers, the first layer is exactly the set of
early high positions. In particular it cannot straddle the initial-card
threshold. The proof uses the finite ordered layer-matching map above. -/
theorem initial_layer_exact
    (many : ∃ x y : High p, ¬SameLayer p x.val y.val) :
    ∃ a : High p, ∀ x : High p, SameLayer p a.val x.val ↔ x.val ≤ p 0 := by
  classical
  have somehigh := many.choose.property
  have below : p 0 < Fin.last n := somehigh.trans_le (Fin.le_last _)
  let top : High p := ⟨p.symm (Fin.last n),by simpa using below⟩
  have maxval : p top.val = Fin.last n := p.apply_symm_apply _
  have missing : ¬∀ x : High p, ∃ y : High p, related x y ∧ p 0 < y.val := by
    intro rep
    apply not_top_invariant hl maxval
    intro x hx
    have hxlate := top_layer_late hp hl many maxval hx
    have stay := late_preimage_stays hp hl rep hxlate
    exact ⟨_,rfl,layer_chain hp hl x.property hx stay⟩
  push Not at missing
  obtain ⟨a,stop⟩ := missing
  have ea := stop a (related_refl a)
  exact ⟨a,fun x => ⟨stop x,early_high_layer hp hl ea⟩⟩

/-- No position in the last high layer maps to another high position.
In value coordinates, the entire last high interval consists of low sites. -/
theorem final_layer_lands_low
    (many : ∃ x y : High p, ¬SameLayer p x.val y.val) {top u : High p}
    (maxval : p top.val = Fin.last n) (hu : SameLayer p top.val u.val) :
    p (p u.val) ≤ p 0 := by
  by_contra! bad
  let v : High p := ⟨p u.val,bad⟩
  let v' : High p := ⟨p.symm v.val,by simpa [v] using u.property⟩
  have ev' : v' = u := Subtype.ext (p.symm_apply_apply _)
  have bound (x : High p) : start x ≤ start top := by
    apply le_of_not_gt
    intro h
    have ord := (cross_order hp hl h).2
    rw [maxval] at ord
    exact (not_lt_of_ge (Fin.le_last _)) ord
  have vt : related v top := by
    apply (start_eq_iff hp hl _ _).mp
    apply le_antisymm (bound v)
    apply le_of_not_gt
    intro strict
    have ltvt := (cross_order hp hl strict).2
    have late := top_layer_late hp hl many maxval (related_refl top)
    let back : High p := ⟨p.symm top.val,by simpa using late⟩
    have bef : v' < back := (high_preimage_order hp hl v.property top.property).mpr ltvt
    have est := (start_eq_iff hp hl _ _).mpr hu
    have le := start_mono hp hl bef.le
    rw [ev',← est] at le
    have eq : start u = start back := est.symm.trans (le_antisymm le (bound _))
    have inv := (start_eq_iff hp hl _ _).mp eq
    rw [← ev'] at inv
    exact strict.ne ((start_eq_iff hp hl _ _).mpr ((preimage_layer_iff hp hl v top).mp inv))
  apply not_top_invariant hl maxval
  intro x hx
  have late := top_layer_late hp hl many maxval hx
  let back : High p := ⟨p.symm x.val,by simpa using late⟩
  have vx := layer_chain hp hl top.property vt hx
  have z : related v' back := (preimage_layer_iff hp hl v x).mpr vx
  rw [ev'] at z
  exact ⟨back,rfl,layer_chain hp hl u.property hu z⟩

/-- After removing the first target layer and last source layer, pulling
back an eligible position gives a perfect matching of layers. This is the
surjectivity direction. Equivalence of the matches is preimage_layer_iff. -/
theorem every_nonfinal_layer_reaches_high
    (many : ∃ x y : High p, ¬SameLayer p x.val y.val) {top u : High p}
    (maxval : p top.val = Fin.last n) (hu : ¬SameLayer p top.val u.val) :
    ∃ x : High p, SameLayer p u.val x.val ∧ p 0 < p (p x.val) := by
  classical
  obtain ⟨a,ha⟩ := initial_layer_exact hp hl many
  let K := {x : High p // start x = x}
  have idemp (x : High p) : start (start x) = start x :=
    (start_eq_iff hp hl _ _).mpr (related_symm (start_mem x))
  let mark (x : High p) : K := ⟨start x,idemp x⟩
  have markeq (x y : High p) : mark x = mark y ↔ related x y := by
    exact Subtype.ext_iff.trans (start_eq_iff hp hl _ _)
  have late (x : K) (h : x ≠ mark a) : p 0 < x.val.val := by
    by_contra! low
    have eq := (start_eq_iff hp hl _ _).mpr ((ha x.val).mpr low)
    exact h (Subtype.ext (x.property.symm.trans eq.symm))
  let go (x : K) (h : x ≠ mark a) : High p := ⟨p.symm x.val.val,by simpa using late x h⟩
  let f (x : K) : K := if h : x = mark a then mark top else mark (go x h)
  have neq (x : K) (h : x ≠ mark a) : mark (go x h) ≠ mark top := by
    intro eq
    have same := related_symm ((markeq _ _).mp eq)
    have low := final_layer_lands_low hp hl many maxval same
    have high := x.val.property
    simp only [go,p.apply_symm_apply] at low
    exact (not_le_of_gt high) low
  have inj : Function.Injective f := by
    intro x y e
    by_cases hx : x = mark a <;> by_cases hy : y = mark a
    · exact hx.trans hy.symm
    · exact False.elim (neq y hy (by simpa [f,hx,hy] using e.symm))
    · exact False.elim (neq x hx (by simpa [f,hx,hy] using e))
    · have eq : mark (go x hx) = mark (go y hy) := by simpa [f,hx,hy] using e
      have so := (preimage_layer_iff hp hl x.val y.val).mp ((markeq _ _).mp eq)
      have t := (start_eq_iff hp hl _ _).mpr so
      exact Subtype.ext ((x.property.symm.trans t).trans y.property)
  obtain ⟨v,hv⟩ := Finite.surjective_of_injective inj (mark u)
  by_cases early : v = mark a
  · have eq : mark top = mark u := by simpa [f,early] using hv
    exact False.elim (hu ((markeq _ _).mp eq))
  · have eq : mark (go v early) = mark u := by simpa [f,early] using hv
    exact ⟨go v early,(markeq _ _).mp eq.symm,by simpa [go] using v.val.property⟩

/-- The first high position itself (as a label) occurs strictly earlier
in the original deck. -/
theorem preimage_of_first_high
    (many : ∃ x y : High p, ¬SameLayer p x.val y.val)
    {first : High p} (hfirst : ∀ y : High p, first ≤ y) :
    p.symm first.val < first.val := by
  have below := first.property.trans_le (Fin.le_last _)
  let top : High p := ⟨p.symm (Fin.last n),by simpa using below⟩
  have maxval : p top.val = Fin.last n := p.apply_symm_apply _
  obtain ⟨any,he⟩ := exists_early_high hl below
  have early : first.val ≤ p 0 := (show first.val ≤ any.val from hfirst any).trans he
  have notFinal : ¬ SameLayer p top.val first.val := fun same =>
    (not_lt_of_ge early) (top_layer_late hp hl many maxval same)
  obtain ⟨x,hx,highImage⟩ := every_nonfinal_layer_reaches_high hp hl many maxval notFinal
  let t : High p := ⟨p x.val,highImage⟩
  obtain ⟨a,ha⟩ := initial_layer_exact hp hl many
  have af := (ha first).mpr early
  have nt : ¬related first t := fun h => (not_le_of_gt x.property)
    ((ha t).mp (layer_chain hp hl first.property af h))
  have ord : p first.val < p t.val := lt_of_not_ge (fun h => nt (Or.inl ⟨hfirst t,h⟩))
  have before : p.symm first.val < x.val := by
    simpa [t] using (high_preimage_order hp hl first.property t.property).mpr ord
  by_contra! ge
  have ne : first.val ≠ p.symm first.val := by
    intro e
    have z : p first.val = first.val := by simpa using congrArg p e
    exact (not_le_of_gt first.property) (z.symm ▸ early)
  have between := ge.lt_of_ne ne
  have fx : first.val < x.val := between.trans before
  have inv : p x.val < p first.val := by
    rcases hx with h|h
    · exact h.2.lt_of_ne (fun e => fx.ne (p.injective e.symm))
    · exact False.elim ((not_le_of_gt fx) h.1)
  have valhigh := (layer_interval hp hl between before x.property inv).1
  exact (not_lt_of_ge early) (by simpa using valhigh)

omit hl in
private theorem consecutive_lows {i j : Fin (n+1)} (neigh : j.val=i.val+1)
    (hi : p i ≤ p 0) (hj : p j ≤ p 0) : (p i).val = (p j).val+1 := by
  have ij : i < j := by change i.val < j.val; omega
  have dec := low_values_decrease hp.1 ij hj
  by_contra! diff
  let y : Fin (n+1) := ⟨(p j).val+1,by change (p j).val < (p i).val at dec; have := (p i).isLt; omega⟩
  have yi : y < p i := by change (p j).val+1 < (p i).val; change (p j).val < (p i).val at dec; omega
  have jy : p j < y := by change (p j).val < (p j).val+1; omega
  let v := p.symm y
  have vy : p v = y := p.apply_symm_apply _
  have il : i < v := by
    rcases lt_trichotomy i v with a|a|a
    · exact a
    · exact False.elim (yi.ne (vy.symm.trans (congrArg p a.symm)))
    · exact False.elim ((not_lt_of_ge yi.le) (vy ▸ low_values_decrease hp.1 a hi))
  have vj : v < j := by
    rcases lt_trichotomy v j with a|a|a
    · exact a
    · exact False.elim (jy.ne ((congrArg p a.symm).trans vy))
    · have lower := low_values_decrease hp.1 a (show p v ≤ p 0 from vy ▸ yi.le.trans hi)
      rw [vy] at lower
      exact False.elim ((not_lt_of_ge jy.le) lower)
  change i.val < v.val at il
  change v.val < j.val at vj
  omega

omit hl in
private theorem initial_low_formula {first : High p} (hfirst : ∀ y : High p, first ≤ y)
    (i : Fin (n+1)) (hi : i < first.val) : (p i).val + i.val = (p 0).val := by
  have low (z : Fin (n+1)) (hz : z < first.val) : p z ≤ p 0 := by
    by_contra! h
    exact (not_le_of_gt hz) (hfirst ⟨z,h⟩)
  obtain ⟨i,ib⟩ := i
  induction i with
  | zero => rfl
  | succ j ih =>
    let v : Fin (n+1) := ⟨j,by omega⟩
    have step : v < (⟨j+1,ib⟩ : Fin (n+1)) := by change j < j+1; omega
    have prev : (p v).val+j=(p 0).val := ih (by omega) (step.trans hi)
    have next := consecutive_lows hp (i := v) (j := ⟨j+1,ib⟩) rfl
      (low v (step.trans hi)) (low _ hi)
    change (p ⟨j+1,ib⟩).val+(j+1)=(p 0).val
    omega

/-- The two main scales of every multiple-layer component are linked:
in one-based notation the first card is exactly twice the length of its
initial low run. -/
theorem first_card_eq_twice_low_run
    (many : ∃ x y : High p, ¬SameLayer p x.val y.val)
    {first : High p} (hfirst : ∀ y : High p, first ≤ y) :
    (p 0).val+1 = 2*first.val.val := by
  let u := p.symm first.val
  have uf : u < first.val := preimage_of_first_high hp hl many hfirst
  have pu : p u = first.val := p.apply_symm_apply _
  have initial := initial_low_formula hp hfirst u uf
  rw [pu] at initial
  suffices adj : u.val+1 = first.val.val by omega
  by_contra! gap
  let v : Fin (n+1) := ⟨u.val+1,by have := first.val.isLt; change u.val < first.val.val at uf; omega⟩
  have uv : u < v := by change u.val < u.val+1; omega
  have vf : v < first.val := by change u.val+1 < first.val.val; change u.val < first.val.val at uf; omega
  have vr := initial_low_formula hp hfirst v vf
  have pvf : p v < first.val := by change (p v).val < first.val.val; change (p v).val+(u.val+1)=_ at vr; omega
  have vr' := initial_low_formula hp hfirst (p v) pvf
  have low : p (p v) ≤ p 0 := by change (p (p v)).val ≤ (p 0).val; omega
  have pos : 0 < p (p v) := by
    apply lt_of_le_of_ne (Fin.zero_le _)
    intro e
    have z := p.injective (hl.trans e)
    exact (not_lt_of_ge (Fin.le_last _)) (z ▸ pvf : Fin.last n < first.val)
  let t := p.symm (Fin.last n)
  have mt : p t = Fin.last n := p.apply_symm_apply _
  have mtHigh : p 0 < p t := mt ▸ first.property.trans_le (Fin.le_last _)
  have ft : first.val ≤ t := hfirst ⟨t,mtHigh⟩
  have p2t : p (p t) = 0 := by rw [mt,hl]
  have p2u : p 0 < p (p u) := pu ▸ first.property
  exact (hp.2 u v t uv (vf.trans_le ft)) ⟨by simpa only [p2t] using pos,low.trans_lt p2u⟩

/-- A high position outside the final layer has a high square value.
Otherwise the first square high, that value, and the terminal-layer zero
would decrease. -/
theorem last_layer_exact
    (many : ∃ x y : High p, ¬SameLayer p x.val y.val) {top first : High p}
    (maxval : p top.val = Fin.last n) (hfirst : ∀ y : High p, first ≤ y) (x : High p) :
    SameLayer p top.val x.val ↔ p (p x.val) ≤ p 0 := by
  refine ⟨final_layer_lands_low hp hl many maxval,?_⟩
  intro low
  by_contra! h
  have before : start x < start top := by
    rcases lt_trichotomy (start x) (start top) with lt|e|gt
    · exact lt
    · exact False.elim (h ((start_eq_iff hp hl _ _).mp e.symm))
    · have ord := (cross_order hp hl gt).2
      rw [maxval] at ord
      exact False.elim ((not_lt_of_ge (Fin.le_last _)) ord)
  have xt := (cross_order hp hl before).1
  have valne : p (p x.val) ≠ 0 := by
    intro e
    have ex := p.injective (e.trans hl.symm)
    exact xt.ne (Subtype.ext (p.injective (ex.trans maxval.symm)))
  have pos := lt_of_le_of_ne (Fin.zero_le _) (Ne.symm valne)
  have early := preimage_of_first_high hp hl many hfirst
  have rise : p 0 < p (p (p.symm first.val)) := by simpa using first.property
  have zero : p (p top.val) = 0 := by rw [maxval,hl]
  exact hp.2 (p.symm first.val) x.val top.val (early.trans_le (hfirst x)) xt
    ⟨by simpa only [zero] using pos,low.trans_lt rise⟩

/-- Among positions strictly above the first-card threshold, the high
positions form an initial interval. -/
theorem late_high_initial_interval
    (many : ∃ x y : High p, ¬SameLayer p x.val y.val) {top first : High p}
    (maxval : p top.val = Fin.last n) (hfirst : ∀ y : High p, first ≤ y)
    {x y : Fin (n+1)} (ax : p 0 < x) (xy : x < y) (hy : p 0 < p y) : p 0 < p x := by
  let u : High p := ⟨p.symm x,by simpa using ax⟩
  let v : High p := ⟨p.symm y,by simpa using ax.trans xy⟩
  by_contra! low
  have eq := (last_layer_exact hp hl many maxval hfirst u).mpr (by simpa [u] using low)
  have notEq : ¬related top v := fun e => (not_le_of_gt hy)
    (by simpa [v] using (last_layer_exact hp hl many maxval hfirst v).mp e)
  have st := (start_eq_iff hp hl _ _).mpr eq
  rcases lt_trichotomy (start v) (start u) with lt|same|gt
  · have o := (cross_order hp hl lt).2
    exact (not_lt_of_gt xy) (by simpa [u,v] using o)
  · exact notEq ((start_eq_iff hp hl _ _).mp (st.trans same.symm))
  · rw [← st] at gt
    have o := (cross_order hp hl gt).2
    rw [maxval] at o
    exact (not_lt_of_ge (Fin.le_last _)) o

/-- No low card can intervene between the first high card and the
first-card threshold. Such a gap would supply the middle of a decreasing
triple in the square. -/
private theorem no_early_gap
    (many : ∃ x y : High p, ¬SameLayer p x.val y.val)
    {first : High p} (hfirst : ∀ y : High p, first ≤ y) {i : Fin (n+1)}
    (fi : first.val ≤ i) (ia : i ≤ p 0) : p 0 < p i := by
  by_contra! low
  have s := first_card_eq_twice_low_run hp hl many hfirst
  have early := preimage_of_first_high hp hl many hfirst
  let t : High p := ⟨p.symm (Fin.last n),by
    simpa using first.property.trans_le (Fin.le_last _)⟩
  have mt : p t.val = Fin.last n := p.apply_symm_apply _
  have late := top_layer_late hp hl many mt (related_refl t)
  have pi : p i < first.val := by
    by_contra! ge
    let j : Fin (n+1) := ⟨(p 0).val-(p i).val,by have := (p 0).isLt; omega⟩
    have jf : j < first.val := by
      change (p 0).val-(p i).val < first.val.val
      change first.val.val ≤ (p i).val at ge
      have fpos : 0 < first.val.val := by
        change (p.symm first.val).val < first.val.val at early
        omega
      omega
    have eq := initial_low_formula hp hfirst j jf
    have same : p j = p i := by
      apply Fin.ext
      change (p j).val+((p 0).val-(p i).val)=(p 0).val at eq
      change (p i).val ≤ (p 0).val at low
      omega
    exact (ne_of_lt (jf.trans_le fi)) (p.injective same)
  have vr := initial_low_formula hp hfirst (p i) pi
  have lower : p (p i) ≤ p 0 := by change (p (p i)).val ≤ (p 0).val; omega
  have pos : 0 < p (p i) := by
    apply lt_of_le_of_ne (Fin.zero_le _)
    intro e
    have z := p.injective (hl.trans e)
    exact (not_lt_of_ge (Fin.le_last _)) (z ▸ pi : Fin.last n < first.val)
  have p2t : p (p t.val) = 0 := by rw [mt,hl]
  have rise : p 0 < p (p (p.symm first.val)) := by simpa using first.property
  exact hp.2 _ i _ (early.trans_le fi) (ia.trans_lt late)
    ⟨by simpa only [p2t] using pos,lower.trans_lt rise⟩

/-- The high positions are precisely an interval leaving equally many
low positions on either side. Its length and both endpoints are forced. -/
theorem high_interval_exact
    (many : ∃ x y : High p, ¬SameLayer p x.val y.val)
    {first : High p} (hfirst : ∀ y : High p, first ≤ y) (i : Fin (n+1)) :
    p 0 < p i ↔ first.val.val ≤ i.val ∧ i.val < n+1-first.val.val := by
  classical
  let t : High p := ⟨p.symm (Fin.last n),by
    simpa using first.property.trans_le (Fin.le_last _)⟩
  have mt : p t.val = Fin.last n := p.apply_symm_apply _
  let maxPos := (Finset.univ : Finset (High p)).max' ⟨first,Finset.mem_univ _⟩
  have mx (x : High p) : x ≤ maxPos := Finset.le_max' _ _ (Finset.mem_univ _)
  have interval (j : Fin (n+1)) : p 0 < p j ↔ first.val ≤ j ∧ j ≤ maxPos.val := by
    constructor
    · intro hh
      exact ⟨hfirst ⟨j,hh⟩,mx ⟨j,hh⟩⟩
    · rintro ⟨fj,jm⟩
      rcases eq_or_lt_of_le jm with e|e
      · exact e ▸ maxPos.property
      rcases le_or_gt j (p 0) with ja|aj
      · exact no_early_gap hp hl many hfirst fj ja
      · exact late_high_initial_interval hp hl many mt hfirst aj e maxPos.property
  have map : (Finset.Icc first.val maxPos.val).image p = Finset.Ioi (p 0) := by
    ext y
    constructor
    · intro h
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_Ioi.mpr ((interval j).mpr (Finset.mem_Icc.mp hj))
    · intro h
      have hy : p 0 < p (p.symm y) := by simpa using Finset.mem_Ioi.mp h
      exact Finset.mem_image.mpr ⟨p.symm y,Finset.mem_Icc.mpr ((interval _).mp hy),p.apply_symm_apply _⟩
  have cards := congrArg Finset.card map
  rw [Finset.card_image_of_injective _ p.injective,Fin.card_Icc,Fin.card_Ioi] at cards
  have eq := first_card_eq_twice_low_run hp hl many hfirst
  have a := (p 0).isLt
  have ord : first.val.val ≤ maxPos.val.val := hfirst maxPos
  rw [interval]
  change (first.val.val ≤ i.val ∧ i.val ≤ maxPos.val.val) ↔ _
  omega

private theorem size_bound
    (many : ∃ x y : High p, ¬SameLayer p x.val y.val)
    {first : High p} (hfirst : ∀ y : High p, first ≤ y) :
    3*first.val.val < n+1 := by
  let top : High p := ⟨p.symm (Fin.last n),by simpa using first.property.trans_le (Fin.le_last _)⟩
  have late := top_layer_late hp hl many (show p top.val = Fin.last n from p.apply_symm_apply _)
    (related_refl top)
  have endp := ((high_interval_exact hp hl many hfirst _).mp top.property).2
  have cs := first_card_eq_twice_low_run hp hl many hfirst
  change (p 0).val < top.val.val at late
  omega

private theorem low_after_prefix
    (many : ∃ x y : High p, ¬SameLayer p x.val y.val)
    {first : High p} (hfirst : ∀ y : High p, first ≤ y) {i : Fin (n+1)}
    (fi : first.val ≤ i) (low : p i ≤ p 0) : p i < first.val := by
  by_contra! ge
  have cs := first_card_eq_twice_low_run hp hl many hfirst
  let j : Fin (n+1) := ⟨(p 0).val-(p i).val,by have := (p 0).isLt; omega⟩
  have jf : j < first.val := by
    change (p 0).val-(p i).val < first.val.val
    change first.val.val ≤ (p i).val at ge
    omega
  have val := initial_low_formula hp hfirst j jf
  have eq : p j = p i := by
    apply Fin.ext
    change (p j).val+((p 0).val-(p i).val)=(p 0).val at val
    change (p i).val ≤ (p 0).val at low
    omega
  exact (ne_of_lt (jf.trans_le fi)) (p.injective eq)

/-- The preimage of the high-position interval is an initial interval. -/
private theorem high_preimage_downset
    (many : ∃ x y : High p, ¬SameLayer p x.val y.val)
    {first : High p} (hfirst : ∀ y : High p, first ≤ y)
    {i j : Fin (n+1)} (ij : i < j) (hj : p 0 < p (p j)) : p 0 < p (p i) := by
  have gap := high_interval_exact hp hl many hfirst
  have cs := first_card_eq_twice_low_run hp hl many hfirst
  have wide := size_bound hp hl many hfirst
  rcases lt_or_ge i first.val with bef|fi
  · apply (gap _).mpr
    have pre := initial_low_formula hp hfirst i bef
    change i.val < first.val.val at bef
    omega
  have jhigh : p 0 < p j := by
    by_contra! low
    have after := low_after_prefix hp hl many hfirst (fi.trans ij.le) low
    exact (not_le_of_gt after) ((gap _).mp hj).1
  have jj := (gap _).mp jhigh
  have ihigh : p 0 < p i := (gap _).mpr ⟨fi,lt_trans (show i.val < j.val from ij) jj.2⟩
  let a : High p := ⟨i,ihigh⟩
  let b : High p := ⟨j,jhigh⟩
  let top : High p := ⟨p.symm (Fin.last n),by simpa using first.property.trans_le (Fin.le_last _)⟩
  have mt : p top.val = Fin.last n := p.apply_symm_apply _
  by_contra! low
  have sa := (start_eq_iff hp hl _ _).mpr ((last_layer_exact hp hl many mt hfirst a).mpr low)
  have sb : start top ≠ start b := fun e => (not_le_of_gt hj)
    ((last_layer_exact hp hl many mt hfirst b).mp ((start_eq_iff hp hl _ _).mp e))
  have ord := start_mono hp hl (show a ≤ b from ij.le)
  rw [← sa] at ord
  have too := (cross_order hp hl (ord.lt_of_ne sb)).2
  rw [mt] at too
  exact (not_lt_of_ge (Fin.le_last _)) too

/-- Whenever the square outputs a high label, the output is exactly the
input translated by the first-card threshold plus one. -/
theorem square_shift
    (many : ∃ x y : High p, ¬SameLayer p x.val y.val)
    {first : High p} (hfirst : ∀ y : High p, first ≤ y)
    {i : Fin (n+1)} (hi : p 0 < p (p i)) :
    (p (p i)).val = i.val+2*first.val.val := by
  classical
  let sq := p.trans p
  have monot {x y : Fin (n+1)} (xy : x < y) (hx : p 0 < p (p x)) (hy : p 0 < p (p y)) :
      p (p x) < p (p y) := (high_preimage_order hp hl hx hy).mp (by simpa using xy)
  have seteq : (Finset.Iio i).image sq = Finset.Ioo (p 0) (p (p i)) := by
    ext y
    constructor
    · intro h
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
      have ji := Finset.mem_Iio.mp hj
      have high := high_preimage_downset hp hl many hfirst ji hi
      exact Finset.mem_Ioo.mpr ⟨high,monot ji high hi⟩
    · intro h
      obtain ⟨lo,up⟩ := Finset.mem_Ioo.mp h
      let j := sq.symm y
      have sj : p (p j) = y := sq.apply_symm_apply _
      have ji : j < i := by
        have a : p 0 < p (p j) := by rwa [sj]
        have b : p (p j) < p (p i) := by rwa [sj]
        simpa using (high_preimage_order hp hl a hi).mpr b
      exact Finset.mem_image.mpr ⟨j,Finset.mem_Iio.mpr ji,sj⟩
  have num := congrArg Finset.card seteq
  rw [Finset.card_image_of_injective _ sq.injective,Fin.card_Iio,Fin.card_Ioo] at num
  have cs := first_card_eq_twice_low_run hp hl many hfirst
  change (p 0).val < (p (p i)).val at hi
  omega

/-- Recover all packets before the last by induction. The previous
packet contains the unique preimage of each card being reconstructed. -/
private theorem packet_prefix
    (many : ∃ x y : High p, ¬SameLayer p x.val y.val)
    {first : High p} (hfirst : ∀ y : High p, first ≤ y)
    (b r : ℕ) (i : Fin (n+1)) (ir : i.val=b*first.val.val+r)
    (hr : r < first.val.val) (hi : i.val<n+1-first.val.val) :
    (p i).val = (b+1)*first.val.val+(first.val.val-1-r) := by
  let s := first.val.val
  change i.val = b*s+r at ir
  change r < s at hr
  change i.val<n+1-s at hi
  change (p i).val=(b+1)*s+(s-1-r)
  induction b generalizing i r with
  | zero =>
    simp only [Nat.zero_mul,zero_add] at ir
    have pre := initial_low_formula hp hfirst i (show i.val < s by omega)
    have c := first_card_eq_twice_low_run hp hl many hfirst
    change (p 0).val+1=2*s at c
    simp only [zero_add,one_mul]
    omega
  | succ b ih =>
    let rev := s-1-r
    have rv : rev < s := by dsimp [rev]; omega
    rw [Nat.succ_mul] at ir
    let previous : Fin (n+1) := ⟨b*s+rev,by omega⟩
    have old := ih rev previous rfl rv (by change b*s+rev < n+1-s; omega)
    rw [Nat.succ_mul] at old
    have preimage : p previous = i := by
      apply Fin.ext
      dsimp [rev] at old
      omega
    have thisHigh := (high_interval_exact hp hl many hfirst i).mpr
      ⟨show s ≤ i.val by omega,hi⟩
    have shift := square_shift hp hl many hfirst (by rw [preimage]; exact thisHigh)
    rw [preimage] at shift
    change (p i).val=b*s+rev+2*s at shift
    rw [Nat.succ_mul,Nat.succ_mul]
    dsimp [rev] at shift
    omega

theorem packet_size_divides
    (many : ∃ x y : High p, ¬SameLayer p x.val y.val)
    {first : High p} (hfirst : ∀ y : High p, first ≤ y) :
    first.val.val ∣ n+1 := by
  let s := first.val.val
  change s ∣ n+1
  have nonzero := preimage_of_first_high hp hl many hfirst
  have spos : 0 < s := by change (p.symm first.val).val < s at nonzero; omega
  have wide := size_bound hp hl many hfirst
  change 3*s < n+1 at wide
  apply Nat.dvd_of_mod_eq_zero
  by_contra! non
  have rem := Nat.mod_lt (n+1) spos
  have eq := Nat.mod_add_div (n+1) s
  cases hq : (n+1)/s with
  | zero => simp only [hq,Nat.mul_zero,Nat.add_zero] at eq; omega
  | succ b =>
    rw [hq,Nat.mul_succ,Nat.mul_comm s b] at eq
    let i : Fin (n+1) := ⟨b*s,by omega⟩
    have val := packet_prefix hp hl many hfirst b 0 i (by simp [i,s]) spos
      (by change b*s < n+1-s; omega)
    change (p i).val=(b+1)*s+(s-1-0) at val
    rw [Nat.succ_mul] at val
    have bound := (p i).isLt
    omega

private theorem final_low_formula
    (many : ∃ x y : High p, ¬SameLayer p x.val y.val)
    {first : High p} (hfirst : ∀ y : High p, first ≤ y)
    (i : Fin (n+1)) (hi : n+1-first.val.val ≤ i.val) :
    (p i).val+i.val = n := by
  have aux (k : ℕ) (x : Fin (n+1)) (hx : n+1-first.val.val ≤ x.val) (endp : x.val+k=n) :
      (p x).val+x.val=n := by
    induction k generalizing x with
    | zero =>
      have e : x = Fin.last n := Fin.ext (by simpa using endp)
      simp [e,hl]
    | succ k ih =>
      let y : Fin (n+1) := ⟨x.val+1,by omega⟩
      have yend : y.val+k=n := by change x.val+1+k=n; omega
      have ytail : n+1-first.val.val ≤ y.val := by change n+1-first.val.val ≤ x.val+1; omega
      have prev := ih y ytail yend
      have low (z : Fin (n+1)) (hz : n+1-first.val.val ≤ z.val) : p z ≤ p 0 := by
        by_contra! high
        exact (not_lt_of_ge hz) (((high_interval_exact hp hl many hfirst z).mp high).2)
      have dec := consecutive_lows hp (i := x) (j := y) rfl (low _ hx) (low _ ytail)
      change (p y).val+(x.val+1)=n at prev
      omega
  exact aux (n-i.val) i hi (by have := i.isLt; omega)

end Layers

/-- Zero-based one-line notation for the equal-packet rotation. -/
def packetCard (N s i : ℕ) : ℕ :=
  if i < N-s then (i/s+1)*s+(s-1-i%s) else N-1-i

namespace Layers

variable {n : ℕ} {p : Equiv.Perm (Fin (n+1))} (hp : Good p) (hl : p (Fin.last n) = 0)
include hp hl

/-- Complete multiple-layer classification, including the divisor and the
lower bound of four on the number of packets. -/
theorem multiple_layer_classification (many : ∃ x y : High p, ¬SameLayer p x.val y.val) :
    ∃ s : ℕ, 0 < s ∧ s ∣ n+1 ∧ 4*s ≤ n+1 ∧
      ∀ i : Fin (n+1), (p i).val = packetCard (n+1) s i.val := by
  classical
  let first := (Finset.univ : Finset (High p)).min' ⟨many.choose,Finset.mem_univ _⟩
  have hf (x : High p) : first ≤ x := Finset.min'_le _ _ (Finset.mem_univ _)
  let s := first.val.val
  have early := preimage_of_first_high hp hl many hf
  have pos : 0 < s := by change (p.symm first.val).val < s at early; omega
  have div : s ∣ n+1 := packet_size_divides hp hl many hf
  have wide := size_bound hp hl many hf
  change 3*s<n+1 at wide
  have four : 4*s ≤ n+1 := by
    obtain ⟨k,e⟩ := div
    rw [e,Nat.mul_comm s k] at wide ⊢
    have k4 : 4 ≤ k := by
      by_contra! small
      exact (not_le_of_gt wide) (Nat.mul_le_mul_right s (show k ≤ 3 by omega))
    exact Nat.mul_le_mul_right _ k4
  refine ⟨s,pos,div,four,?_⟩
  intro i
  unfold packetCard
  split
  · rename_i small
    apply packet_prefix hp hl many hf _ _ i _ (Nat.mod_lt _ pos) small
    exact (Nat.div_add_mod' _ _).symm
  · rename_i tail
    have endv := final_low_formula hp hl many hf i (not_lt.mp tail)
    omega

end Layers


private def singleChoices (N s : ℕ) : Finset ℕ :=
  (Finset.range N).filter fun m =>
    0<s ∧ 0<m ∧ s+m<N ∧ s ≤ N-(s+m) ∧ m ≤ N-(s+m)

private def packetChoices (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter fun q => q ∣ N ∧ 4*q ≤ N

private abbrev Code (N : ℕ) :=
  (Unit ⊕ (Σ s : ↥(Finset.range N), ↥(singleChoices N s.val))) ⊕ ↥(packetChoices N)

private def decoded (N : ℕ) (c : Code N) (i : ℕ) : ℕ :=
  match c with
  | .inl (.inl _) => N-1-i
  | .inl (.inr ⟨s,m⟩) => cardAt s.val m.val (N-(s.val+m.val)) i
  | .inr q => packetCard N q.val i

private theorem code_card (n : ℕ) : Nat.card (Code (n+1)) = componentCount (n+1) := by
  classical
  unfold Code
  rw [Nat.card_sum,Nat.card_sum,Nat.card_sigma]
  simp only [Nat.card_unique, Nat.card_eq_finsetCard]
  rw [Finset.sum_coe_sort (Finset.range (n+1)) (fun s : ℕ => (singleChoices (n+1) s).card)]
  rfl

private theorem codes_exhaust (n : ℕ) (p : HeadDeck n) :
    ∃ c : Code (n+1), ∀ i : Fin (n+1), (p.val i).val = decoded (n+1) c i.val := by
  classical
  obtain ⟨p,hp,hl⟩ := p
  by_cases max : p 0 = Fin.last n
  · have e := (reversal_iff hp.1).mp max
    refine ⟨.inl (.inl ()),?_⟩
    intro i
    simp [e,decoded,Fin.val_rev]
  have ex : ∃ i, p 0 < p i := ⟨p.symm (Fin.last n),by simpa using (Fin.le_last _).lt_of_ne max⟩
  by_cases dec : ∀ i j, i<j → p 0 < p i → p 0 < p j → p j < p i
  · obtain ⟨s,m,t,hs,hm,ht,e,st,mt,form⟩ := one_high_layer_classification hp hl ex dec
    have bs : s ∈ Finset.range (n+1) := Finset.mem_range.mpr (by omega)
    have sc : m ∈ singleChoices (n+1) s := by
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_range.mpr (by omega),hs,hm,by omega,by omega,by omega⟩
    refine ⟨.inl (.inr ⟨⟨s,bs⟩,⟨m,sc⟩⟩),?_⟩
    intro i
    simpa only [decoded,show n+1-(s+m)=t by omega] using form i
  · push Not at dec
    obtain ⟨i,j,ij,hi,hj,nd⟩ := dec
    have many : ∃ x y : High p, ¬SameLayer p x.val y.val := by
      refine ⟨⟨i,hi⟩,⟨j,hj⟩,?_⟩
      rintro (h|h)
      · exact ij.ne (p.injective (le_antisymm nd h.2))
      · exact (not_le_of_gt ij) h.1
    obtain ⟨q,hq,div,bound,form⟩ := Layers.multiple_layer_classification hp hl many
    have mem : q ∈ packetChoices (n+1) := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hq,by omega⟩,div,bound⟩
    exact ⟨.inr ⟨q,mem⟩,form⟩

private theorem packetRotation_formula (k s : ℕ) (hs : 0 < s) (i : Fin ((k+1)*s)) :
    (packetRotation k s i).val = packetCard ((k+1)*s) s i.val := by
  obtain ⟨⟨b,r⟩,rfl⟩ := finProdFinEquiv.surjective i
  rw [packetRotation_apply]
  change (r.rev).val+s*(packetStep k b).val = packetCard ((k+1)*s) s (r.val+s*b.val)
  have div : (r.val+s*b.val)/s = b.val := by
    rw [Nat.add_mul_div_left _ _ hs,Nat.div_eq_of_lt r.isLt,zero_add]
  have modl : (r.val+s*b.val)%s = r.val := by
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt r.isLt]
  have br := b.isLt
  have rr := r.isLt
  unfold packetCard
  rw [div,modl,packetStep_val,Fin.val_rev,Nat.succ_mul,Nat.mul_comm s b.val]
  by_cases bk : b.val < k
  · have bnd := Nat.mul_le_mul_right s bk
    change (b.val+1)*s ≤ k*s at bnd
    rw [Nat.succ_mul] at bnd
    rw [if_pos bk,if_pos (by omega),Nat.succ_mul,Nat.mul_comm s (b.val+1),Nat.succ_mul]
    omega
  · have eq : b.val=k := by omega
    rw [if_neg bk,eq,if_neg (by omega),Nat.mul_zero]
    omega

private def Realized (N : ℕ) (f : ℕ → ℕ) : Prop :=
  ∃ p : Equiv.Perm (Fin N), Good p ∧
    (∀ i : Fin N, i.val+1=N → (p i).val=0) ∧ ∀ i : Fin N, (p i).val=f i.val

private theorem realize_three {N s m t : ℕ} (e : N=s+m+t) (hs : 0<s) (hm : 0<m) (ht : 0<t)
    (st : s≤t) (mt : m≤t) : Realized N (cardAt s m t) := by
  subst N
  refine ⟨threeBlocks s m t,⟨threeBlocks_avoids312 _ _ _,
    (threeBlocks_square_avoids321_iff s m t hs hm ht).mpr ⟨st,mt⟩⟩,?_,fun _ => rfl⟩
  intro i h
  change cardAt s m t i.val=0
  unfold cardAt
  split_ifs <;> omega

private theorem realize_packet {N q : ℕ} (hq : 0<q) (d : q ∣ N) (h4 : 4*q≤N) :
    Realized N (packetCard N q) := by
  obtain ⟨v,e⟩ := d
  rw [Nat.mul_comm] at e
  cases v with
  | zero => simp at e; omega
  | succ k =>
    subst N
    have pos : 0<k := by
      by_contra! hz
      have z : k=0 := by omega
      simp [z] at h4
      omega
    refine ⟨packetRotation k q,packetRotation_good _ _ pos,?_,packetRotation_formula _ _ hq⟩
    intro i hi
    rw [packetRotation_formula _ _ hq]
    unfold packetCard
    split_ifs <;> omega

private theorem codes_realized (n : ℕ) (c : Code (n+1)) :
    ∃ p : HeadDeck n, ∀ i : Fin (n+1), (p.val i).val = decoded (n+1) c i.val := by
  have result : Realized (n+1) (decoded (n+1) c) := by
    rcases c with ((a|⟨s,m⟩)|q)
    · refine ⟨Fin.revPerm,reversal_good _,?_,?_⟩
      · intro i h
        change n+1-(i.val+1)=0
        omega
      · intro i
        change n+1-(i.val+1)=n+1-1-i.val
        omega
    · obtain ⟨_,hs,hm,hsz,st,mt⟩ := Finset.mem_filter.mp m.property
      exact realize_three (by omega) hs hm (by omega) st mt
    · obtain ⟨mq,d,h4⟩ := Finset.mem_filter.mp q.property
      exact realize_packet (Finset.mem_Icc.mp mq).1 d h4
  obtain ⟨v,hv,hl,form⟩ := result
  exact ⟨⟨v,hv,Fin.ext (hl (Fin.last n) rfl)⟩,form⟩

private def familyTag {N : ℕ} (c : Code N) : ℕ :=
  match c with
  | .inl (.inl _) => 0
  | .inl (.inr _) => 1
  | .inr _ => 2

private def firstTag (N a : ℕ) : ℕ :=
  if a=N then 0 else if N<2*a then 1 else 2

private theorem single_first {N s m : ℕ} (h : m ∈ singleChoices N s) :
    cardAt s m (N-(s+m)) 0 + 1 = N-m ∧ N-m<N ∧ N<2*(N-m) := by
  obtain ⟨_,hs,hm,sz,st,mt⟩ := Finset.mem_filter.mp h
  simp only [cardAt,if_pos hs]
  omega

private theorem single_max {N s m i : ℕ} (h : m ∈ singleChoices N s) (hi : i<N) :
    cardAt s m (N-(s+m)) i = N-1 ↔ i=s := by
  obtain ⟨_,hs,hm,sz,st,mt⟩ := Finset.mem_filter.mp h
  unfold cardAt
  split_ifs <;> omega

private theorem packet_first {N q : ℕ} (h : q ∈ packetChoices N) :
    packetCard N q 0+1=2*q ∧ 2*q<N ∧ 4*q≤N := by
  obtain ⟨mem,_,h4⟩ := Finset.mem_filter.mp h
  have hq := (Finset.mem_Icc.mp mem).1
  simp [packetCard,show 0<N-q by omega]
  omega

private theorem tag_decodes (n : ℕ) (c : Code (n+1)) :
    firstTag (n+1) (decoded (n+1) c 0+1) = familyTag c := by
  rcases c with ((⟨⟩|⟨s,m⟩)|q)
  · simp [decoded,firstTag,familyTag]
  · obtain ⟨head,lt,gt⟩ := single_first m.property
    simp only [familyTag,decoded,head,firstTag,if_neg lt.ne,if_pos gt]
  · obtain ⟨head,lt,gt⟩ := packet_first q.property
    simp only [familyTag,decoded,head,firstTag,if_neg lt.ne,if_neg (show ¬n+1<2*(2*q.val) by omega)]

private theorem decoded_injective (n : ℕ) {c d : Code (n+1)}
    (h : ∀ i : Fin (n+1), decoded (n+1) c i.val = decoded (n+1) d i.val) : c=d := by
  have first : decoded (n+1) c 0+1 = decoded (n+1) d 0+1 := congrArg (·+1) (h 0)
  have tag : familyTag c = familyTag d := by
    rw [← tag_decodes n c,← tag_decodes n d,first]
  rcases c with ((⟨⟩|⟨s,m⟩)|q) <;> rcases d with ((⟨⟩|⟨t,b⟩)|v)
  all_goals try rfl
  all_goals try (simp only [familyTag] at tag; omega)
  · have hs : s.val < n+1 := Finset.mem_range.mp s.property
    have hm : m.val < n+1 := Finset.mem_range.mp (Finset.mem_filter.mp m.property).1
    have hb : b.val < n+1 := Finset.mem_range.mp (Finset.mem_filter.mp b.property).1
    simp only [decoded,(single_first m.property).1,(single_first b.property).1] at first
    have equalm : m.val = b.val := by omega
    have maxv := h (⟨s.val,hs⟩ : Fin (n+1))
    change cardAt s.val m.val (n+1-(s.val+m.val)) s.val =
      cardAt t.val b.val (n+1-(t.val+b.val)) s.val at maxv
    have st : s=t := Subtype.ext ((single_max b.property hs).mp
      (maxv.symm.trans ((single_max m.property hs).mpr rfl)))
    subst t
    have eq : m=b := Subtype.ext equalm
    subst b
    rfl
  · simp only [decoded,(packet_first q.property).1,(packet_first v.property).1] at first
    have eq : q=v := Subtype.ext (by omega)
    subst v
    rfl

/-- Exact cardinality of the three disjoint terminal-minimum families. -/
theorem component_count_correct (n : ℕ) : Nat.card (HeadDeck n) = componentCount (n+1) := by
  classical
  choose realize out using codes_realized n
  have bij : Function.Bijective realize := by
    constructor
    · intro c d eq
      apply decoded_injective n
      intro i
      exact ((out c i).symm.trans (congrArg (fun z : HeadDeck n => (z.val i).val) eq)).trans (out d i)
    · intro p
      obtain ⟨c,form⟩ := codes_exhaust n p
      refine ⟨c,Subtype.ext (Equiv.ext (fun i => Fin.ext ((out c i).trans (form i).symm)))⟩
  exact (Nat.card_congr (Equiv.ofBijective _ bij).symm).trans (code_card n)

/-- The unrestricted Archer–Geary enumeration at every deck size. -/
theorem unrestricted_enumeration : UnrestrictedEnumeration :=
  unrestrictedEnumeration_of_component_counts component_count_correct


end SquareAvoids321

theorem OMA.solution : type_of% @OMA.S_archer_geary_unrestricted_square_321.main := by
  exact SquareAvoids321.unrestricted_enumeration
