import OMAStatements.S_archer_geary_unrestricted_square_231
import Mathlib.Data.Fintype.Perm
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic

/-!
# Item 11. Counting 312-avoiders whose squares avoid 231
The classical pattern predicates allow arbitrary increasing indices. The
minimum-position direct-sum bijection is shared with the companion
square-321 proof, specialized here to the different square pattern.
-/
namespace SquareAvoids231
open OMA.S_archer_geary_unrestricted_square_231





/-- Series coefficients for the endpoint-equality class. The singleton contributes
one, and deleting its invariant three-cycle from larger members gives an
empty core, two markings of an equal-endpoint core, one marking of the
even off-diagonal core, or the marked identity of size two. -/
def diagonalCount : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 0
  | m+3 => (if m=0 then 1 else 0) + 2*diagonalCount m +
      (if 0<m ∧ m%2=0 then 1 else 0) + (if m=2 then 1 else 0)

def componentCount (n : ℕ) : ℕ := n/2 + diagonalCount n

/-- Convolution for an ordered sum of nonempty components. -/
def predictedCount : ℕ → ℕ
  | 0 => 1
  | n + 1 => (Finset.range (n + 1)).sum fun i =>
      componentCount (i + 1) * predictedCount (n - i)
termination_by n => n
decreasing_by omega

/-- Full manuscript target for permutations without a decreasing-subsequence bound. -/
def UnrestrictedEnumeration : Prop :=
  ∀ n : ℕ, Nat.card {p : Equiv.Perm (Fin n) //
    Avoids312 p ∧ Avoids231 (fun i => p (p i))} = predictedCount n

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
  Avoids312 p ∧ Avoids231 (fun i => p (p i))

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
  simp only [Good, Avoids312, Avoids231, Fin.forall_fin_add, directSum_left,
    directSum_right, castAdd_lt, Fin.natAdd_lt_natAdd_iff,
    left_lt_right, not_lt_of_ge (le_of_lt (left_lt_right _ _))]
  aesop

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



private theorem index_antislope {n : ℕ} {f : Fin (n+1) → Fin (n+1)}
    (inj : Function.Injective f) (hp : Avoids231 f)
    {z i j : Fin (n+1)} (hz : f z = 0) (ij : i < j) (jz : j ≤ z) :
    f j < f i := by
  by_contra! h
  have inc := h.lt_of_ne (fun e => ij.ne (inj e))
  rcases jz.lt_or_eq with jz|rfl
  · have iz : f z < f i := lt_of_le_of_ne (hz ▸ Fin.zero_le _) (fun e => (ij.trans jz).ne (inj e.symm))
    exact hp i j z ij jz ⟨iz,inc⟩
  · rw [hz] at inc
    exact (not_lt_of_ge (Fin.zero_le _)) inc

private theorem high_antislope {n : ℕ} {f : Fin (n+1) → Fin (n+1)}
    (inj : Function.Injective f) (hp : Avoids231 f)
    {i j : Fin (n+1)} (ij : i < j) (hi : f (Fin.last n) < f i) : f j < f i := by
  by_contra! h
  have inc := h.lt_of_ne (fun e => ij.ne (inj e))
  have jl : j < Fin.last n := (Fin.le_last _).lt_of_ne (by
    rintro rfl
    exact (not_lt_of_ge hi.le) inc)
  exact hp i j _ ij jl ⟨hi,inc⟩

private theorem suffix_antislope {n : ℕ} {p : Equiv.Perm (Fin (n+1))}
    (ha : Avoids312 p) {d i j : Fin (n+1)} (hd : p d=Fin.last n)
    (di : d ≤ i) (ij : i < j) : p j < p i := by
  by_contra! h
  have inc := h.lt_of_ne (fun e => ij.ne (p.injective e))
  have jm : p j < Fin.last n := (Fin.le_last _).lt_of_ne (fun e =>
    (di.trans_lt ij).ne (p.injective (hd.trans e.symm)))
  rcases di.lt_or_eq with di|rfl
  · exact ha d i j di ij ⟨inc,hd ▸ jm⟩
  · rw [hd] at inc
    exact (not_lt_of_ge (Fin.le_last _)) inc

private theorem off_head_grows {n : ℕ} {p : Equiv.Perm (Fin (n+1))}
    (hp : Good p) (hl : p (Fin.last n)=0) {d : Fin (n+1)} (hd : p d=Fin.last n)
    (off : p 0≠d) :
    p (p 0) ≤ p 0 ∧ (∀ i j : Fin (n+1), i<j → j≤d → p i<p j) ∧ d<p 0 := by
  let f := p.trans p
  have fi : Function.Injective f := f.injective
  have endv : f (Fin.last n)=p 0 := by change p (p _) = _; rw [hl]
  have zd : f d=0 := by change p (p _) = _; rw [hd,hl]
  have low : p (p 0) ≤ p 0 := by
    by_contra! high
    have fmax : f 0 ≠ Fin.last n := fun e => off (p.injective (e.trans hd.symm))
    let k := f.symm (Fin.last n)
    have kv : f k= Fin.last n := f.apply_symm_apply _
    have kpos : 0<k := (Fin.zero_le _).lt_of_ne (fun e => fmax (e ▸ kv))
    have inc := high_antislope fi hp.2 kpos (endv ▸ high : f (Fin.last n)<f 0)
    rw [kv] at inc
    exact (not_lt_of_ge (Fin.le_last _)) inc
  have plow (i : Fin (n+1)) (id : i≤d) : f i ≤ p 0 := by
    rcases (Fin.zero_le i).lt_or_eq with pos|eq
    · exact (index_antislope fi hp.2 zd pos id).le.trans low
    · rw [← eq]
      exact low
  have pi (i j : Fin (n+1)) (ij : i<j) (jd : j≤d) : p i<p j := by
    by_contra! rev
    have ji := rev.lt_of_ne (fun e => ij.ne (p.injective e.symm))
    have h := low_values_decrease hp.1 ji (plow i (ij.le.trans jd))
    exact (not_lt_of_ge (index_antislope fi hp.2 zd ij jd).le) h
  refine ⟨low,pi,?_⟩
  by_contra! h
  have ap : 0<p 0 := (Fin.zero_le _).lt_of_ne (by
    intro neq
    have zeroLast : (0 : Fin (n+1))=Fin.last n := p.injective (neq.symm.trans hl.symm)
    have d0 := le_antisymm ((Fin.le_last d).trans zeroLast.ge) (Fin.zero_le d)
    exact off (neq.symm.trans d0.symm))
  exact (not_lt_of_ge low) (pi 0 (p 0) ap h)


variable {n : ℕ} {p : Equiv.Perm (Fin (n+1))} {d : Fin (n+1)}

private theorem off_low_location (hp : Good p) (hl : p (Fin.last n)=0)
    (hd : p d=Fin.last n) (off : p 0≠d) {x : Fin (n+1)} (low : x < p 0) :
    (p.symm x).val+x.val=n := by
  classical
  obtain ⟨_,inc,_⟩ := off_head_grows hp hl hd off
  let t := p.symm x
  have eq : p t=x := p.apply_symm_apply _
  have dt : d<t := by
    by_contra! td
    rcases (Fin.zero_le t).lt_or_eq with pos|z
    · exact (not_lt_of_ge low.le) (eq ▸ inc 0 t pos td)
    · have := z ▸ eq
      exact (ne_of_lt low) ((congrArg p z).trans eq).symm
  have seteq : (Finset.Ioi t).image p = Finset.Iio x := by
    ext y
    constructor
    · rintro hy
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_Iio.mpr (eq ▸ suffix_antislope hp.1 hd dt.le (Finset.mem_Ioi.mp hj))
    · intro h
      have yl := Finset.mem_Iio.mp h
      have ty : t<p.symm y := by
        by_contra! yt
        have ne : p.symm y ≠ t := fun e => yl.ne (by simpa [t] using congrArg p e)
        have wrong := low_values_decrease hp.1 (yt.lt_of_ne ne) (eq ▸ low.le : p t ≤ p 0)
        have yx : x<y := by simpa only [eq,p.apply_symm_apply] using wrong
        exact (not_lt_of_ge yl.le) yx
      exact Finset.mem_image.mpr ⟨p.symm y,Finset.mem_Ioi.mpr ty,p.apply_symm_apply _⟩
  have count := congrArg Finset.card seteq
  rw [Finset.card_image_of_injective _ p.injective,Fin.card_Ioi,Fin.card_Iio] at count
  change n+1-1-(p.symm x).val = x.val at count
  have := (p.symm x).isLt
  omega

private theorem off_endpoints (hp : Good p) (hl : p (Fin.last n)=0)
    (hd : p d=Fin.last n) (off : p 0≠d) : (p 0).val+d.val=n := by
  classical
  obtain ⟨_,inc,da⟩ := off_head_grows hp hl hd off
  let v := p.symm d
  let sq := p.trans p
  have vloc := off_low_location hp hl hd off da
  change v.val+d.val=n at vloc
  have vmax : sq v = Fin.last n := by simp [sq,v,hd]
  have sqLast : sq (Fin.last n)=p 0 := by simp [sq,hl]
  have tail (i : Fin (n+1)) : p 0 < sq i ↔ v ≤ i ∧ i<Fin.last n := by
    constructor
    · intro h
      have vi : v ≤ i := by
        by_contra! iv
        have wrong := high_antislope sq.injective hp.2 iv (by rwa [sqLast])
        rw [vmax] at wrong
        exact (not_lt_of_ge (Fin.le_last _)) wrong
      exact ⟨vi,(Fin.le_last i).lt_of_ne (fun e => by rw [e,sqLast] at h; exact h.false)⟩
    · rintro ⟨vi,il⟩
      let x : Fin (n+1) := ⟨n-i.val,by omega⟩
      have xle : x ≤ d := by
        change n-i.val ≤ d.val
        change v.val ≤ i.val at vi
        omega
      have loc := off_low_location hp hl hd off (xle.trans_lt da)
      have loc' : p.symm x = i := Fin.ext (by
        change (p.symm x).val+(n-i.val)=n at loc
        have := i.isLt
        omega)
      have xv : p i=x := by simpa using congrArg p loc'.symm
      have xp : 0<x := by change 0<n-i.val; change i.val<n at il; omega
      change p 0 < p (p i)
      rw [xv]
      exact inc 0 x xp xle
  have seteq : (Finset.Ico v (Fin.last n)).image sq = Finset.Ioi (p 0) := by
    ext y
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_Ioi.mpr ((tail i).mpr (Finset.mem_Ico.mp hi))
    · intro h
      have hy : p 0<sq (sq.symm y) := by simpa using Finset.mem_Ioi.mp h
      exact Finset.mem_image.mpr ⟨sq.symm y,Finset.mem_Ico.mpr ((tail _).mp hy),sq.apply_symm_apply _⟩
  have count := congrArg Finset.card seteq
  rw [Finset.card_image_of_injective _ sq.injective,Fin.card_Ico,Fin.card_Ioi] at count
  change n-v.val=n+1-1-(p 0).val at count
  have := (p 0).isLt
  omega

private theorem inc_span {f : Fin (n+1) → Fin (n+1)} (h : ∀ i j, i<j → j≤d → f i<f j)
    (i j : Fin (n+1)) (ij : i≤j) (jd : j≤d) : (f i).val+(j.val-i.val) ≤ (f j).val := by
  have aux (k : ℕ) (x : Fin (n+1)) (eq : i.val+k=x.val) (upper : x≤d) :
      (f i).val+k ≤ (f x).val := by
    induction k generalizing x with
    | zero =>
      have ix : i=x := Fin.ext (by simpa using eq)
      simp [ix]
    | succ k ih =>
      let prev : Fin (n+1) := ⟨i.val+k,by have := x.isLt; omega⟩
      have px : prev<x := by change i.val+k<x.val; omega
      have bound := ih prev rfl (px.le.trans upper)
      have fx := h _ _ px upper
      change (f prev).val < (f x).val at fx
      omega
  exact aux (j.val-i.val) j (by change i.val ≤ j.val at ij; omega) jd

def offCard (n d i : ℕ) : ℕ := if i ≤ d then n-d+i else n-i

theorem off_diagonal_classification (hp : Good p) (hl : p (Fin.last n)=0)
    (hd : p d=Fin.last n) (off : p 0≠d) :
    2*d.val<n ∧ ∀ i : Fin (n+1), (p i).val=offCard n d.val i.val := by
  obtain ⟨_,inc,da⟩ := off_head_grows hp hl hd off
  have num := off_endpoints hp hl hd off
  change d.val < (p 0).val at da
  refine ⟨by omega,?_⟩
  intro i
  unfold offCard
  split
  · rename_i id
    have upper := inc_span inc i d id le_rfl
    have lower := inc_span inc 0 i (Fin.zero_le _) id
    rw [hd,Fin.val_last] at upper
    simp only [Fin.val_zero,Nat.sub_zero] at lower
    omega
  · rename_i di
    let x : Fin (n+1) := ⟨n-i.val,by omega⟩
    have low : x<p 0 := by change n-i.val<(p 0).val; omega
    have loc := off_low_location hp hl hd off low
    have eq : p.symm x=i := Fin.ext (by
      change (p.symm x).val+(n-i.val)=n at loc
      have := i.isLt
      omega)
    exact congrArg Fin.val (show p i=x by simpa using congrArg p eq.symm)


def offPerm (n d : ℕ) (hd : 2*d<n) : Equiv.Perm (Fin (n+1)) where
  toFun i := ⟨offCard n d i.val,by have := i.isLt; unfold offCard; split <;> omega⟩
  invFun i := ⟨if i.val<n-d then n-i.val else i.val-(n-d),by have := i.isLt; split <;> omega⟩
  left_inv i := by
    apply Fin.ext
    dsimp only
    have := i.isLt
    unfold offCard
    split_ifs <;> omega
  right_inv i := by
    apply Fin.ext
    dsimp only
    have := i.isLt
    unfold offCard
    split_ifs <;> omega

theorem offPerm_good (n d : ℕ) (hd : 2*d<n) : Good (offPerm n d hd) := by
  constructor
  · intro i j k ij jk
    change i.val<j.val at ij
    change j.val<k.val at jk
    change ¬(offCard n d j.val < offCard n d k.val ∧ offCard n d k.val < offCard n d i.val)
    have := k.isLt
    unfold offCard
    split_ifs <;> omega
  · intro i j k ij jk
    change i.val<j.val at ij
    change j.val<k.val at jk
    change ¬(offCard n d (offCard n d k.val) < offCard n d (offCard n d i.val) ∧
      offCard n d (offCard n d i.val) < offCard n d (offCard n d j.val))
    have := k.isLt
    unfold offCard
    split_ifs <;> omega

abbrev OffHead (n : ℕ) := {p : HeadDeck n // p.val 0 ≠ p.val.symm (Fin.last n)}
abbrev DiagHead (n : ℕ) := {p : HeadDeck n // p.val 0 = p.val.symm (Fin.last n)}

private def offWord (n : ℕ) (d : Fin ((n+1)/2)) : OffHead n := by
  have h : 2*d.val<n := by have := d.isLt; omega
  let p := offPerm n d.val h
  have last : p (Fin.last n)=0 := by
    apply Fin.ext
    change offCard n d.val n=0
    unfold offCard
    split <;> omega
  have diff : p 0 ≠ p.symm (Fin.last n) := by
    intro e
    have v := congrArg Fin.val e
    change offCard n d.val 0 = (if n<n-d.val then n-n else n-(n-d.val)) at v
    unfold offCard at v
    split_ifs at v <;> omega
  exact ⟨⟨p,offPerm_good _ _ h,last⟩,diff⟩

theorem card_offHead (n : ℕ) : Nat.card (OffHead n) = (n+1)/2 := by
  have recover (d : Fin ((n+1)/2)) :
      ((offWord n d).val.val.symm (Fin.last n)).val=d.val := by
    change (if n<n-d.val then n-n else n-(n-d.val))=d.val
    have := d.isLt
    split <;> omega
  have bij : Function.Bijective (offWord n) := by
    constructor
    · intro a b e
      apply Fin.ext
      simpa only [recover] using congrArg (fun v : OffHead n => (v.val.val.symm (Fin.last n)).val) e
    · rintro ⟨⟨p,hp,hl⟩,off⟩
      obtain ⟨lim,form⟩ := off_diagonal_classification hp hl (p.apply_symm_apply _) off
      let d : Fin ((n+1)/2) := ⟨(p.symm (Fin.last n)).val,by omega⟩
      refine ⟨d,Subtype.ext (Subtype.ext (Equiv.ext (fun i => Fin.ext (form i).symm)))⟩
  rw [Nat.card_congr (Equiv.ofBijective _ bij).symm,Nat.card_fin]


inductive Slot (m : ℕ) where
  | old (i : Fin m)
  | first
  | mid
  | last
  deriving DecidableEq

private def oldAt {m : ℕ} (cut : Fin (m+1)) (i : Fin m) : Fin (m+3) :=
  ⟨if i.val<cut.val then i.val+1 else i.val+2,by have := i.isLt; split <;> omega⟩

private def middle {m : ℕ} (cut : Fin (m+1)) : Fin (m+3) :=
  ⟨cut.val+1,by have := cut.isLt; omega⟩

private def place {m : ℕ} (cut : Fin (m+1)) : Slot m → Fin (m+3)
  | .old i => oldAt cut i
  | .first => 0
  | .mid => middle cut
  | .last => Fin.last (m+2)

private theorem old_lt {m : ℕ} (c : Fin (m+1)) (i j : Fin m) :
    oldAt c i<oldAt c j ↔ i<j := by
  change (if i.val<c.val then i.val+1 else i.val+2) <
    (if j.val<c.val then j.val+1 else j.val+2) ↔ i.val<j.val
  split_ifs <;> omega

private theorem place_bijective {m : ℕ} (cut : Fin (m+1)) :
    Function.Bijective (place cut) := by
  constructor
  · intro x y e
    have v := congrArg Fin.val e
    rcases x with i|_|_|_ <;> rcases y with j|_|_|_ <;> try rfl
    all_goals simp only [place,oldAt,middle,Fin.val_zero,Fin.val_last] at v
    all_goals try (apply congrArg Slot.old; apply Fin.ext; split_ifs at v <;> omega)
    all_goals have hc := cut.isLt
    all_goals try have hi := i.isLt
    all_goals try have hj := j.isLt
    all_goals (try split_ifs at v) <;> omega
  · intro x
    have hx := x.isLt
    have hc := cut.isLt
    by_cases a : x.val=0
    · exact ⟨.first,Fin.ext a.symm⟩
    by_cases b : x.val=cut.val+1
    · exact ⟨.mid,Fin.ext b.symm⟩
    by_cases z : x.val=m+2
    · exact ⟨.last,Fin.ext z.symm⟩
    by_cases side : x.val<cut.val+1
    · refine ⟨.old ⟨x.val-1,by omega⟩,Fin.ext ?_⟩
      change (if x.val-1<cut.val then x.val-1+1 else x.val-1+2)=x.val
      split <;> omega
    · refine ⟨.old ⟨x.val-2,by omega⟩,Fin.ext ?_⟩
      change (if x.val-2<cut.val then x.val-2+1 else x.val-2+2)=x.val
      split <;> omega

private noncomputable def placements {m : ℕ} (cut : Fin (m+1)) : Slot m ≃ Fin (m+3) :=
  Equiv.ofBijective _ (place_bijective cut)

private def restoreSlots {m : ℕ} (p : Equiv.Perm (Fin m)) : Equiv.Perm (Slot m) where
  toFun
    | .old i => .old (p i)
    | .first => .mid
    | .mid => .last
    | .last => .first
  invFun
    | .old i => .old (p.symm i)
    | .first => .last
    | .mid => .first
    | .last => .mid
  left_inv x := by cases x <;> simp
  right_inv x := by cases x <;> simp

noncomputable def restore {m : ℕ} (cut : Fin (m+1)) (p : Equiv.Perm (Fin m)) :
    Equiv.Perm (Fin (m+3)) := (placements cut).permCongr (restoreSlots p)

private theorem restore_on {m : ℕ} (c : Fin (m+1)) (p : Equiv.Perm (Fin m)) (x : Slot m) :
    restore c p (place c x)=place c (restoreSlots p x) := by
  change (placements c).permCongr (restoreSlots p) (placements c x) = placements c (restoreSlots p x)
  simp [Equiv.permCongr]

private theorem lift_forall {m : ℕ} (c : Fin (m+1)) (P : Fin (m+3) → Prop) :
    (∀ x, P x) ↔ (∀ i, P (oldAt c i)) ∧ P 0 ∧ P (middle c) ∧ P (Fin.last (m+2)) := by
  constructor
  · intro h
    exact ⟨fun _ => h _, h _, h _, h _⟩
  · rintro ⟨o,f,z,t⟩ x
    obtain ⟨i,rfl⟩ := (place_bijective c).2 x
    cases i <;> first | exact o _ | exact f | exact z | exact t

private theorem restore_old {m : ℕ} (c : Fin (m+1)) (p : Equiv.Perm (Fin m)) (i : Fin m) :
    restore c p (oldAt c i)=oldAt c (p i) := restore_on c p (.old i)
private theorem restore_first {m : ℕ} (c : Fin (m+1)) (p : Equiv.Perm (Fin m)) :
    restore c p 0=middle c := restore_on c p .first
private theorem restore_middle {m : ℕ} (c : Fin (m+1)) (p : Equiv.Perm (Fin m)) :
    restore c p (middle c)=Fin.last (m+2) := restore_on c p .mid
private theorem restore_last {m : ℕ} (c : Fin (m+1)) (p : Equiv.Perm (Fin m)) :
    restore c p (Fin.last (m+2))=0 := restore_on c p .last

private theorem old_first {m : ℕ} (c : Fin (m+1)) (i : Fin m) : 0<oldAt c i := by
  change 0 < (if i.val<c.val then i.val+1 else i.val+2)
  split <;> omega
private theorem old_last {m : ℕ} (c : Fin (m+1)) (i : Fin m) : oldAt c i < Fin.last (m+2) := by
  change (if i.val<c.val then i.val+1 else i.val+2) < m+2
  have := i.isLt
  split <;> omega
private theorem mid_first {m : ℕ} (c : Fin (m+1)) : 0<middle c := by
  change 0<c.val+1; omega
private theorem mid_last {m : ℕ} (c : Fin (m+1)) : middle c < Fin.last (m+2) := by
  change c.val+1<m+2; have := c.isLt; omega
private theorem old_middle {m : ℕ} (c : Fin (m+1)) (i : Fin m) :
    oldAt c i<middle c ↔ i.val<c.val := by
  change (if i.val<c.val then i.val+1 else i.val+2) < c.val+1 ↔ _
  split <;> omega
private theorem middle_old {m : ℕ} (c : Fin (m+1)) (i : Fin m) :
    middle c<oldAt c i ↔ c.val≤ i.val := by
  change c.val+1 < (if i.val<c.val then i.val+1 else i.val+2) ↔ _
  split <;> omega

def Conditions {m : ℕ} (p : Equiv.Perm (Fin m)) (c : Fin (m+1)) : Prop :=
  (∀ i j, i<j → p i<p j → ¬(p j).val<c.val) ∧
  (∀ i j, i<j → c.val≤ i.val → ¬p i<p j) ∧
  (∀ i j, i<j → j.val<c.val → ¬p (p i)<p (p j)) ∧
  (∀ i j, i<j → p (p i)<p (p j) → ¬c.val≤ (p (p i)).val)

private theorem restore_necessary {m : ℕ} (c : Fin (m+1)) (p : Equiv.Perm (Fin m))
    (h : Good (restore c p)) : Good p ∧ Conditions p c := by
  refine ⟨⟨?_,?_⟩,?_,?_,?_,?_⟩
  · intro i j k ij jk pat
    apply h.1 (oldAt c i) (oldAt c j) (oldAt c k)
      ((old_lt _ _ _).mpr ij) ((old_lt _ _ _).mpr jk)
    simpa only [restore_old,old_lt] using pat
  · intro i j k ij jk pat
    apply h.2 (oldAt c i) (oldAt c j) (oldAt c k)
      ((old_lt _ _ _).mpr ij) ((old_lt _ _ _).mpr jk)
    simpa only [restore_old,old_lt] using pat
  · intro i j ij asc lo
    apply h.1 0 (oldAt c i) (oldAt c j) (old_first _ _) ((old_lt _ _ _).mpr ij)
    simpa only [restore_first,restore_old,old_lt,old_middle] using And.intro asc lo
  · intro i j ij right asc
    apply h.1 (middle c) (oldAt c i) (oldAt c j)
      ((middle_old _ _).mpr right) ((old_lt _ _ _).mpr ij)
    simpa only [restore_middle,restore_old,old_lt,old_last] using And.intro asc (old_last c (p j))
  · intro i j ij left asc
    apply h.2 (oldAt c i) (oldAt c j) (middle c)
      ((old_lt _ _ _).mpr ij) ((old_middle _ _).mpr left)
    simpa only [restore_middle,restore_last,restore_old,old_lt,old_first] using
      And.intro (old_first c (p (p i))) asc
  · intro i j ij asc high
    apply h.2 (oldAt c i) (oldAt c j) (Fin.last (m+2))
      ((old_lt _ _ _).mpr ij) (old_last _ _)
    simpa only [restore_last,restore_first,restore_old,old_lt,middle_old] using And.intro high asc

set_option maxHeartbeats 700000 in
theorem restore_good_iff {m : ℕ} (c : Fin (m+1)) (p : Equiv.Perm (Fin m)) :
    Good (restore c p) ↔ Good p ∧ Conditions p c := by
  refine ⟨restore_necessary _ _,?_⟩
  rintro ⟨⟨a,b⟩,low,suf,pre,high⟩
  have pos : (0 : Fin (m+3)) < Fin.last (m+2) := by change 0<m+2; omega
  have high' (i j : Fin m) (ij : i<j) (hc : c.val ≤ (p (p i)).val) :
      ¬p (p i)<p (p j) := fun asc => high i j ij asc hc
  constructor <;> intro x y z <;>
    obtain ⟨x,rfl⟩ := (place_bijective c).2 x <;>
    obtain ⟨y,rfl⟩ := (place_bijective c).2 y <;>
    obtain ⟨z,rfl⟩ := (place_bijective c).2 z <;>
    cases x <;> cases y <;> cases z <;>
    simp only [place, restore_old,restore_first,restore_middle,restore_last, old_lt,old_first,old_last,
      mid_first,mid_last,old_middle,middle_old,Fin.not_lt_zero,not_lt_of_ge (Fin.le_last _),
      lt_irrefl,pos,true_and,and_true,false_and,and_false,not_false_eq_true,
      false_implies,true_implies,implies_true] <;>
    first | solve | apply a | apply b | apply suf | apply pre | apply high' | aesop


/-- For a terminal-minimum core, both one-based endpoints must be c or
c+1. In zero-based coordinates the possible cuts are u,u+1 and d,d+1. -/
theorem conditions_iff_endpoints (hp : Good p) (hl : p (Fin.last n)=0)
    (hd : p d=Fin.last n) (c : Fin (n+2)) :
    Conditions p c ↔
      (p 0).val ≤ c.val ∧ c.val ≤ (p 0).val+1 ∧ d.val ≤ c.val ∧ c.val ≤ d.val+1 := by
  let sq := p.trans p
  have last : sq (Fin.last n)=p 0 := by simp [sq,hl]
  have zero : sq d=0 := by simp [sq,hd,hl]
  constructor
  · rintro ⟨lo,suf,pre,high⟩
    refine ⟨?_,?_,?_,?_⟩
    · by_contra! bad
      let t : Fin (n+1) := ⟨c.val,by have := (p 0).isLt; omega⟩
      let j := sq.symm t
      have val : sq j=t := sq.apply_symm_apply _
      have bound : sq j < sq (Fin.last n) := by rw [val,last]; exact bad
      have jl := (Fin.le_last j).lt_of_ne (fun e => bound.ne (congrArg sq e))
      exact high j (Fin.last n) jl bound (by change c.val≤ (sq j).val; rw [val])
    · by_contra! bad
      let t : Fin (n+1) := ⟨(p 0).val+1,by have := c.isLt; omega⟩
      let j := p.symm t
      have val : p j=t := p.apply_symm_apply _
      have asc : p 0<p j := by rw [val]; change _<_+1; omega
      have pos := (Fin.zero_le j).lt_of_ne (fun e => asc.ne (congrArg p e))
      exact lo 0 j pos asc (by rw [val]; exact bad)
    · by_contra! bad
      let i : Fin (n+1) := ⟨c.val,by have := d.isLt; omega⟩
      have id : i<d := bad
      have asc : p i<p d := by
        rw [hd]
        exact (Fin.le_last _).lt_of_ne (fun e => id.ne (p.injective (e.trans hd.symm)))
      exact suf i d id le_rfl asc
    · by_contra! bad
      let j : Fin (n+1) := ⟨d.val+1,by have := c.isLt; omega⟩
      have dj : d<j := by change d.val<d.val+1; omega
      have asc : sq d<sq j := by
        rw [zero]
        exact (Fin.zero_le _).lt_of_ne (fun e => dj.ne (sq.injective (zero.trans e)))
      exact pre d j dj bad asc
  · rintro ⟨al,au,dl,du⟩
    refine ⟨?_,?_,?_,?_⟩
    · intro i j ij asc small
      have low : p j ≤ p 0 := by change (p j).val ≤ (p 0).val; omega
      exact (not_lt_of_ge (low_values_decrease hp.1 ij low).le) asc
    · intro i j ij right
      have di : d≤ i := by change d.val≤ i.val; omega
      exact not_lt_of_ge (suffix_antislope hp.1 hd di ij).le
    · intro i j ij left
      have jd : j≤d := by change j.val≤d.val; omega
      exact not_lt_of_ge (index_antislope sq.injective hp.2 zero ij jd).le
    · intro i j ij asc hc
      have weak : sq (Fin.last n) ≤ sq i := by rw [last]; exact al.trans hc
      have strict := weak.lt_of_ne (fun e => ((ij.trans_le (Fin.le_last j)).ne)
        (sq.injective e.symm))
      exact (not_lt_of_ge (high_antislope sq.injective hp.2 ij strict).le) asc

private theorem marked_at_cut (m : ℕ) {p : Equiv.Perm (Fin (m+1))} {b : Fin (m+1)}
    (cut : IsCut p b) (proper : b<Fin.last m) {c : Fin (m+2)} (h : Conditions p c) :
    c.val=b.val+1 ∧ m=1 ∧ p=1 := by
  obtain ⟨lo,suf,pre,high⟩ := h
  let right : Fin (m+1) := ⟨b.val+1,by change b.val<m at proper; omega⟩
  have br : b<right := by change b.val<b.val+1; omega
  have pv (i j : Fin (m+1)) (il : i≤b) (rj : b<j) : p i<p j :=
    lt_of_le_of_lt ((cut i).mpr il) (lt_of_not_ge (fun h => (not_le_of_gt rj) ((cut j).mp h)))
  have eq : c.val=b.val+1 := by
    apply le_antisymm
    · apply le_of_not_gt
      intro fail
      let i := p.symm 0
      let j := p.symm right
      have li := (cut i).mp (by change p (p.symm 0) ≤ b; simp)
      have rj : b<j := lt_of_not_ge (fun le => (not_le_of_gt br)
        (by simpa [j] using (cut j).mpr le))
      have asc : p i<p j := by simp [i,j]; exact (Fin.zero_le b).trans_lt br
      exact lo i j (li.trans_lt rj) asc (by simp only [j,p.apply_symm_apply]; exact fail)
    · apply le_of_not_gt
      intro fail
      exact suf b right br (by omega) (pv _ _ le_rfl br)
  have leftdec (i j : Fin (m+1)) (ij : i<j) (jb : j≤b) : p j<p i := by
    have small := (cut j).mpr jb
    have cond : (p j).val<c.val := by change (p j).val≤b.val at small; omega
    exact lt_of_le_of_ne (le_of_not_gt (fun asc => lo i j ij asc cond))
      (fun e => ij.ne (p.injective e.symm))
  have rightdec (i j : Fin (m+1)) (ij : i<j) (bi : b < i) : p j<p i :=
    lt_of_le_of_ne (le_of_not_gt (suf i j ij (by change b.val < i.val at bi; omega)))
      (fun e => ij.ne (p.injective e.symm))
  have firstpart : b=0 := by
    by_contra! bad
    have z : 0<b := (Fin.zero_le b).lt_of_ne (Ne.symm bad)
    have desc := leftdec 0 b z le_rfl
    have asc := leftdec (p b) (p 0) desc ((cut 0).mpr (Fin.zero_le _))
    exact pre 0 b z (by omega) asc
  have endpart : right=Fin.last m := by
    by_contra! bad
    have last := (Fin.le_last right).lt_of_ne bad
    have desc := rightdec right _ last br
    have highsite : b<p (Fin.last m) := lt_of_not_ge (fun le => (not_le_of_gt proper) ((cut _).mp le))
    have asc := rightdec (p (Fin.last m)) (p right) desc highsite
    have p2r : b<p (p right) := lt_of_not_ge (fun le => (not_le_of_gt br) ((cut _).mp ((cut _).mp le)))
    exact high right _ last asc (by change b.val<(p (p right)).val at p2r; omega)
  have b0 : b.val=0 := congrArg Fin.val firstpart
  have m1 : m=1 := by
    have e := congrArg Fin.val endpart
    change b.val+1=m at e
    omega
  refine ⟨eq,m1,?_⟩
  subst m
  apply Equiv.ext
  intro i
  have ci := cut i
  have iv := i.isLt
  have pi := (p i).isLt
  apply Fin.ext
  change (p i).val=i.val
  change (p i).val≤b.val ↔ i.val≤b.val at ci
  omega


private theorem recover_slots {m : ℕ} (q : Equiv.Perm (Slot m))
    (hf : q .first=.mid) (hc : q .mid=.last) (ht : q .last=.first) :
    ∃ p : Equiv.Perm (Fin m), restoreSlots p=q := by
  classical
  have existsOld (i : Fin m) : ∃ j : Fin m, q (.old i)=.old j := by
    cases e : q (.old i) with
    | old j => exact ⟨j,rfl⟩
    | first => exact False.elim (by have z := q.injective (e.trans ht.symm); cases z)
    | mid => exact False.elim (by have z := q.injective (e.trans hf.symm); cases z)
    | last => exact False.elim (by have z := q.injective (e.trans hc.symm); cases z)
  choose f spec using existsOld
  have inj : Function.Injective f := by
    intro i j e
    exact Slot.old.inj (q.injective (((spec i).trans (congrArg Slot.old e)).trans (spec j).symm))
  let p := Equiv.ofBijective f ⟨inj,Finite.surjective_of_injective inj⟩
  refine ⟨p,Equiv.ext ?_⟩
  intro x
  cases x with
  | old i => exact (spec i).symm
  | first => exact hf.symm
  | mid => exact hc.symm
  | last => exact ht.symm

private theorem recover_restore {m : ℕ} (c : Fin (m+1)) (v : Equiv.Perm (Fin (m+3)))
    (zero : v 0=middle c) (mid : v (middle c)=Fin.last (m+2)) (last : v (Fin.last (m+2))=0) :
    ∃ p : Equiv.Perm (Fin m), restore c p=v := by
  let e := placements c
  let q := e.symm.permCongr v
  have eval (x : Slot m) : e (q x)=v (e x) := by simp [q,Equiv.permCongr]
  have hf : q .first=.mid := e.injective ((eval .first).trans zero)
  have hc : q .mid=.last := e.injective ((eval .mid).trans mid)
  have ht : q .last=.first := e.injective ((eval .last).trans last)
  obtain ⟨p,hp⟩ := recover_slots q hf hc ht
  refine ⟨p,Equiv.ext ?_⟩
  intro i
  obtain ⟨x,rfl⟩ := e.surjective i
  change restore c p (place c x)=v (e x)
  rw [restore_on,hp]
  exact eval x

abbrev ValidCuts {m : ℕ} (p : GoodDeck m) :=
  {c : Fin (m+1) // Conditions p.val c}

abbrev MarkedCore (m : ℕ) := Σ p : GoodDeck m, ValidCuts p

private noncomputable def attach (m : ℕ) (data : MarkedCore m) : DiagHead (m+2) := by
  obtain ⟨⟨p,hp⟩,⟨c,hc⟩⟩ := data
  let v := restore c p
  have good := (restore_good_iff c p).mpr ⟨hp,hc⟩
  have endv := restore_last c p
  have diag : v 0 = v.symm (Fin.last (m+2)) := by
    apply v.injective
    rw [v.apply_symm_apply]
    change restore c p (restore c p 0)=_
    rw [restore_first,restore_middle]
  exact ⟨⟨v,good,endv⟩,diag⟩

private theorem offcycle_interior {n : ℕ} {p : Equiv.Perm (Fin (n+1))}
    (hn : 0<n) (hl : p (Fin.last n)=0) (ha : p (p 0)=Fin.last n) :
    0<p 0 ∧ p 0<Fin.last n := by
  have nl : (0 : Fin (n+1))<Fin.last n := hn
  constructor
  · apply (Fin.zero_le _).lt_of_ne
    intro e
    exact nl.ne ((p.injective (e.symm.trans hl.symm)))
  · apply (Fin.le_last _).lt_of_ne
    intro e
    rw [e,hl] at ha
    exact nl.ne ha

theorem attach_bijective (m : ℕ) : Function.Bijective (attach m) := by
  classical
  constructor
  · rintro ⟨⟨p,hp⟩,⟨c,hc⟩⟩ ⟨⟨q,hq⟩,⟨b,hb⟩⟩ eq
    have maps : restore c p=restore b q := congrArg (fun z : DiagHead _ => z.val.val) eq
    have mids := congrArg (fun f : Equiv.Perm _ => (f 0).val) maps
    simp only [restore_first,middle] at mids
    have ec : c=b := Fin.ext (by omega)
    subst b
    have ep : p=q := by
      apply Equiv.ext
      intro i
      have old := congrArg (fun f : Equiv.Perm _ => f (oldAt c i)) maps
      simp only [restore_old] at old
      exact Slot.old.inj ((place_bijective c).1 (show place c (.old (p i))=
        place c (.old (q i)) from old))
    subst q
    rfl
  · rintro ⟨⟨v,hv,hl⟩,e⟩
    have mmax : v (v 0)=Fin.last (m+2) := by change v 0=v.symm _ at e; rw [e,v.apply_symm_apply]
    obtain ⟨nz,lt⟩ := offcycle_interior (by omega) hl mmax
    let c : Fin (m+1) := ⟨(v 0).val-1,by change (v 0).val<m+2 at lt; omega⟩
    have middleEq : v 0=middle c := Fin.ext (by
      change (v 0).val=(v 0).val-1+1
      change 0<(v 0).val at nz
      omega)
    have atMid : v (middle c)=Fin.last (m+2) := by rwa [← middleEq]
    obtain ⟨p,hp⟩ := recover_restore c v middleEq atMid hl
    obtain ⟨good,hc⟩ := (restore_good_iff c p).mp (hp ▸ hv)
    exact ⟨⟨⟨p,good⟩,⟨c,hc⟩⟩,Subtype.ext (Subtype.ext hp)⟩

theorem card_diagonal_marked (m : ℕ) : Nat.card (DiagHead (m+2)) = Nat.card (MarkedCore m) :=
  Nat.card_congr (Equiv.ofBijective _ (attach_bijective m)).symm


private theorem good_id (m : ℕ) : Good (1 : Equiv.Perm (Fin m)) := by
  exact ⟨fun i j k ij jk h => (not_lt_of_gt (ij.trans jk)) h.2,
    fun i j k ij jk h => (not_lt_of_gt (ij.trans jk)) h.1⟩

private theorem marked_ext {m : ℕ} {x y : MarkedCore m}
    (same : x.1.val=y.1.val) (cut : x.2.val.val=y.2.val.val) : x=y := by
  rcases x with ⟨⟨p,hp⟩,⟨c,hc⟩⟩
  rcases y with ⟨⟨q,hq⟩,⟨b,hb⟩⟩
  dsimp only at same cut
  subst q
  obtain rfl := Fin.ext cut
  rfl

private theorem off_values (n : ℕ) (j : Fin ((n+1)/2)) :
    (((offWord n j).val.val) 0).val=n-j.val ∧
    ((offWord n j).val.val.symm (Fin.last n)).val=j.val := by
  constructor
  · change offCard n j.val 0=n-j.val
    simp [offCard]
  · change (if n<n-j.val then n-n else n-(n-j.val))=j.val
    have := j.isLt
    split <;> omega

private abbrev OddSite (n : ℕ) := {j : Fin ((n+1)/2) // n=2*j.val+1}
private abbrev IdSite (n : ℕ) := {_u : Unit // n=1}
private abbrev MarkedCode (n : ℕ) := ((DiagHead n × Fin 2) ⊕ OddSite n) ⊕ IdSite n

private def diagCore {n : ℕ} (z : DiagHead n × Fin 2) : MarkedCore (n+1) := by
  let p := z.1.val.val
  let c : Fin (n+2) := ⟨(p 0).val+z.2.val,by have := (p 0).isLt; have := z.2.isLt; omega⟩
  refine ⟨⟨p,z.1.val.property.1⟩,c,?_⟩
  apply (conditions_iff_endpoints z.1.val.property.1 z.1.val.property.2 (p.apply_symm_apply _) c).mpr
  rw [← (show p 0=p.symm (Fin.last n) from z.1.property)]
  change (p 0).val ≤ (p 0).val+z.2.val ∧ (p 0).val+z.2.val ≤ (p 0).val+1 ∧
    (p 0).val ≤ (p 0).val+z.2.val ∧ (p 0).val+z.2.val ≤ (p 0).val+1
  have := z.2.isLt
  omega

private def oddCore {n : ℕ} (z : OddSite n) : MarkedCore (n+1) := by
  let v := offWord n z.val
  let p := v.val.val
  let c : Fin (n+2) := ⟨z.val.val+1,by have := z.val.isLt; omega⟩
  refine ⟨⟨p,v.val.property.1⟩,c,?_⟩
  apply (conditions_iff_endpoints v.val.property.1 v.val.property.2 (p.apply_symm_apply _) c).mpr
  obtain ⟨a,b⟩ := off_values n z.val
  have zt := z.property
  change (p 0).val=n-z.val.val at a
  change (p.symm (Fin.last n)).val=z.val.val at b
  change (p 0).val ≤ z.val.val+1 ∧ z.val.val+1 ≤ (p 0).val+1 ∧
    (p.symm (Fin.last n)).val ≤ z.val.val+1 ∧ z.val.val+1 ≤ (p.symm (Fin.last n)).val+1
  omega

private def idCore {n : ℕ} (z : IdSite n) : MarkedCore (n+1) := by
  let c : Fin (n+2) := ⟨1,by omega⟩
  refine ⟨⟨1,good_id _⟩,c,?_⟩
  have val := z.property
  constructor
  · intro i j ij _ sm
    change j.val<1 at sm
    change i.val<j.val at ij
    omega
  refine ⟨?_,?_,?_⟩
  · intro i j ij sm _
    change 1≤ i.val at sm
    change i.val<j.val at ij
    have := j.isLt
    omega
  · intro i j ij sm _
    change j.val<1 at sm
    change i.val<j.val at ij
    omega
  · intro i j ij _ sm
    change 1≤ i.val at sm
    change i.val<j.val at ij
    have := j.isLt
    omega

private def decodeMark (n : ℕ) : MarkedCode n → MarkedCore (n+1)
  | .inl (.inl z) => diagCore z
  | .inl (.inr z) => oddCore z
  | .inr z => idCore z

private theorem decodeMark_surj (n : ℕ) : Function.Surjective (decodeMark n) := by
  rintro ⟨⟨p,hp⟩,⟨c,hc⟩⟩
  by_cases ending : p (Fin.last n)=0
  · let d := p.symm (Fin.last n)
    have hd : p d=Fin.last n := p.apply_symm_apply _
    obtain ⟨al,au,dl,du⟩ := (conditions_iff_endpoints hp ending hd c).mp hc
    by_cases diagonal : p 0=d
    · let z : DiagHead n := ⟨⟨p,hp,ending⟩,diagonal⟩
      let j : Fin 2 := ⟨c.val-(p 0).val,by omega⟩
      refine ⟨.inl (.inl (z,j)),marked_ext rfl ?_⟩
      change (p 0).val+(c.val-(p 0).val)=c.val
      omega
    · have co := off_endpoints hp ending hd diagonal
      obtain ⟨_,_,da⟩ := off_head_grows hp ending hd diagonal
      change d.val<(p 0).val at da
      have two : n=2*d.val+1 := by omega
      let j : Fin ((n+1)/2) := ⟨d.val,by omega⟩
      let z : OddSite n := ⟨j,two⟩
      refine ⟨.inl (.inr z),marked_ext ?_ ?_⟩
      · apply Equiv.ext
        intro i
        apply Fin.ext
        exact ((off_diagonal_classification hp ending hd diagonal).2 i).symm
      · change d.val+1=c.val
        omega
  · let b := p.symm 0
    have right : b<Fin.last n := (Fin.le_last _).lt_of_ne (fun eq =>
      ending (eq ▸ p.apply_symm_apply 0))
    obtain ⟨cut,n1,identity⟩ := marked_at_cut n (minimum_is_cut hp.1 (p.apply_symm_apply 0)) right hc
    let z : IdSite n := ⟨(),n1⟩
    refine ⟨.inr z,marked_ext identity.symm ?_⟩
    have b0 : b=0 := by change p.symm 0=0; rw [identity]; rfl
    change 1=c.val
    change c.val=b.val+1 at cut
    simp [b0] at cut
    omega

private def markTag {n : ℕ} (x : MarkedCore (n+1)) : ℕ :=
  if x.1.val (Fin.last n)=0 then (if x.1.val 0=x.1.val.symm (Fin.last n) then 0 else 1) else 2

private def codeTag {n : ℕ} (c : MarkedCode n) : ℕ :=
  match c with | .inl (.inl _) => 0 | .inl (.inr _) => 1 | .inr _ => 2

private theorem tag_decode (n : ℕ) (x : MarkedCode n) :
    markTag (decodeMark n x)=codeTag x := by
  rcases x with ((z|z)|z)
  · change (if z.1.val.val (Fin.last n)=0 then (if z.1.val.val 0=z.1.val.val.symm (Fin.last n)
      then 0 else 1) else 2)=0
    rw [if_pos z.1.val.property.2,if_pos z.1.property]
  · let p := offWord n z.val
    change (if p.val.val (Fin.last n)=0 then (if p.val.val 0=p.val.val.symm (Fin.last n)
      then 0 else 1) else 2)=1
    rw [if_pos p.val.property.2,if_neg p.property]
  · have nz : (Fin.last n)≠0 := by
      intro e
      have ne := congrArg Fin.val e
      change n=0 at ne
      have := z.property
      omega
    change (if Fin.last n=0 then _ else 2)=2
    rw [if_neg nz]

private theorem decodeMark_inj (n : ℕ) : Function.Injective (decodeMark n) := by
  intro x y eq
  have tag : codeTag x=codeTag y := by rw [← tag_decode n x,← tag_decode n y,eq]
  rcases x with ((⟨p,j⟩|a)|a) <;> rcases y with ((⟨q,k⟩|b)|b)
  all_goals try (simp only [codeTag] at tag; omega)
  · have ep : p=q := Subtype.ext (Subtype.ext (congrArg (fun v : MarkedCore (n+1) => v.1.val) eq))
    subst q
    have ej := congrArg (fun v : MarkedCore (n+1) => v.2.val.val) eq
    change (p.val.val 0).val+j.val=(p.val.val 0).val+k.val at ej
    obtain rfl : j=k := Fin.ext (Nat.add_left_cancel ej)
    rfl
  · have aa := a.property
    have bb := b.property
    have e : a=b := Subtype.ext (Fin.ext (by omega))
    rw [e]
  · have e : a=b := Subsingleton.elim _ _
    rw [e]

private theorem card_oddSite (n : ℕ) :
    Nat.card (OddSite n) = if (n+1)%2=0 then 1 else 0 := by
  have sub : Subsingleton (OddSite n) := ⟨fun x y => Subtype.ext (Fin.ext (by
    have := x.property
    have := y.property
    omega))⟩
  split
  · rename_i yes
    let : Nonempty (OddSite n) := ⟨⟨⟨n/2,by omega⟩,by change n=2*(n/2)+1; omega⟩⟩
    exact Nat.card_unique
  · rename_i no
    let : IsEmpty (OddSite n) := ⟨fun x => by have := x.property; omega⟩
    exact Nat.card_of_isEmpty

private theorem card_idSite (n : ℕ) : Nat.card (IdSite n) = if n=1 then 1 else 0 := by
  split
  · rename_i pos
    let : Nonempty (IdSite n) := ⟨⟨(),pos⟩⟩
    exact Nat.card_unique
  · rename_i neg
    let : IsEmpty (IdSite n) := ⟨fun x => neg x.property⟩
    exact Nat.card_of_isEmpty

private theorem card_marked_positive (n : ℕ) :
    Nat.card (MarkedCore (n+1)) = 2*Nat.card (DiagHead n) +
      (if (n+1)%2=0 then 1 else 0) + (if n=1 then 1 else 0) := by
  rw [Nat.card_congr (Equiv.ofBijective _ ⟨decodeMark_inj n,decodeMark_surj n⟩).symm]
  unfold MarkedCode
  rw [Nat.card_sum,Nat.card_sum,Nat.card_prod,Nat.card_fin,card_oddSite,card_idSite,Nat.mul_comm]

private theorem card_marked_empty : Nat.card (MarkedCore 0)=1 := by
  let idp : GoodDeck 0 := ⟨1,good_id _⟩
  have cut : Conditions idp.val 0 :=
    ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  let : Nonempty (MarkedCore 0) := ⟨⟨idp,0,cut⟩⟩
  let : Subsingleton (MarkedCore 0) := ⟨fun x y => marked_ext
    (Subsingleton.elim _ _) (by have := x.2.val.isLt; have := y.2.val.isLt; omega)⟩
  exact Nat.card_unique

theorem card_diagHead (n : ℕ) : Nat.card (DiagHead n)=diagonalCount (n+1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      let : Nonempty (DiagHead 0) := ⟨⟨⟨1,good_id _,rfl⟩,rfl⟩⟩
      let : Subsingleton (DiagHead 0) := ⟨fun x y => Subtype.ext (Subtype.ext
        (Equiv.ext fun i => Fin.ext (by have := (x.val.val i).isLt; have := (y.val.val i).isLt; omega)))⟩
      exact Nat.card_unique
    | succ n =>
      cases n with
      | zero =>
        let : IsEmpty (DiagHead 1) := ⟨fun x => by
          let p := x.val.val
          have sq : p (p 0)=Fin.last 1 := by
            rw [(show p 0=p.symm (Fin.last _) from x.property),p.apply_symm_apply]
          have bounds := offcycle_interior (by decide) x.val.property.2 sq
          change 0<(p 0).val ∧ (p 0).val<1 at bounds
          omega⟩
        exact Nat.card_of_isEmpty
      | succ m =>
        rw [card_diagonal_marked]
        cases m with
        | zero => simpa [diagonalCount] using card_marked_empty
        | succ k =>
          rw [card_marked_positive,ih k (by omega),diagonalCount]
          simp only [Nat.succ_ne_zero,if_false,zero_add,Nat.zero_lt_succ,true_and]
          simp only [show (k+1=2) ↔ k=1 by omega]

/-- The complete normalized count, including both endpoint classes. -/
theorem component_count_correct (n : ℕ) : Nat.card (HeadDeck n)=componentCount (n+1) := by
  classical
  let e : DiagHead n ⊕ OffHead n ≃ HeadDeck n :=
    Equiv.sumCompl (fun p : HeadDeck n => p.val 0=p.val.symm (Fin.last n))
  rw [Nat.card_congr e.symm,Nat.card_sum,card_offHead,card_diagHead,componentCount,Nat.add_comm]

/-- Every classical 312-avoider whose square avoids 231 is counted by
the explicit unrestricted recurrence at all sizes. -/
theorem unrestricted_enumeration : UnrestrictedEnumeration :=
  unrestrictedEnumeration_of_component_counts component_count_correct


private abbrev PS := PowerSeries ℤ

noncomputable def diagonalSeries : PS := PowerSeries.mk fun n => (diagonalCount n : ℤ)
noncomputable def offSeries : PS := PowerSeries.mk fun n => (n/2 : ℕ)
noncomputable def countSeries : PS := PowerSeries.mk fun n => (predictedCount n : ℤ)

private theorem diagonal_power_series :
    (1-PowerSeries.X^2)*(1-2*PowerSeries.X^3)*diagonalSeries =
      PowerSeries.X+PowerSeries.X^5-PowerSeries.X^7 := by
  let x : PS := PowerSeries.X
  change (1-x^2)*(1-2*x^3)*diagonalSeries=x+x^5-x^7
  rw [show (1-x^2)*(1-2*x^3)*diagonalSeries =
    diagonalSeries-x^2*diagonalSeries-(x^3*diagonalSeries+x^3*diagonalSeries)+
      (x^5*diagonalSeries+x^5*diagonalSeries) by ring]
  apply PowerSeries.ext
  intro n
  simp only [x,map_add,map_sub,PowerSeries.coeff_X_pow_mul',PowerSeries.coeff_X_pow,
    PowerSeries.coeff_X,diagonalSeries,PowerSeries.coeff_mk]
  by_cases small : n<8
  · interval_cases n <;> norm_num [diagonalCount]
  · obtain ⟨m,rfl⟩ : ∃ m, n=m+8 := ⟨n-8,by omega⟩
    simp only [show 2≤m+8 by omega,show 3≤m+8 by omega,show 5≤m+8 by omega,if_true,
      show m+8-2=m+6 by omega,show m+8-3=m+5 by omega,show m+8-5=m+3 by omega,
      show m+8≠1 by omega,show m+8≠5 by omega,show m+8≠7 by omega,if_false]
    rw [show diagonalCount (m+8)=2*diagonalCount (m+5) + (if (m+5)%2=0 then 1 else 0) by
      rw [diagonalCount]; simp [show m+5≠2 by omega],
      show diagonalCount (m+6)=2*diagonalCount (m+3) + (if (m+3)%2=0 then 1 else 0) by
      rw [diagonalCount]; simp [show m+3≠2 by omega]]
    have parity : (m+5)%2=(m+3)%2 := by omega
    rw [parity]
    push_cast
    ring

private theorem off_power_series :
    (1-PowerSeries.X)*(1-PowerSeries.X^2)*offSeries=PowerSeries.X^2 := by
  let x : PS := PowerSeries.X
  change (1-x)*(1-x^2)*offSeries=x^2
  rw [show (1-x)*(1-x^2)*offSeries=offSeries-x^1*offSeries-x^2*offSeries+x^3*offSeries by ring]
  apply PowerSeries.ext
  intro n
  simp only [x,map_add,map_sub,PowerSeries.coeff_X_pow_mul',PowerSeries.coeff_X_pow,
    offSeries,PowerSeries.coeff_mk]
  split_ifs <;> omega

private theorem renewal_power_series : (1-offSeries-diagonalSeries)*countSeries=1 := by
  have idn : countSeries = 1 + (offSeries+diagonalSeries)*countSeries := by
    apply PowerSeries.ext
    intro n
    cases n with
    | zero => norm_num [countSeries,PowerSeries.coeff_mul,offSeries,diagonalSeries,
        predictedCount,diagonalCount,PowerSeries.coeff_one]
    | succ n =>
      simp only [map_add,PowerSeries.coeff_one,PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, PowerSeries.coeff_mk,
        countSeries,offSeries,diagonalSeries]
      rw [Finset.sum_range_succ']
      simp only [Nat.succ_ne_zero,if_false,zero_add,Nat.zero_div,Nat.cast_zero,diagonalCount,
        add_zero,zero_mul,Nat.add_sub_add_right]
      rw [predictedCount]
      push_cast
      simp only [componentCount,Nat.cast_add]
      push_cast
      rfl
  linear_combination idn

/-- The ordinary generating function of the true unrestricted cardinalities.
The displayed denominator has constant coefficient one, so this polynomial
identity uniquely specifies the rational series over the integers. -/
theorem unrestricted_rational_generating_function :
    let x : PS := PowerSeries.X
    let C : PS := PowerSeries.mk fun n => (Nat.card {p : Equiv.Perm (Fin n) //
      Avoids312 p ∧ Avoids231 (fun i => p (p i))} : ℤ)
    (1-2*x-x^2-x^3+2*x^4+3*x^5-x^6+x^7-x^8)*C=(1-x)*(1-x^2)*(1-2*x^3) := by
  let x : PS := PowerSeries.X
  change _ * (PowerSeries.mk _)=(1-x)*(1-x^2)*(1-2*x^3)
  have series_eq : (fun n : ℕ => (Nat.card {p : Equiv.Perm (Fin n) //
      Avoids312 p ∧ Avoids231 (fun i => p (p i))} : ℤ)) =
      (fun n : ℕ => (predictedCount n : ℤ)) := by
    funext n
    exact congrArg (Nat.cast : ℕ → ℤ) (unrestricted_enumeration n)
  rw [series_eq]
  change (1-2*x-x^2-x^3+2*x^4+3*x^5-x^6+x^7-x^8)*countSeries=_
  dsimp only [x]
  linear_combination (1-PowerSeries.X)*(1-PowerSeries.X^2)*(1-2*PowerSeries.X^3)*renewal_power_series +
    countSeries*(1-2*PowerSeries.X^3)*off_power_series + countSeries*(1-PowerSeries.X)*diagonal_power_series


end SquareAvoids231

theorem OMA.solution : type_of% @OMA.S_archer_geary_unrestricted_square_231.main := by
  exact SquareAvoids231.unrestricted_rational_generating_function
