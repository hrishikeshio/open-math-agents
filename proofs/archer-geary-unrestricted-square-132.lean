import OMAStatements.S_archer_geary_unrestricted_square_132
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Preorder.Finite
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic

/-!
# Item 10. Counting 312-avoiders whose square avoids 132

All indices use zero-based Fin n. Pattern predicates allow arbitrary i < j < k.
The first component ends at the minimum, and all later components are reversals.
-/
namespace OMA.S_archer_geary_unrestricted_square_132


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

abbrev Tail {n : ℕ} (p : Equiv.Perm (Fin n)) := Avoids312 p ∧ ∀ i, p (p i)=i

private theorem tail_good {n : ℕ} {p : Equiv.Perm (Fin n)} (h : Tail p) : Good p := by
  refine ⟨h.1,?_⟩
  intro i j k _ jk bad
  simpa only [h.2, not_lt_of_gt jk] using bad.2

private theorem avoid312_sum {m n : ℕ} (p : Equiv.Perm (Fin m)) (q : Equiv.Perm (Fin n)) :
    Avoids312 (directSum p q) ↔ Avoids312 p ∧ Avoids312 q := by
  simp only [Avoids312, Fin.forall_fin_add, directSum_left, directSum_right, castAdd_lt,
    Fin.natAdd_lt_natAdd_iff, left_lt_right, not_lt_of_ge (le_of_lt (left_lt_right _ _))]
  aesop

private theorem join_avoids132 {s t : ℕ} (p : Equiv.Perm (Fin s)) (q : Equiv.Perm (Fin t))
    (pb : Avoids132 (fun i => p (p i))) (qb : ∀ i, q (q i)=i) :
    Avoids132 (fun i => directSum p q (directSum p q i)) := by
  simp only [Avoids132,Fin.forall_fin_add,directSum_left,directSum_right,castAdd_lt,
    Fin.natAdd_lt_natAdd_iff,left_lt_right,not_lt_of_ge (le_of_lt (left_lt_right _ _)),qb]
  unfold Avoids132 at pb
  grind

theorem good_directSum_iff {m n : ℕ} (p : Equiv.Perm (Fin (m+1))) (q : Equiv.Perm (Fin n)) :
    Good (directSum p q) ↔ Good p ∧ Tail q := by
  constructor
  · rintro ⟨ac,bc⟩
    obtain ⟨p0,q0⟩ := (avoid312_sum p q).mp ac
    have left : Good p := ⟨p0,fun i j k ij jk bad => by
      apply bc (i.castAdd n) (j.castAdd n) (k.castAdd n) ij jk
      simpa only [directSum_left,castAdd_lt] using bad⟩
    have mono : StrictMono (fun i => q (q i)) := by
      intro j k jk
      by_contra! neg
      have kj := neg.lt_of_ne (fun e => jk.ne (q.injective (q.injective e)).symm)
      apply bc ((0 : Fin (m+1)).castAdd n) (j.natAdd (m+1)) (k.natAdd (m+1))
        (left_lt_right _ _) ((Fin.natAdd_lt_natAdd_iff _).mpr jk)
      simp only [directSum_left,directSum_right]
      exact ⟨left_lt_right _ _,(Fin.natAdd_lt_natAdd_iff _).mpr kj⟩
    exact ⟨left,q0,fun i => congrFun mono.eq_id i⟩
  · rintro ⟨⟨pa,pb⟩,qa,qb⟩
    exact ⟨(avoid312_sum p q).mpr ⟨pa,qa⟩,join_avoids132 p q pb qb⟩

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


abbrev HeadDeck (m : ℕ) := {p : Equiv.Perm (Fin (m+1)) // Good p ∧ p (Fin.last m) = 0}

abbrev TailDeck (n : ℕ) := {p : Equiv.Perm (Fin n) // Tail p}

/-- A fixed minimum position, expressed with a natural index so that equal
ambient deck lengths can be substituted without any casts of permutations. -/
abbrev MinimumFiber (n m : ℕ) :=
  {p : GoodDeck n // ∃ i : Fin n, i.val = m ∧ (p.val i).val = 0}

private def joinAt (m n : ℕ) (parts : HeadDeck m × TailDeck n) :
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
      Nat.card (HeadDeck m) * Nat.card (TailDeck n) := by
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
      Nat.card (HeadDeck j.val) * Nat.card (TailDeck (n-j.val)) := by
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


private theorem tail_directSum_iff {m n : ℕ} (p : Equiv.Perm (Fin m)) (q : Equiv.Perm (Fin n)) :
    Tail (directSum p q) ↔ Tail p ∧ Tail q := by
  have sq : (∀ i, directSum p q (directSum p q i)=i) ↔
      (∀ i, p (p i)=i) ∧ (∀ i, q (q i)=i) := by
    simp only [Fin.forall_fin_add,directSum_left,directSum_right,Fin.castAdd_inj,Fin.natAdd_inj]
  unfold Tail
  rw [avoid312_sum,sq]
  tauto

abbrev TailHead (m : ℕ) := {p : Equiv.Perm (Fin (m+1)) // Tail p ∧ p (Fin.last m)=0}

theorem tail_head_unique {m : ℕ} (v : TailHead m) : v.val = Fin.revPerm := by
  let p := v.val
  have first : p 0=Fin.last m := v.property.2 ▸ v.property.1.2 (Fin.last m)
  have anti : StrictAnti p := fun _ j ij => low_values_decrease v.property.1.1 ij
    (show p j ≤ p 0 by rw [first]; exact Fin.le_last _)
  have ids : (Fin.rev ∘ p)=id := (Fin.rev_strictAnti.comp anti).eq_id
  exact Equiv.ext fun i => Fin.rev_inj.mp (by
    simpa only [Fin.rev_rev,Function.comp_apply,id_eq,Fin.revPerm_apply] using congrFun ids i)

private theorem card_tailHead (m : ℕ) : Nat.card (TailHead m)=1 := by
  let : Nonempty (TailHead m) := ⟨⟨Fin.revPerm,⟨(fun i j k _ jk h =>
    (Fin.rev_strictAnti jk).not_gt h.1),Fin.rev_rev⟩,Fin.rev_last m⟩⟩
  let : Subsingleton (TailHead m) := ⟨fun x y => Subtype.ext ((tail_head_unique x).trans
    (tail_head_unique y).symm)⟩
  exact Nat.card_unique

/-- A fixed minimum position, expressed with a natural index so that equal
ambient deck lengths can be substituted without any casts of permutations. -/
abbrev TailFiber (n m : ℕ) :=
  {p : TailDeck n // ∃ i : Fin n, i.val = m ∧ (p.val i).val = 0}

private def joinTailAt (m n : ℕ) (parts : TailHead m × TailDeck n) :
    TailFiber ((m+1)+n) m :=
  ⟨⟨directSum parts.1.val parts.2.val,
      (tail_directSum_iff _ _).mpr ⟨parts.1.property.1, parts.2.property⟩⟩,
      ⟨(Fin.last m).castAdd n, rfl, by simp [parts.1.property.2]⟩⟩

/-- The exact bijection behind the convolution: fixing the minimum position
leaves an indecomposable of the prescribed size and an independent suffix. -/
theorem joinTailAt_bijective (m n : ℕ) : Function.Bijective (joinTailAt m n) := by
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
    have good := (tail_directSum_iff a b).mp (hab ▸ hp)
    have ieq : i = (Fin.last m).castAdd n := Fin.ext hi
    have hz : a (Fin.last m) = 0 := by
      change (p i).val = 0 at hpi
      rw [ieq, ← hab, directSum_left] at hpi
      exact Fin.ext hpi
    exact ⟨⟨⟨a,good.1,hz⟩,⟨b,good.2⟩⟩, Subtype.ext (Subtype.ext hab)⟩

theorem card_tailFiber (m n : ℕ) :
    Nat.card (TailFiber ((m+1)+n) m) =
      Nat.card (TailHead m) * Nat.card (TailDeck n) := by
  rw [← Nat.card_prod]
  exact Nat.card_congr (Equiv.ofBijective _ (joinTailAt_bijective m n)).symm

private def tailFiberEquiv (n : ℕ) :
    (Σ j : Fin (n+1), TailFiber (n+1) j.val) ≃ TailDeck (n+1) where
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
theorem tail_renewal (n : ℕ) :
    Nat.card (TailDeck (n+1)) = ∑ j : Fin (n+1),
      Nat.card (TailHead j.val) * Nat.card (TailDeck (n-j.val)) := by
  classical
  rw [Nat.card_congr (tailFiberEquiv n).symm, Nat.card_sigma]
  apply Finset.sum_congr rfl
  intro j _
  have ee : n+1 = (j.val+1)+(n-j.val) := by have := j.isLt; omega
  calc
    Nat.card (TailFiber (n+1) j.val) =
      Nat.card (TailFiber ((j.val+1)+(n-j.val)) j.val) :=
        congrArg (fun t => Nat.card (TailFiber t j.val)) ee
    _ = _ := card_tailFiber _ _


private theorem tail_empty : Nat.card (TailDeck 0)=1 := by
  let : Nonempty (TailDeck 0) := ⟨⟨1,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩⟩
  exact Nat.card_unique

private theorem tail_prefix_sum (n : ℕ) :
    Nat.card (TailDeck (n+1))=∑ j ∈ Finset.range (n+1), Nat.card (TailDeck j) := by
  rw [tail_renewal]
  simp only [card_tailHead,one_mul]
  rw [Fin.sum_univ_eq_sum_range (fun j => Nat.card (TailDeck (n-j)))]
  exact Finset.sum_range_reflect (fun j => Nat.card (TailDeck j)) (n+1)

theorem tail_count (n : ℕ) : Nat.card (TailDeck (n+1))=2^n := by
  induction n with
  | zero => simp [tail_prefix_sum,tail_empty]
  | succ n ih =>
    rw [tail_prefix_sum,Finset.sum_range_succ,←tail_prefix_sum,ih,pow_succ]
    omega

theorem unrestricted_from_heads (n : ℕ) :
    Nat.card (GoodDeck (n+1)) = ∑ j : Fin (n+1),
      Nat.card (HeadDeck j.val) * (if n=j.val then 1 else 2^(n-j.val-1)) := by
  rw [actual_renewal]
  apply Finset.sum_congr rfl
  intro j _
  by_cases eq : n=j.val
  · simp [eq,tail_empty]
  · have b := j.isLt
    obtain ⟨t,ht⟩ : ∃ t,n-j.val=t+1 := ⟨n-j.val-1,by omega⟩
    simp [eq,ht,tail_count]

/-! The overlap of the low entries with the terminal segment of the square. -/

private theorem initial_set {N : ℕ} (S : Finset (Fin N))
    (lower : ∀ ⦃x y : Fin N⦄, x ≤ y → y ∈ S → x ∈ S) (i : Fin N) :
    i ∈ S ↔ i.val < S.card := by
  constructor
  · intro hi
    have bound := Finset.card_le_card (show Finset.Iic i ⊆ S from fun _ h => lower (Finset.mem_Iic.mp h) hi)
    rw [Fin.card_Iic] at bound
    omega
  · intro bound
    by_contra bad
    have inc : S ⊆ Finset.Iio i := by
      intro j hj
      exact Finset.mem_Iio.mpr (lt_of_not_ge fun ge => bad (lower ge hj))
    have small := Finset.card_le_card inc
    rw [Fin.card_Iio] at small
    omega

private theorem filter_perm_card {N : ℕ} (p : Equiv.Perm (Fin N))
    (S T : Finset (Fin N)) (h : ∀ i, i ∈ S ↔ p i ∈ T) : S.card=T.card := by
  classical
  have eq : S.image p=T := by
    ext i
    constructor
    · rintro v
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp v
      exact (h _).mp hu
    · intro hi
      exact Finset.mem_image.mpr ⟨p.symm i,(h _).mpr (by simpa using hi),p.apply_symm_apply _⟩
  rw [←eq,Finset.card_image_of_injective S p.injective]

private theorem crossing_preimage {N : ℕ} {p : Equiv.Perm (Fin N)}
    (avoids : Avoids312 p) {i : Fin N} (low : p i < i) : p.symm i < i := by
  classical
  by_contra! ge
  have strict : i<p.symm i := ge.lt_of_ne (fun e => low.ne ((congrArg p e).trans (p.apply_symm_apply i)))
  let S := Finset.Iic i
  have missing : i ∉ S.image p := by
    rintro mem
    obtain ⟨j,hj,e⟩ := Finset.mem_image.mp mem
    have je : j=p.symm i := (p.injective (e.trans (p.apply_symm_apply i).symm))
    exact strict.not_ge (je ▸ Finset.mem_Iic.mp hj)
  have outside : ¬ S.image p ⊆ S := by
    intro sub
    have equal := Finset.eq_of_subset_of_card_le sub
      (by rw [Finset.card_image_of_injective S p.injective])
    apply missing
    rw [equal]
    exact Finset.mem_Iic.mpr (le_refl i)
  obtain ⟨x,hx,edge⟩ := Finset.not_subset.mp outside
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
  have hi : i<p j := lt_of_not_ge fun ge => edge (Finset.mem_Iic.mpr ge)
  have ji : j < i := (Finset.mem_Iic.mp hj).lt_of_ne (fun eq => by subst j; exact low.asymm hi)
  exact avoids j i (p.symm i) ji strict (by simpa using And.intro low hi)

private def highSquare {n : ℕ} (p : Equiv.Perm (Fin (n+1))) : Finset (Fin (n+1)) :=
  Finset.univ.filter fun i => p 0 < p (p i)

/-- If the permutation ends in zero, every square value above its final value
comes before every square value below it. -/
theorem square_low_suffix {n : ℕ} {p : Equiv.Perm (Fin (n+1))}
    (hp : Good p) (ending : p (Fin.last n)=0) (i : Fin (n+1)) :
    p (p i) ≤ p 0 ↔ n-(p 0).val ≤ i.val := by
  let S := highSquare p
  have mem (j : Fin (n+1)) : j ∈ S ↔ p 0 < p (p j) := by simp [S,highSquare]
  have lower ⦃u v : Fin (n+1)⦄ (uv : u≤v) (hv : v ∈ S) : u ∈ S := by
    have vh := (mem v).mp hv
    by_contra nu
    have uh := le_of_not_gt (fun e => nu ((mem u).mpr e))
    have uv' := uv.lt_of_ne (fun eq => nu (eq ▸ hv))
    have last : v < Fin.last n := (Fin.le_last _).lt_of_ne (fun e => by
      rw [e,ending] at vh; exact vh.false)
    have uh' := uh.lt_of_ne (fun e => by
      have z := p.injective e
      have l := p.injective (z.trans ending.symm)
      exact (uv'.trans last).ne l)
    exact hp.2 u v (Fin.last n) uv' last (by simpa only [ending] using And.intro uh' vh)
  have crd : S.card=n-(p 0).val := by
    have same := filter_perm_card (p.trans p) S (Finset.Ioi (p 0))
      (fun j => (mem j).trans Finset.mem_Ioi.symm)
    rw [same,Fin.card_Ioi]
    have := (p 0).isLt
    omega
  have bound := (mem i).symm.trans (initial_set S lower i)
  rw [crd] at bound
  exact ⟨fun h => le_of_not_gt fun v => h.not_gt (bound.mpr v),
    fun h => le_of_not_gt fun v => h.not_gt (bound.mp v)⟩

private theorem prefix_card {N k : ℕ} (hk : k≤N) :
    (Finset.univ.filter (fun i : Fin N => i.val<k)).card=k := by
  let S := (Finset.range k).attachFin (fun _ hx => (Finset.mem_range.mp hx).trans_le hk)
  have eq : Finset.univ.filter (fun i : Fin N => i.val<k) = S := by
    ext i
    simp [S,Finset.mem_attachFin]
  rw [eq,Finset.card_attachFin,Finset.card_range]

private def smallHead {n : ℕ} (p : Equiv.Perm (Fin (n+1))) : Finset (Fin (n+1)) :=
  Finset.univ.filter fun i => i ≤ p 0 ∧ p i ≤ p 0

/-- The two readings of the small values give the same overlap. With first
letter a in one-based notation, m high values, and t small values among the
first a positions, this entails a=t+min(t,m). -/
theorem first_entry_overlap {n : ℕ} {p : Equiv.Perm (Fin (n+1))}
    (hp : Good p) (ending : p (Fin.last n)=0) :
    let t := (smallHead p).card
    let m := n-(p 0).val
    (p 0).val+1 = t + min t m ∧
      ∀ i : Fin (n+1), (i ≤ p 0 ∧ p i ≤ p 0) ↔ i.val<t := by
  classical
  let S := Finset.univ.filter (fun i => p i ≤ p 0)
  let A := smallHead p
  let m := n-(p 0).val
  let T := Finset.univ.filter (fun i : Fin (n+1) => m ≤ i.val)
  have sm (i : Fin (n+1)) : i ∈ S ↔ p i ≤ p 0 := by simp [S]
  have am (i : Fin (n+1)) : i ∈ A ↔ i ≤ p 0 ∧ p i ≤ p 0 := by simp [A,smallHead]
  have tm (i : Fin (n+1)) : i ∈ T ↔ m ≤ i.val := by simp [T]
  have pre (i : Fin (n+1)) : i ∈ S ↔ p.symm i ∈ T := by
    rw [sm,tm]
    simpa only [p.apply_symm_apply,m] using square_low_suffix hp ending (p.symm i)
  have lower ⦃i j : Fin (n+1)⦄ (ij : i≤j) (hj : j ∈ A) : i ∈ A := by
    obtain ⟨jlow,jmem⟩ := (am j).mp hj
    have back : p.symm j ≤ p.symm i := by
      by_contra! neg
      have same := low_values_decrease hp.1 neg (show p (p.symm j) ≤ p 0 by simpa using jlow)
      simp only [p.apply_symm_apply,not_lt_of_ge ij] at same
    apply (am i).mpr
    refine ⟨ij.trans jlow,(sm i).mp ((pre i).mpr ((tm _).mpr ?_))⟩
    exact le_trans ((tm _).mp ((pre j).mp ((sm j).mpr jmem))) back
  have initial (i : Fin (n+1)) := initial_set A lower i
  have outside (i : Fin (n+1)) (hi : i ∈ S) (hh : p 0 < i) : i ∈ T :=
    (tm i).mpr ((tm _).mp ((pre i).mp hi) |>.trans (crossing_preimage hp.1
      (((sm i).mp hi).trans_lt hh)).le)
  have src : S.card=(p 0).val+1 := by
    rw [filter_perm_card p S (Finset.Iic (p 0)) (fun i => (sm i).trans Finset.mem_Iic.symm),
      Fin.card_Iic]
  have overlap : (S ∩ T).card=A.card := by
    apply filter_perm_card p
    intro i
    rw [Finset.mem_inter,am,sm,tm]
    exact and_congr_right (fun _ => (square_low_suffix hp ending i).symm)
  have diff : S \ T=Finset.univ.filter (fun i : Fin (n+1) => i.val<min A.card m) := by
    ext i
    simp only [Finset.mem_sdiff,Finset.mem_filter,Finset.mem_univ,true_and,lt_min_iff]
    constructor
    · rintro ⟨mem,early⟩
      have il : i ≤ p 0 := le_of_not_gt (fun high => early (outside i mem high))
      exact ⟨(initial i).mp ((am i).mpr ⟨il,(sm i).mp mem⟩),lt_of_not_ge (fun e => early ((tm i).mpr e))⟩
    · rintro ⟨ix,iy⟩
      exact ⟨(sm i).mpr ((am i).mp ((initial i).mpr ix)).2,fun tt => iy.not_ge ((tm i).mp tt)⟩
  have split := Finset.card_sdiff_add_card_inter S T
  rw [diff,prefix_card (by have q := (p 0).isLt; dsimp only [m]; omega),overlap,src] at split
  exact ⟨show (p 0).val+1=A.card+min A.card m by omega,fun i => (am i).symm.trans (initial i)⟩

/-- If the one-based first entry is odd, at most half that many larger entries
can occur. In particular an entry of 2b+1 forces size at most 3b+1. -/
theorem odd_first_size_bound {n : ℕ} {p : Equiv.Perm (Fin (n+1))}
    (hp : Good p) (ending : p (Fin.last n)=0) (odd : ((p 0).val+1)%2=1) :
    2*(n-(p 0).val) ≤ (p 0).val+1 := by
  have h := (first_entry_overlap hp ending).1
  omega

/-- In the high-first range every large entry lies in one middle interval.
The two outside intervals decrease through exactly the remaining labels. -/
theorem high_first_bands {n : ℕ} {p : Equiv.Perm (Fin (n+1))}
    (hp : Good p) (ending : p (Fin.last n)=0)
    (rangeBound : 2*(n-(p 0).val) ≤ (p 0).val+1) :
    let a := (p 0).val+1
    let m := n-(p 0).val
    let t := a-m
    (∀ i : Fin (n+1), p i ≤ p 0 ↔ i.val<t ∨ a ≤ i.val) ∧
    (∀ i : Fin (n+1), i.val<t → (p i).val=a-1-i.val) ∧
    (∀ i : Fin (n+1), a ≤ i.val → (p i).val=n-i.val) := by
  classical
  let a := (p 0).val+1
  let m := n-(p 0).val
  let t := a-m
  have size : a+m=n+1 := by have := (p 0).isLt; dsimp [a,m]; omega
  have ma : 2*m≤a := rangeBound
  have ta : t+m=a := by dsimp [t];omega
  obtain ⟨overlap,ord⟩ := first_entry_overlap hp ending
  change a=(smallHead p).card+min (smallHead p).card m at overlap
  have ts : (smallHead p).card=t := by dsimp [t];omega
  rw [ts] at ord
  let S := Finset.univ.filter fun i : Fin (n+1) => p i ≤ p 0
  let R := Finset.univ.filter fun i : Fin (n+1) => i.val<t ∨ a ≤ i.val
  have sm (i : Fin (n+1)) : i ∈ S ↔ p i ≤ p 0 := by simp [S]
  have rm (i : Fin (n+1)) : i ∈ R ↔ i.val<t ∨ a ≤ i.val := by simp [R]
  have smallCard : S.card=a := by
    rw [filter_perm_card p S (Finset.Iic (p 0)) (fun i => (sm i).trans Finset.mem_Iic.symm),Fin.card_Iic]
  have sub : S ⊆ R := by
    intro i hi
    apply (rm i).mpr
    by_cases le : i ≤ p 0
    · exact Or.inl ((ord i).mp ⟨le,(sm i).mp hi⟩)
    · right; change (p 0).val+1 ≤ i.val
      exact lt_of_not_ge le
  have rcard : R.card=a := by
    let A := Finset.univ.filter (fun i : Fin (n+1) => i.val<t)
    let B := Finset.Ioi (p 0)
    have eq : R=A∪B := by ext i; simp only [R,A,B,Finset.mem_filter,Finset.mem_univ,true_and,
      Finset.mem_union,Finset.mem_Ioi]; rfl
    have dj : Disjoint A B := by
      apply Finset.disjoint_left.mpr
      intro i x y
      have hi : i.val<t := by simpa [A] using x
      have hy : p 0 < i := Finset.mem_Ioi.mp y
      change t+m=(p 0).val+1 at ta
      omega
    rw [eq,Finset.card_union_of_disjoint dj,show A.card=t from prefix_card (by omega),
      Fin.card_Ioi]
    change t+(n+1-1-(p 0).val)=a
    dsimp only [m] at ta
    omega
  have eq := Finset.eq_of_subset_of_card_le sub (by rw [smallCard,rcard])
  have band (i : Fin (n+1)) : p i ≤ p 0 ↔ i.val<t ∨ a ≤ i.val :=
    (sm i).symm.trans ((show i ∈ S ↔ i ∈ R by rw [eq]).trans (rm i))
  refine ⟨band,?_,?_⟩
  · intro i hi
    have veryLow := (band i).mpr (Or.inl hi)
    have trueLeft : (Finset.Iio i).card=(Finset.Ioc (p i) (p 0)).card := by
      apply filter_perm_card p
      intro j
      rw [Finset.mem_Iio,Finset.mem_Ioc]
      constructor
      · intro ji
        exact ⟨low_values_decrease hp.1 ji veryLow,(band j).mpr (Or.inl (lt_trans ji hi))⟩
      · rintro ⟨above,lo⟩
        by_contra! bound
        rcases bound.eq_or_lt with e|e
        · subst j; exact above.false
        · exact above.asymm (low_values_decrease hp.1 e lo)
    rw [Fin.card_Iio,Fin.card_Ioc] at trueLeft
    change (p i).val=a-1-i.val
    change (p i).val ≤ (p 0).val at veryLow
    dsimp only [a] at *
    omega
  · intro i hi
    have veryLow := (band i).mpr (Or.inr hi)
    have right : (Finset.Ici i).card=(Finset.Iic (p i)).card := by
      apply filter_perm_card p
      intro j
      rw [Finset.mem_Ici,Finset.mem_Iic]
      constructor
      · intro ij
        rcases ij.eq_or_lt with e|e
        · rw [e]
        · exact (low_values_decrease hp.1 e ((band j).mpr (Or.inr (le_trans hi e.le)))).le
      · intro lo
        by_contra! ji
        exact lo.not_gt (low_values_decrease hp.1 ji veryLow)
    rw [Fin.card_Ici,Fin.card_Iic] at right
    have := i.isLt
    omega

/-! Explicit permutations and their squares in the high-first range. -/

private def bandValue (t m : ℕ) (s : Equiv.Perm (Fin m)) (i : ℕ) : ℕ :=
  if i<t then t+m-1-i else if h : i-t<m then t+m+(s ⟨i-t,h⟩).val else t+m+m-1-i

private def bandBack (t m : ℕ) (s : Equiv.Perm (Fin m)) (i : ℕ) : ℕ :=
  if i<m then t+m+m-1-i else if i<t+m then t+m-1-i else
    if h : i-(t+m)<m then t+(s.symm ⟨i-(t+m),h⟩).val else 0

def bandPerm (t m : ℕ) (s : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (t+m+m)) where
  toFun i := ⟨bandValue t m s i.val,by have := i.isLt; unfold bandValue;split_ifs <;> omega⟩
  invFun i := ⟨bandBack t m s i.val,by have := i.isLt; unfold bandBack;split_ifs <;> omega⟩
  left_inv i := by
    apply Fin.ext
    change bandBack t m s (bandValue t m s i.val)=i.val
    have := i.isLt
    unfold bandBack bandValue
    split_ifs <;> first | omega | (simp_all; omega)
  right_inv i := by
    apply Fin.ext
    change bandValue t m s (bandBack t m s i.val)=i.val
    have := i.isLt
    unfold bandBack bandValue
    split_ifs <;> first | omega | (simp_all; omega)

private theorem bandPerm_low (t m : ℕ) (s : Equiv.Perm (Fin m)) (i : Fin (t+m+m)) (h : i.val<t) :
    ((bandPerm t m s) i).val=t+m-1-i.val := by simp [bandPerm,bandValue,h]

private theorem bandPerm_middle (t m : ℕ) (s : Equiv.Perm (Fin m)) (i : Fin (t+m+m))
    (h0 : t ≤ i.val) (h1 : i.val<t+m) :
    ((bandPerm t m s) i).val=t+m+(s ⟨i.val-t,by omega⟩).val := by
  simp [bandPerm,bandValue,not_lt.mpr h0,show i.val-t<m by omega]

private theorem bandPerm_high (t m : ℕ) (s : Equiv.Perm (Fin m)) (i : Fin (t+m+m))
    (h : t+m ≤ i.val) : ((bandPerm t m s) i).val=t+m+m-1-i.val := by
  simp [bandPerm,bandValue,show ¬ i.val<t by omega,show ¬ i.val-t<m by omega]

private theorem band_square_first {t m : ℕ} (s : Equiv.Perm (Fin m)) (mt : m≤t)
    (i : Fin (t+m+m)) (h : i.val<m) :
    ((bandPerm t m s) ((bandPerm t m s) i)).val=t+m+(s ⟨m-1-i.val,by omega⟩).val := by
  have v := bandPerm_low t m s i (by omega)
  rw [bandPerm_middle t m s _ (by omega) (by omega)]
  have eq : ((⟨((bandPerm t m s) i).val-t,by omega⟩ : Fin m)) = ⟨m-1-i.val,by omega⟩ :=
    Fin.ext (show ((bandPerm t m s) i).val-t=m-1-i.val by omega)
  rw [eq]

private theorem band_square_second {t m : ℕ} (s : Equiv.Perm (Fin m))
    (i : Fin (t+m+m)) (h : m ≤ i.val) (ht : i.val<t) :
    ((bandPerm t m s) ((bandPerm t m s) i)).val=i.val := by
  have v := bandPerm_low t m s i ht
  rw [bandPerm_low t m s _ (by omega)]
  omega

private theorem band_square_third {t m : ℕ} (s : Equiv.Perm (Fin m))
    (i : Fin (t+m+m)) (h0 : t ≤ i.val) (h1 : i.val<t+m) :
    ((bandPerm t m s) ((bandPerm t m s) i)).val=m-1-(s ⟨i.val-t,by omega⟩).val := by
  have v := bandPerm_middle t m s i h0 h1
  rw [bandPerm_high t m s _ (by omega)]
  omega

private theorem band_square_last {t m : ℕ} (s : Equiv.Perm (Fin m)) (mt : m≤t)
    (i : Fin (t+m+m)) (h : t+m ≤ i.val) :
    ((bandPerm t m s) ((bandPerm t m s) i)).val=i.val-m := by
  have v := bandPerm_high t m s i h
  have := i.isLt
  rw [bandPerm_low t m s _ (by omega)]
  omega

/-- The middle label permutation must avoid both 312 and 231. -/
def Layered {m : ℕ} (s : Equiv.Perm (Fin m)) :=
  Avoids312 s ∧ ∀ i j k, i<j → j<k → ¬ (s k < s i ∧ s i < s j)
private theorem band_cases {t m : ℕ} (s : Equiv.Perm (Fin m)) (i : Fin (t+m+m)) :
    (i.val<t ∧ ((bandPerm t m s) i).val=t+m-1-i.val) ∨
    (∃ u : Fin m, i.val=t+u.val ∧ ((bandPerm t m s) i).val=t+m+(s u).val) ∨
    (t+m ≤ i.val ∧ ((bandPerm t m s) i).val=t+m+m-1-i.val) := by
  by_cases h : i.val<t
  · exact Or.inl ⟨h,bandPerm_low _ _ _ _ h⟩
  by_cases k : i.val<t+m
  · exact Or.inr (Or.inl ⟨⟨i.val-t,by omega⟩,by change i.val=t+(i.val-t);omega,
      bandPerm_middle _ _ _ _ (by omega) k⟩)
  exact Or.inr (Or.inr ⟨by omega,bandPerm_high _ _ _ _ (by omega)⟩)

private theorem square_cases {t m : ℕ} (s : Equiv.Perm (Fin m)) (mt : m≤t)
    (i : Fin (t+m+m)) :
    (∃ u : Fin m, i.val+u.val+1=m ∧ ((bandPerm t m s) ((bandPerm t m s) i)).val=t+m+(s u).val) ∨
    (m ≤ i.val ∧ i.val<t ∧ ((bandPerm t m s) ((bandPerm t m s) i)).val=i.val) ∨
    (∃ u : Fin m, i.val=t+u.val ∧ ((bandPerm t m s) ((bandPerm t m s) i)).val=m-1-(s u).val) ∨
    (t+m ≤ i.val ∧ ((bandPerm t m s) ((bandPerm t m s) i)).val=i.val-m) := by
  by_cases h : i.val<m
  · exact Or.inl ⟨⟨m-1-i.val,by omega⟩,by change i.val+(m-1-i.val)+1=m;omega,
      band_square_first s mt i h⟩
  by_cases k : i.val<t
  · exact Or.inr (Or.inl ⟨by omega,k,band_square_second _ _ (by omega) k⟩)
  by_cases e : i.val<t+m
  · exact Or.inr (Or.inr (Or.inl ⟨⟨i.val-t,by omega⟩,by change i.val=t+(i.val-t);omega,
      band_square_third _ _ (by omega) e⟩))
  exact Or.inr (Or.inr (Or.inr ⟨by omega,band_square_last _ mt _ (by omega)⟩))

set_option maxHeartbeats 1500000 in
theorem band_good_of_layered {t m : ℕ} (s : Equiv.Perm (Fin m)) (mt : m≤t) (hs : Layered s) :
    Good (bandPerm t m s) := by
  constructor
  · intro i j k h1 h2 bad
    change ((bandPerm t m s) j).val<((bandPerm t m s) k).val ∧
      ((bandPerm t m s) k).val<((bandPerm t m s) i).val at bad
    change i.val<j.val at h1
    change j.val<k.val at h2
    have := i.isLt; have := j.isLt; have := k.isLt
    rcases band_cases s i with ⟨_,_⟩|⟨u,_,_⟩|⟨_,_⟩ <;>
      rcases band_cases s j with ⟨_,_⟩|⟨v,_,_⟩|⟨_,_⟩ <;>
      rcases band_cases s k with ⟨_,_⟩|⟨w,_,_⟩|⟨_,_⟩ <;>
      first | omega | exact hs.1 u v w (by omega) (by omega) ⟨by omega,by omega⟩
  · intro i j k h1 h2 bad
    let p := bandPerm t m s
    change (p (p i)).val<(p (p k)).val ∧ (p (p k)).val<(p (p j)).val at bad
    dsimp only [p] at bad
    change i.val<j.val at h1
    change j.val<k.val at h2
    have := i.isLt; have := j.isLt; have := k.isLt
    rcases square_cases s mt i with ⟨u,_,_⟩|⟨_,_,_⟩|⟨u,_,_⟩|⟨_,_⟩ <;>
      rcases square_cases s mt j with ⟨v,_,_⟩|⟨_,_,_⟩|⟨v,_,_⟩|⟨_,_⟩ <;>
      rcases square_cases s mt k with ⟨w,_,_⟩|⟨_,_,_⟩|⟨w,_,_⟩|⟨_,_⟩ <;>
      first | omega | exact hs.1 u v w (by omega) (by omega) ⟨by omega,by omega⟩
            | exact hs.2 w v u (by omega) (by omega) ⟨by omega,by omega⟩

private def midIndex (t : ℕ) {m : ℕ} (i : Fin m) : Fin (t+m+m) := ⟨t+i.val,by omega⟩
private def revIndex (t : ℕ) {m : ℕ} (i : Fin m) : Fin (t+m+m) := ⟨m-1-i.val,by omega⟩

private theorem image_mid {t m : ℕ} (s : Equiv.Perm (Fin m)) (i : Fin m) :
    ((bandPerm t m s) (midIndex t i)).val=t+m+(s i).val := by
  rw [bandPerm_middle t m s _ (by change t ≤ t+i.val;omega) (by change t+i.val<t+m;omega)]
  have eq : ((⟨(midIndex t i).val-t,by change t+i.val-t<m;omega⟩ : Fin m))=i :=
    Fin.ext (show t+i.val-t=i.val by omega)
  rw [eq]

private theorem square_rev {t m : ℕ} (s : Equiv.Perm (Fin m)) (mt : m≤t) (i : Fin m) :
    ((bandPerm t m s) ((bandPerm t m s) (revIndex t i))).val=t+m+(s i).val := by
  rw [band_square_first s mt _ (by change m-1-i.val<m;omega)]
  have eq : ((⟨m-1-(revIndex t i).val,by change m-1-(m-1-i.val)<m;omega⟩ : Fin m))=i :=
    Fin.ext (show m-1-(m-1-i.val)=i.val by omega)
  rw [eq]

theorem band_good_iff {t m : ℕ} (s : Equiv.Perm (Fin m)) (mt : m≤t) :
    Good (bandPerm t m s) ↔ Layered s := by
  refine ⟨?_,band_good_of_layered s mt⟩
  intro hp
  constructor
  · intro i j k ij jk bad
    apply hp.1 (midIndex t i) (midIndex t j) (midIndex t k)
      (show t+i.val<t+j.val by omega) (show t+j.val<t+k.val by omega)
    change ((bandPerm t m s) _).val<_ ∧ ((bandPerm t m s) _).val<_
    simp only [image_mid]
    omega
  · intro i j k ij jk bad
    apply hp.2 (revIndex t k) (revIndex t j) (revIndex t i)
      (show m-1-k.val<m-1-j.val by omega) (show m-1-j.val<m-1-i.val by omega)
    change ((bandPerm t m s) ((bandPerm t m s) _)).val<_ ∧ ((bandPerm t m s) ((bandPerm t m s) _)).val<_
    simp only [square_rev s mt]
    omega

private theorem layered_directSum_iff {m n : ℕ} (p : Equiv.Perm (Fin m)) (q : Equiv.Perm (Fin n)) :
    Layered (directSum p q) ↔ Layered p ∧ Layered q := by
  unfold Layered
  rw [avoid312_sum]
  simp only [Fin.forall_fin_add,directSum_left,directSum_right,castAdd_lt,
    Fin.natAdd_lt_natAdd_iff,left_lt_right,not_lt_of_ge (le_of_lt (left_lt_right _ _))]
  aesop

private theorem layered_last_zero {m : ℕ} (p : Equiv.Perm (Fin (m+1)))
    (hp : Layered p) (hl : p (Fin.last m)=0) : p=Fin.revPerm := by
  have anti : StrictAnti p := by
    intro i j ij
    by_contra! nlt
    have inc := nlt.lt_of_ne fun h => ij.ne (p.injective h)
    have jn : j≠Fin.last m := by
      intro en
      rw [en,hl] at inc
      exact (Fin.zero_le _).not_gt inc
    have nz : 0<p i := (Fin.zero_le _).lt_of_ne (fun e =>
      (ij.trans ((Fin.le_last _).lt_of_ne jn)).ne (p.injective (e.symm.trans hl.symm)))
    exact hp.2 i j (Fin.last m) ij ((Fin.le_last _).lt_of_ne jn) ⟨hl ▸ nz,inc⟩
  have idr := (Fin.rev_strictAnti.comp anti).eq_id
  exact Equiv.ext fun i => Fin.rev_inj.mp (by
    simpa only [Fin.rev_rev,Function.comp_apply,id_eq,Fin.revPerm_apply] using congrFun idr i)

private theorem layered_step (N m t : ℕ) (len : N=m+1+t) (p : Equiv.Perm (Fin N)) (hp : Layered p)
    (j : Fin N) (jm : j.val=m) (jz : (p j).val=0)
    (ih : ∀ q : Equiv.Perm (Fin t), Layered q → Tail q) : Tail p := by
  subst N
  let : NeZero (m+1+t) := ⟨by omega⟩
  have cut := minimum_is_cut hp.1 (show p j=0 from Fin.ext jz)
  have hcut (u : Fin (m+1+t)) : (p u).val<m+1 ↔ u.val<m+1 := by
    have order := cut u
    change (p u).val ≤ j.val ↔ u.val ≤ j.val at order
    omega
  obtain ⟨⟨u,v⟩,join,_⟩ := split_at_boundary p hcut
  change directSum u v=p at join
  rw [←join] at hp ⊢
  obtain ⟨uh,vh⟩ := (layered_directSum_iff u v).mp hp
  have je : j=(Fin.last m).castAdd t := Fin.ext jm
  rw [je,←join,directSum_left] at jz
  have ur := layered_last_zero u uh (Fin.ext jz)
  apply (tail_directSum_iff u v).mpr
  exact ⟨⟨uh.1,fun i => by rw [ur];exact Fin.rev_rev i⟩,ih v vh⟩

theorem layered_iff_involution {N : ℕ} (p : Equiv.Perm (Fin N)) : Layered p ↔ Tail p := by
  constructor
  · intro h
    induction N using Nat.strong_induction_on with
    | h N ih =>
      cases N with
      | zero => exact ⟨h.1,fun i => Fin.elim0 i⟩
      | succ n =>
        let j := p.symm 0
        apply layered_step _ j.val (n-j.val) (by have := j.isLt;omega) p h j rfl
          (show (p (p.symm 0)).val=0 by simp)
        exact ih _ (by omega)
  · rintro ⟨h,inv⟩
    refine ⟨h,?_⟩
    intro i j k ij jk bad
    apply h (p k) (p i) (p j) bad.1 bad.2
    simpa only [inv] using And.intro ij jk

private def firstIndex {N : ℕ} (h : 0<N) : Fin N := ⟨0,h⟩
private def lastIndex {N : ℕ} (h : 0<N) : Fin N := ⟨N-1,by omega⟩

/-- Actual high-first components at a fixed first entry and deck size. The
first and last labels are zero-based in the two value equations. -/
def Corridor (t m : ℕ) (ht : 0<t) := {p : Equiv.Perm (Fin (t+m+m)) //
  Good p ∧ (p (firstIndex (by omega))).val=t+m-1 ∧ (p (lastIndex (by omega))).val=0}

private theorem band_observations (N t m : ℕ) (ht : 0<t) (mt : m≤t) (len : N=t+m+m)
    (p : Equiv.Perm (Fin N)) (hp : Good p) (hf : (p (firstIndex (by omega))).val=t+m-1)
    (hl : (p (lastIndex (by omega))).val=0) :
    (∀ i : Fin N, (p i).val<t+m ↔ i.val<t ∨ t+m ≤ i.val) ∧
    (∀ i : Fin N, i.val<t → (p i).val=t+m-1-i.val) ∧
    (∀ i : Fin N, t+m ≤ i.val → (p i).val=t+m+m-1-i.val) := by
  cases N with
  | zero => omega
  | succ n =>
    change (p 0).val=t+m-1 at hf
    have ending : p (Fin.last n)=0 := Fin.ext hl
    have mval : n-(p 0).val=m := by omega
    have aval : (p 0).val+1=t+m := by omega
    obtain ⟨low,first,last⟩ := high_first_bands hp ending (by omega)
    refine ⟨fun i => ?_,fun i h => ?_,fun i h => ?_⟩
    · have eq := low i
      change ((p i).val ≤ (p 0).val) ↔ _ at eq
      omega
    · have q := first i (by omega)
      omega
    · have q := last i (by omega)
      omega

private noncomputable def intoCorridor {m t : ℕ} (ht : 0<t) (mt : m≤t) (s : TailDeck m) :
    Corridor t m ht := by
  let p := bandPerm t m s.val
  have good := band_good_of_layered s.val mt ((layered_iff_involution _).mpr s.property)
  refine ⟨p,good,?_,?_⟩
  · simpa only [firstIndex,Nat.sub_zero] using bandPerm_low t m s.val (firstIndex (by omega)) ht
  · by_cases no : m=0
    · subst m
      rw [show (p (lastIndex _)).val=t+0-1-(lastIndex (N:=t+0+0) (by omega)).val from
        bandPerm_low _ _ _ _ (by change t+0+0-1<t;omega)]
      change t+0-1-(t+0+0-1)=0
      omega
    · exact (bandPerm_high _ _ _ _ (show t+m ≤ t+m+m-1 by omega)).trans (Nat.sub_self _)

theorem intoCorridor_bijective {m t : ℕ} (ht : 0<t) (mt : m≤t) :
    Function.Bijective (intoCorridor ht mt : TailDeck m → Corridor t m ht) := by
  constructor
  · intro s r eq
    have eqp : bandPerm t m s.val=bandPerm t m r.val :=
      congrArg (fun p : Corridor t m ht => p.val) eq
    apply Subtype.ext
    apply Equiv.ext
    intro i
    have j := congrArg (fun p : Equiv.Perm (Fin (t+m+m)) => (p (midIndex t i)).val) eqp
    simp only [image_mid] at j
    exact Fin.ext (Nat.add_left_cancel j)
  · rintro ⟨p,hp,head,ending⟩
    obtain ⟨bands,first,last⟩ := band_observations _ t m ht mt rfl p hp head ending
    let f (u : Fin m) : Fin m := ⟨(p (midIndex t u)).val-(t+m),by
      have := (p (midIndex t u)).isLt;have := u.isLt;omega⟩
    have ge (i : Fin m) : t+m ≤ (p (midIndex t i)).val := by
      by_contra! lt
      have cut := (bands (midIndex t i)).mp lt
      change t+i.val<t ∨ t+m ≤ t+i.val at cut
      omega
    have inj : Function.Injective f := by
      intro i j e
      have ei := congrArg Fin.val e
      change (p (midIndex t i)).val-(t+m)=(p (midIndex t j)).val-(t+m) at ei
      have a := ge i;have b := ge j
      have eq : midIndex t i=midIndex t j := p.injective (Fin.ext (by omega))
      have ij := congrArg Fin.val eq
      change t+i.val=t+j.val at ij
      exact Fin.ext (by omega)
    let s := Equiv.ofBijective f ⟨inj,Finite.surjective_of_injective inj⟩
    have eqp : bandPerm t m s=p := by
      apply Equiv.ext
      intro i
      apply Fin.ext
      by_cases hi : i.val<t
      · rw [bandPerm_low _ _ _ _ hi,first i hi]
      by_cases hg : i.val<t+m
      · let u : Fin m := ⟨i.val-t,by omega⟩
        have eqi : midIndex t u=i := Fin.ext (show t+(i.val-t)=i.val by omega)
        rw [←eqi,image_mid]
        change t+m+((p (midIndex t u)).val-(t+m))=(p (midIndex t u)).val
        have := ge u
        omega
      · rw [bandPerm_high _ _ _ _ (by omega),last i (by omega)]
    have sgood := (band_good_iff s mt).mp (eqp ▸ hp)
    exact ⟨⟨s,(layered_iff_involution _).mp sgood⟩,Subtype.ext eqp⟩

theorem corridor_count (t m : ℕ) (ht : 0<t) (mt : m≤t) :
    Nat.card (Corridor t m ht)=2^(m-1) := by
  rw [Nat.card_congr (Equiv.ofBijective _ (intoCorridor_bijective ht mt)).symm]
  cases m with
  | zero => simpa using tail_empty
  | succ k => simpa using tail_count k

/-- Fix the first card, in the usual one-based notation, and require the
last card to be one. The two positions exist exactly on a nonempty deck. -/
def FirstClass (N a : ℕ) := {p : Equiv.Perm (Fin N) // Good p ∧ ∃ pos : 0<N,
  (p (lastIndex pos)).val=0 ∧ (p (firstIndex pos)).val+1=a}

private theorem firstClass_eq_corridor {t m : ℕ} (ht : 0<t) :
    FirstClass (t+m+m) (t+m)=Corridor t m ht := by
  unfold FirstClass Corridor
  congr 1
  funext p
  apply propext
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨pos,endp,first⟩
    exact ⟨by omega,endp⟩
  · rintro ⟨first,endp⟩
    exact ⟨by omega,endp,by omega⟩

theorem high_first_count {N a : ℕ} (ha : 0<a) (hn : a≤N) (hi : 2*(N-a)≤a) :
    Nat.card (FirstClass N a)=2^(N-a-1) := by
  let m := N-a
  let t := a-m
  have mt : m≤t := by dsimp [m,t]; omega
  have ht : 0<t := by dsimp [m,t];omega
  have merge : t+m=a := by dsimp [t,m];omega
  have size : t+m+m=N := by dsimp [t,m];omega
  calc
    Nat.card (FirstClass N a)=Nat.card (FirstClass (t+m+m) (t+m)) := by rw [size,merge]
    _=Nat.card (Corridor t m ht) := by rw [firstClass_eq_corridor ht]
    _=_ := corridor_count t m ht mt

/-- Every odd first entry, at every possible deck size, is counted exactly. -/
theorem odd_first_count (b m : ℕ) :
    Nat.card (FirstClass (2*b+1+m) (2*b+1)) =
      if m≤b then 2^(m-1) else 0 := by
  split
  · rename_i pos
    simpa using high_first_count (N:=2*b+1+m) (a:=2*b+1) (by omega) (by omega) (by omega)
  · rename_i neg
    let N := 2*b+1+m
    have empty (N' : ℕ) (len : N'=N) (p : FirstClass N' (2*b+1)) : False := by
      cases N' with
      | zero => obtain ⟨pos,_⟩ := p.property.2;omega
      | succ n =>
        obtain ⟨pos,ending,first⟩ := p.property.2
        change (p.val 0).val+1=2*b+1 at first
        have bound := odd_first_size_bound p.property.1 (show p.val (Fin.last n)=0 from Fin.ext ending)
          (by omega)
        change n+1=2*b+1+m at len
        omega
    let : IsEmpty (FirstClass (2*b+1+m) (2*b+1)) := ⟨empty _ rfl⟩
    exact Nat.card_of_isEmpty

private theorem prefix_small_rank {n : ℕ} (p : Equiv.Perm (Fin (n+1))) (hp : Avoids312 p)
    (t : ℕ) (sm : ∀ i : Fin (n+1), i.val<t → p i ≤ p 0) (i : Fin (n+1)) (hi : i.val<t) :
    (p i).val=(p 0).val-i.val := by
  have lo := sm i hi
  have card := filter_perm_card p (Finset.Iio i) (Finset.Ioc (p i) (p 0)) (by
    intro j
    rw [Finset.mem_Iio,Finset.mem_Ioc]
    constructor
    · intro ji
      exact ⟨low_values_decrease hp ji lo,sm j (lt_trans ji hi)⟩
    · rintro ⟨lt,low⟩
      by_contra! ij
      rcases ij.eq_or_lt with e|e
      · subst j;exact lt.false
      · exact lt.asymm (low_values_decrease hp e low))
  rw [Fin.card_Iio,Fin.card_Ioc] at card
  change (p i).val ≤ (p 0).val at lo
  omega

/-- Above the high-first range the first letter is necessarily even. The
first half of the low labels are consecutive at the left. The remaining
low positions are all after the first 2b sites and in the final 2b sites. -/
theorem long_first_geometry {n : ℕ} {p : Equiv.Perm (Fin (n+1))} (hp : Good p)
    (ending : p (Fin.last n)=0) (long : (p 0).val+1 < 2*(n-(p 0).val)) :
    ∃ b : ℕ, 0<b ∧ (p 0).val+1=2*b ∧
      (∀ i : Fin (n+1), i.val<b → (p i).val=2*b-1-i.val) ∧
      (∀ i : Fin (n+1), b ≤ i.val → p i ≤ p 0 → 2*b ≤ i.val ∧ n-(p 0).val ≤ i.val) ∧
      (∀ i : Fin (n+1), p i ≤ p 0 → (b ≤ i.val ↔ (p i).val<b)) := by
  classical
  let b := (smallHead p).card
  obtain ⟨overlap,front⟩ := first_entry_overlap hp ending
  change (p 0).val+1=b+min b (n-(p 0).val) at overlap
  have aval : (p 0).val+1=2*b := by omega
  have bp : 0<b := by omega
  have sm (i : Fin (n+1)) (v : i.val<b) : p i ≤ p 0 := ((front i).mpr v).2
  have head (i : Fin (n+1)) (v : i.val<b) : (p i).val=2*b-1-i.val := by
    have got := prefix_small_rank p hp.1 b sm i v
    omega
  refine ⟨b,bp,aval,head,?_,?_⟩
  · intro i hi lo
    have high : p 0 < i := lt_of_not_ge fun ne => hi.not_gt ((front i).mp ⟨ne,lo⟩)
    have up := crossing_preimage hp.1 (lo.trans_lt high)
    have tail := (square_low_suffix hp ending (p.symm i)).mp (by simpa using lo)
    exact ⟨by change (p 0).val < i.val at high;omega,tail.trans up.le⟩
  · intro i lo
    constructor
    · intro ib
      by_contra! fl
      let j : Fin (n+1) := ⟨2*b-1-(p i).val,by
        have := (p 0).isLt;change (p i).val ≤ (p 0).val at lo;omega⟩
      have jb : j.val<b := by dsimp [j];omega
      have val := head j jb
      have ij : i=j := p.injective (Fin.ext (by
        change (p j).val=2*b-1-(2*b-1-(p i).val) at val
        change (p i).val ≤ (p 0).val at lo
        omega))
      exact ib.not_gt (ij ▸ jb)
    · intro value
      by_contra! small
      have := head i small
      omega

private theorem upper_set {N : ℕ} (S : Finset (Fin N))
    (up : ∀ ⦃x y : Fin N⦄, x ≤ y → x ∈ S → y ∈ S) (i : Fin N) :
    i ∈ S ↔ N-S.card ≤ i.val := by
  classical
  let T := Finset.univ \ S
  have lm ⦃x y : Fin N⦄ (h : x≤y) (hy : y ∈ T) : x ∈ T := by
    simp only [T,Finset.mem_sdiff,Finset.mem_univ,true_and] at *
    exact fun hx => hy (up h hx)
  have test := initial_set T lm i
  have cr : T.card=N-S.card := by simp [T,Finset.card_sdiff_of_subset]
  rw [cr] at test
  simp only [T,Finset.mem_sdiff,Finset.mem_univ,true_and] at test
  exact ⟨fun a => le_of_not_gt (fun b => (test.mpr b) a),
    fun a => by_contra fun b => a.not_gt (test.mp b)⟩

/-- For a low entry, the entries to its right that exceed it are exactly
the largest r labels of the deck, where r is their number. -/
theorem maximum_tail_after_low {n : ℕ} (p : Equiv.Perm (Fin (n+1))) (hp : Avoids312 p)
    (i : Fin (n+1)) (low : p i ≤ p 0) :
    ∃ r : ℕ, i.val+(p i).val+r=n ∧
      ∀ j : Fin (n+1), (i<j ∧ p i<p j) ↔ n+1-r ≤ (p j).val := by
  classical
  let S := Finset.univ.filter fun y : Fin (n+1) => i<p.symm y ∧ p i<y
  have mem (y : Fin (n+1)) : y ∈ S ↔ i<p.symm y ∧ p i<y := by simp [S]
  have up ⦃x y : Fin (n+1)⦄ (xy : x≤y) (hx : x ∈ S) : y ∈ S := by
    obtain ⟨early,above⟩ := (mem x).mp hx
    apply (mem y).mpr
    refine ⟨?_,above.trans_le xy⟩
    rcases xy.eq_or_lt with e|e
    · rwa [←e]
    by_contra! pos
    have lt : p.symm y < i := pos.lt_of_ne (fun eq => by
      have im := congrArg p eq
      simp only [p.apply_symm_apply] at im
      exact (above.trans e).ne im.symm)
    exact hp (p.symm y) i (p.symm x) lt early (by simpa using And.intro above e)
  have threshold (j : Fin (n+1)) : (i<j ∧ p i<p j) ↔ n+1-S.card ≤ (p j).val := by
    have eq := (mem (p j)).symm.trans (upper_set S up (p j))
    simpa only [p.symm_apply_apply] using eq
  refine ⟨S.card,?_,threshold⟩
  let A := Finset.Iio (p i)
  have eq : (Finset.Ioi i).image p=A∪S := by
    ext y
    rw [Finset.mem_image,Finset.mem_union,mem]
    constructor
    · rintro ⟨j,hj,rfl⟩
      by_cases h : p j < p i
      · exact Or.inl (Finset.mem_Iio.mpr h)
      · exact Or.inr ⟨by simpa using (Finset.mem_Ioi.mp hj),
          (le_of_not_gt h).lt_of_ne (fun e => (Finset.mem_Ioi.mp hj).ne (p.injective e))⟩
    · rintro (h|h)
      · have val : p (p.symm y)<p i := by simpa using (Finset.mem_Iio.mp h)
        have ij : i<p.symm y := by
          by_contra! ji
          rcases ji.eq_or_lt with e|e
          · rw [e] at val;exact val.false
          · exact val.asymm (low_values_decrease hp e low)
        exact ⟨_,Finset.mem_Ioi.mpr ij,p.apply_symm_apply _⟩
      · exact ⟨_,Finset.mem_Ioi.mpr h.1,p.apply_symm_apply _⟩
  have dj : Disjoint A S := Finset.disjoint_left.mpr fun _ h k =>
    (Finset.mem_Iio.mp h).asymm ((mem _).mp k).2
  have cr := congrArg Finset.card eq
  rw [Finset.card_image_of_injective _ p.injective,Fin.card_Ioi,Finset.card_union_of_disjoint dj] at cr
  change n+1-1-i.val=(Finset.Iio (p i)).card+S.card at cr
  rw [Fin.card_Iio] at cr
  have := i.isLt
  omega

/-- In a long component all entries above the first of its remaining b low
cards are either old high labels before that card, or the r new global maxima
after it. The final r positions hold low entries and r<b. -/
theorem shortened_end_geometry {n : ℕ} {p : Equiv.Perm (Fin (n+1))} (hp : Good p)
    (ending : p (Fin.last n)=0) (long : (p 0).val+1 < 2*(n-(p 0).val)) :
    ∃ (b r : ℕ) (i : Fin (n+1)), 0<b ∧ (p 0).val+1=2*b ∧
      (p i).val=b-1 ∧ 2*b ≤ i.val ∧ i.val+b+r=n+1 ∧ r<b ∧
      (∀ j : Fin (n+1), (i<j ∧ b ≤ (p j).val) ↔ i.val+b ≤ (p j).val) ∧
      (∀ k : Fin (n+1), i.val+b ≤ k.val → (p k).val<b) ∧
      (∀ j : Fin (n+1), (p j).val<b → i≤j) := by
  classical
  obtain ⟨b,bp,first,head,positions,lowRanks⟩ := long_first_geometry hp ending long
  let v : Fin (n+1) := ⟨b-1,by have := (p 0).isLt;omega⟩
  let i := p.symm v
  have iv : (p i).val=b-1 := congrArg Fin.val (p.apply_symm_apply v)
  have il : p i ≤ p 0 := by change (p i).val ≤ (p 0).val;omega
  have ib := (lowRanks i il).mpr (show (p i).val<b by omega)
  obtain ⟨iw,it⟩ := positions i ib il
  obtain ⟨r,count,test⟩ := maximum_tail_after_low p hp.1 i il
  have dim : i.val+b+r=n+1 := by omega
  have marks (j : Fin (n+1)) : (i<j ∧ b ≤ (p j).val) ↔ i.val+b ≤ (p j).val := by
    have orig := test j
    change (i.val<j.val ∧ (p i).val<(p j).val) ↔ _ at orig
    change (i.val<j.val ∧ _) ↔ _
    omega
  have last (k : Fin (n+1)) (km : i.val+b ≤ k.val) : (p k).val<b := by
    obtain ⟨ij,_⟩ := (marks (p.symm k)).mpr (by simpa using km)
    have low : p k ≤ p 0 := by
      have q := (square_low_suffix hp ending (p.symm k)).mpr (it.trans ij.le)
      simpa only [p.apply_symm_apply] using q
    exact (lowRanks k low).mp (by omega)
  have small : r<b := by
    by_cases ex : r=0
    · omega
    let k : Fin (n+1) := ⟨i.val+b,by omega⟩
    have sub : (Finset.Ici k).image p ⊆ Finset.Iio (p i) := by
      intro z hz
      obtain ⟨j,ge,rfl⟩ := Finset.mem_image.mp hz
      have cut : k ≤ j := Finset.mem_Ici.mp ge
      change i.val+b ≤ j.val at cut
      have val := last j cut
      have low : p j ≤ p 0 := by change (p j).val ≤ (p 0).val;omega
      exact Finset.mem_Iio.mpr (low_values_decrease hp.1 (show i.val<j.val by omega) low)
    have card := Finset.card_le_card sub
    rw [Finset.card_image_of_injective _ p.injective,Fin.card_Ici,Fin.card_Iio] at card
    change n+1-(i.val+b) ≤ (p i).val at card
    omega
  refine ⟨b,r,i,bp,first,iv,iw,dim,small,marks,last,?_⟩
  intro j vj
  by_contra! early
  have below := low_values_decrease hp.1 early il
  change (p i).val<(p j).val at below
  omega

/-- The b entries immediately before the shorter ending are precisely the
next b larger labels. They induce the terminal order used by the ending
insertion. This remains true when the deleted maximum set is empty. -/
theorem terminal_order_block {n b r : ℕ} {p : Equiv.Perm (Fin (n+1))} (hp : Good p)
    (ending : p (Fin.last n)=0) (long : (p 0).val+1 < 2*(n-(p 0).val))
    (i : Fin (n+1)) (_bp : 0<b) (first : (p 0).val+1=2*b)
    (iv : (p i).val=b-1) (iw : 2*b ≤ i.val) (dim : i.val+b+r=n+1) (small : r<b)
    (marks : ∀ j : Fin (n+1), (i<j ∧ b ≤ (p j).val) ↔ i.val+b ≤ (p j).val)
    (early : ∀ j : Fin (n+1), (p j).val<b → i≤j) :
    ∀ j : Fin (n+1), i.val ≤ (p j).val ∧ (p j).val< i.val+b ↔ i.val-b ≤ j.val ∧ j< i := by
  classical
  let S := Finset.univ.filter (fun x : Fin (n+1) => x< i ∧ p x< i)
  have mem (x : Fin (n+1)) : x∈S ↔ x< i ∧ p x< i := by simp [S]
  let bi : Fin (n+1) := ⟨b,by omega⟩
  have cr : S.card=i.val-b := by
    rw [filter_perm_card p S (Finset.Ico bi i) ?_,Fin.card_Ico]
    intro x
    rw [mem,Finset.mem_Ico]
    change (x.val< i.val ∧ (p x).val< i.val) ↔ b ≤ (p x).val ∧ (p x).val< i.val
    constructor
    · rintro ⟨before,less⟩
      exact ⟨le_of_not_gt (fun low => (early x low).not_gt before),less⟩
    · rintro ⟨big,less⟩
      have no := (marks x).not.mpr (show ¬ i.val+b ≤ (p x).val by omega)
      have ne : x≠i := by rintro rfl;omega
      exact ⟨lt_of_not_ge (fun ge => no ⟨ge.lt_of_ne (fun e => ne (Fin.ext e.symm)),big⟩),less⟩
  let v := p.symm i
  have earlierPos : v< i := by
    have val : (p v).val=i.val := congrArg Fin.val (p.apply_symm_apply i)
    have no := (marks v).not.mpr (show ¬ i.val+b ≤ (p v).val by omega)
    have noeq : v≠i := by rintro e;rw [e] at val;omega
    exact lt_of_not_ge (fun ge => no ⟨ge.lt_of_ne noeq.symm,by omega⟩)
  have threshold := (square_low_suffix hp ending v).mp (show p (p v) ≤ p 0 by
    rw [show p v=i from p.apply_symm_apply _]; change (p i).val ≤ (p 0).val;omega)
  have lowpos_before (k : Fin (n+1)) (ki : k< i) (pk : p k< i) : k<v := by
    by_contra! before
    have sq : p (p k) ≤ p 0 := (square_low_suffix hp ending k).mpr (threshold.trans before)
    have no : ¬ (p k).val<b := fun yes => ki.not_ge (early k yes)
    obtain ⟨k0,_,kid,_,_,lo⟩ := long_first_geometry hp ending long
    have kk : k0=b := by omega
    have vlow := (lo (p k) sq).mp (show k0 ≤ (p k).val by omega)
    exact pk.not_ge (early _ (by simpa [kk] using vlow))
  have lower ⦃x y : Fin (n+1)⦄ (xy : x≤y) (hy : y∈S) : x∈S := by
    obtain ⟨yi,py⟩ := (mem y).mp hy
    apply (mem x).mpr
    refine ⟨xy.trans_lt yi,?_⟩
    by_contra! bad
    have yy := lowpos_before y yi py
    have xv : x<v := xy.trans_lt yy
    have ne : p x≠i := fun e => xv.ne (p.injective (e.trans (p.apply_symm_apply _).symm))
    have greater := bad.lt_of_ne ne.symm
    have xx := xy.lt_of_ne (fun eq => by subst x;exact py.not_ge bad)
    exact hp.1 x y v xx yy (by simpa [v] using And.intro py greater)
  intro j
  have order := (mem j).symm.trans (initial_set S lower j)
  rw [cr] at order
  have no := marks j
  change (j.val< i.val ∧ (p j).val< i.val) ↔ j.val< i.val-b at order
  change (i.val<j.val ∧ _) ↔ _ at no
  have eq : i.val=j.val → (p j).val=b-1 := fun e => by rw [←(Fin.ext e)];exact iv
  change _ ↔ _ ∧ j.val< i.val
  omega

/-- The data recovered before re-inserting the r largest labels. All fields
are forced for the long component by its first card and its low-card positions. -/
structure Ending {n : ℕ} (p : Equiv.Perm (Fin (n+1))) where
  b : ℕ
  r : ℕ
  cut : Fin (n+1)
  positive : 0 < b
  first : (p 0).val+1=2*b
  cutValue : (p cut).val=b-1
  cutLarge : 2*b ≤ cut.val
  size_eq : cut.val+b+r=n+1
  short : r<b
  marks : ∀ j : Fin (n+1), (cut<j ∧ b ≤ (p j).val) ↔ cut.val+b ≤ (p j).val
  finalLow : ∀ j : Fin (n+1), cut.val+b ≤ j.val → (p j).val<b
  beforeLow : ∀ j : Fin (n+1), (p j).val<b → cut≤j
  block : ∀ j : Fin (n+1), cut.val ≤ (p j).val ∧ (p j).val<cut.val+b ↔
    cut.val-b ≤ j.val ∧ j<cut

theorem has_ending {n : ℕ} {p : Equiv.Perm (Fin (n+1))} (hp : Good p)
    (ending : p (Fin.last n)=0) (long : (p 0).val+1 < 2*(n-(p 0).val)) : Nonempty (Ending p) := by
  obtain ⟨b,r,i,bp,first,iv,iw,dim,short,marks,last,early⟩ := shortened_end_geometry hp ending long
  exact ⟨⟨b,r,i,bp,first,iv,iw,dim,short,marks,last,early,
    terminal_order_block hp ending long i bp first iv iw dim short marks early⟩⟩

namespace Ending
variable {n : ℕ} {p : Equiv.Perm (Fin (n+1))}

def slot (a : Ending p) (k : Fin a.b) : Fin (n+1) :=
  ⟨a.cut.val-a.b+k.val,by have := a.size_eq; have := a.cutLarge;have := k.isLt;omega⟩

private theorem slot_mem (a : Ending p) (k : Fin a.b) :
    a.cut.val ≤ (p (a.slot k)).val ∧ (p (a.slot k)).val<a.cut.val+a.b := by
  apply (a.block _).mpr
  change _ ≤ a.cut.val-a.b+k.val ∧ a.cut.val-a.b+k.val<a.cut.val
  have := a.cutLarge
  omega

/-- The terminal b labels in the retained prefix, standardized to Fin b. -/
noncomputable def order (a : Ending p) : Equiv.Perm (Fin a.b) := by
  let f (k : Fin a.b) : Fin a.b := ⟨(p (a.slot k)).val-a.cut.val,by have := a.slot_mem k;omega⟩
  have inj : Function.Injective f := by
    intro u v eq
    have vals := congrArg Fin.val eq
    change (p (a.slot u)).val-a.cut.val=(p (a.slot v)).val-a.cut.val at vals
    have := a.slot_mem u; have := a.slot_mem v
    have same : a.slot u=a.slot v := p.injective (Fin.ext (by omega))
    have eqv := congrArg Fin.val same
    change a.cut.val-a.b+u.val=a.cut.val-a.b+v.val at eqv
    exact Fin.ext (by omega)
  exact Equiv.ofBijective f ⟨inj,Finite.surjective_of_injective inj⟩

theorem order_read (a : Ending p) (k : Fin a.b) :
    (p (a.slot k)).val=a.cut.val+(a.order k).val := by
  have := a.slot_mem k
  change (p _).val=a.cut.val+((p _).val-a.cut.val)
  omega

private theorem square_maxima (a : Ending p) (hp : Good p) (hl : p (Fin.last n)=0) (j : Fin (n+1)) :
    a.cut.val+a.b ≤ (p (p j)).val ↔ a.cut.val-a.b ≤ j.val ∧ j.val<a.cut.val-a.b+a.r := by
  have large := a.cutLarge;have pos := a.positive;have dim := a.size_eq; have fst := a.first
  have rb := a.short;have cutval := a.cutValue
  have su := square_low_suffix hp hl j
  change (p (p j)).val ≤ (p 0).val ↔ _ at su
  have mm := a.marks (p j)
  change (a.cut.val<(p j).val ∧ _) ↔ _ at mm
  have bl := a.block j
  change (_ ∧ _) ↔ _ ∧ j.val<a.cut.val at bl
  have endLow := a.finalLow (p j)
  have eq : (p j).val=a.cut.val → (p (p j)).val=a.b-1 :=
    fun e => (Fin.ext e : p j=a.cut) ▸ a.cutValue
  omega

def within (a : Ending p) (k : Fin a.r) : Fin a.b := ⟨k.val, k.isLt.trans a.short⟩

/-- The r retained inputs map under the square to the r maxima in increasing
order. This is the actual-value part of the ending insertion formula. -/
theorem square_selected (a : Ending p) (hp : Good p) (hl : p (Fin.last n)=0) (k : Fin a.r) :
    (p (p (a.slot (a.within k)))).val=a.cut.val+a.b+k.val := by
  let idx (u : Fin a.r) := a.slot (a.within u)
  have idxv (u : Fin a.r) : (idx u).val=a.cut.val-a.b+u.val := rfl
  have low (u : Fin a.r) : a.cut.val+a.b ≤ (p (p (idx u))).val := by
    apply (a.square_maxima hp hl _).mpr
    rw [idxv];omega
  have zero : (p (p 0)).val < a.cut.val+a.b := by
    have z := (a.square_maxima hp hl 0).not.mpr
    have cut := a.cutLarge;have b := a.positive
    exact lt_of_not_ge (z (by change ¬ (a.cut.val-a.b ≤ 0 ∧ _);omega))
  let f (u : Fin a.r) : Fin a.r := ⟨(p (p (idx u))).val-(a.cut.val+a.b),by
    have := a.size_eq;have := (p (p (idx u))).isLt;have := u.isLt;omega⟩
  have mono : StrictMono f := by
    intro u v uv
    have tij : idx u < idx v := show a.cut.val-a.b+u.val<a.cut.val-a.b+v.val by omega
    have first : 0 < idx u := by change 0<a.cut.val-a.b+u.val;have := a.cutLarge;have := a.positive;omega
    have diff := (p.injective.comp p.injective).ne tij.ne
    have up : p (p (idx u)) < p (p (idx v)) := by
      by_contra! neg
      exact hp.2 0 (idx u) (idx v) first tij
        ⟨show (p (p 0)).val<(p (p (idx v))).val from zero.trans_le (low v),neg.lt_of_ne diff.symm⟩
    have uL := low u;have vL := low v
    change (p (p (idx u))).val-(a.cut.val+a.b)<(p (p (idx v))).val-(a.cut.val+a.b)
    change (p (p (idx u))).val<(p (p (idx v))).val at up
    omega
  have eq := congrArg Fin.val (congrFun mono.eq_id k)
  change (p (p (idx k))).val-(a.cut.val+a.b)=k.val at eq
  have bound := low k
  change (p (p (idx k))).val=a.cut.val+a.b+k.val
  omega

theorem selected_order_nonzero (a : Ending p) (hp : Good p) (hl : p (Fin.last n)=0) (k : Fin a.r) :
    0<(a.order (a.within k)).val := by
  have val := a.order_read (a.within k)
  have lim := a.square_selected hp hl k
  have cutv := a.cutValue
  by_contra! hi
  have eq : p (a.slot (a.within k))=a.cut := Fin.ext (by omega)
  rw [eq] at lim
  have := a.positive
  omega

theorem selected_order_avoids231 (a : Ending p) (hp : Good p) (hl : p (Fin.last n)=0) :
    ∀ u v w : Fin a.r, u<v → v<w → ¬(a.order (a.within w)<a.order (a.within u) ∧
      a.order (a.within u)<a.order (a.within v)) := by
  intro u v w uv vw bad
  let k (v : Fin a.r) := p (a.slot (a.within v))
  have ix (j : Fin a.r) : (k j).val=a.cut.val+(a.order (a.within j)).val := a.order_read _
  have vx (j : Fin a.r) : (p (k j)).val=a.cut.val+a.b+j.val := a.square_selected hp hl _
  apply hp.1 (k w) (k u) (k v)
  · change (k w).val<(k u).val
    rw [ix,ix]
    exact Nat.add_lt_add_left bad.1 _
  · change (k u).val<(k v).val
    rw [ix,ix]
    exact Nat.add_lt_add_left bad.2 _
  · change (p (k u)).val<(p (k v)).val ∧ (p (k v)).val<(p (k w)).val
    rw [vx,vx,vx]
    omega

end Ending

private theorem compare_ext {N : ℕ} {p q : Equiv.Perm (Fin N)}
    (h : ∀ i j, p i < p j ↔ q i < q j) : p=q := by
  have mono : StrictMono (fun i => q (p.symm i)) := by
    intro i j ij
    exact (h _ _).mp (by simpa using ij)
  apply Equiv.ext
  intro i
  simpa only [p.symm_apply_apply,id_eq] using (congrFun mono.eq_id (p i)).symm

/-- Once the retained prefix and its ending cut are specified, there is at
most one admissible completion at a specified target length. -/
theorem ending_unique {n : ℕ} {p q : Equiv.Perm (Fin (n+1))}
    (a : Ending p) (b : Ending q) (hp : Good p) (hq : Good q)
    (pe : p (Fin.last n)=0) (qe : q (Fin.last n)=0)
    (cut : a.cut=b.cut) (agree : ∀ j, j<a.cut → p j=q j) : p=q := by
  have positive := a.positive;have long := a.cutLarge
  have z : (0 : Fin (n+1))<a.cut := by change 0<a.cut.val;omega
  have zero := congrArg Fin.val (agree _ z)
  have hb : a.b=b.b := by have := a.first;have := b.first;omega
  have cutv := congrArg Fin.val cut
  have sameR : a.r=b.r := by have := a.size_eq;have := b.size_eq;omega
  have large_eq (j : Fin (n+1)) (large : a.cut.val+a.b ≤ (p j).val) : p j=q j := by
    let k : Fin a.r := ⟨(p j).val-(a.cut.val+a.b),by
      have := a.size_eq;have := (p j).isLt;omega⟩
    let l : Fin b.r := ⟨k.val,by rw [←sameR];exact k.isLt⟩
    let u := a.slot (a.within k)
    let v := b.slot (b.within l)
    have uv : u=v := Fin.ext (show a.cut.val-a.b+k.val=b.cut.val-b.b+k.val by omega)
    have early : u<a.cut := by
      change a.cut.val-a.b+k.val<a.cut.val
      have := a.short;have := k.isLt;omega
    have av := a.square_selected hp pe k
    have bv := b.square_selected hq qe l
    have val : p u=j := p.injective (Fin.ext (by
      change (p (p u)).val=a.cut.val+a.b+((p j).val-(a.cut.val+a.b)) at av
      omega))
    have qv : q v=j := by rw [←uv,←agree _ early,val]
    change (q (q v)).val=b.cut.val+b.b+k.val at bv
    rw [qv] at bv
    apply Fin.ext
    change (q j).val=b.cut.val+b.b+((p j).val-(a.cut.val+a.b)) at bv
    omega
  have keep (j : Fin (n+1)) (h : a.b≤(p j).val) : p j=q j := by
    rcases lt_trichotomy j a.cut with before|same|after
    · exact agree j before
    · subst j;have := a.cutValue;omega
    · exact large_eq j ((a.marks j).mp ⟨after,h⟩)
  have keep' (j : Fin (n+1)) (h : a.b≤(q j).val) : p j=q j := by
    have hit := keep (p.symm (q j)) (by simpa using h)
    have eq : p.symm (q j)=j := q.injective (hit.symm.trans (p.apply_symm_apply _))
    exact (congrArg p eq).symm.trans (p.apply_symm_apply _)
  have small (j : Fin (n+1)) : (p j).val<a.b ↔ (q j).val<a.b := by
    constructor <;> intro small <;> by_contra! high
    · rw [keep' j high] at small;omega
    · rw [←keep j high] at small;omega
  apply compare_ext
  intro i j
  by_cases pi : a.b≤(p i).val
  · have eqi := keep i pi
    by_cases pj : a.b≤(p j).val
    · rw [eqi,keep j pj]
    · have sj := (small j).mp (lt_of_not_ge pj)
      change (p i).val<(p j).val ↔ (q i).val<(q j).val
      rw [←eqi]
      omega
  by_cases pj : a.b≤(p j).val
  · have eqj := keep j pj
    have si := (small i).mp (lt_of_not_ge pi)
    change (p i).val<(p j).val ↔ (q i).val<(q j).val
    rw [←eqj]
    omega
  have si := (small i).mp (lt_of_not_ge pi)
  have sj := (small j).mp (lt_of_not_ge pj)
  have pf := a.first;have qf := b.first
  rcases lt_trichotomy i j with ij|eq|ji
  · have d1 := low_values_decrease hp.1 ij (show (p j).val ≤ (p 0).val by omega)
    have d2 := low_values_decrease hq.1 ij (show (q j).val ≤ (q 0).val by omega)
    exact iff_of_false d1.not_gt d2.not_gt
  · rw [eq];simp
  · exact iff_of_true (low_values_decrease hp.1 ji (show (p i).val ≤ (p 0).val by omega))
      (low_values_decrease hq.1 ji (show (q i).val ≤ (q 0).val by omega))

namespace Ending
variable {n : ℕ} {p : Equiv.Perm (Fin (n+1))}

private def embed (a : Ending p) (j : Fin (a.cut.val+a.b)) : Fin (n+1) :=
  ⟨j.val,by have := a.size_eq;omega⟩

private theorem head_range (a : Ending p) {j : Fin (n+1)} (h : j<a.cut) :
    a.b ≤ (p j).val ∧ (p j).val<a.cut.val+a.b := by
  constructor
  · exact le_of_not_gt fun low => h.not_ge (a.beforeLow _ low)
  · exact lt_of_not_ge fun high => h.asymm ((a.marks j).mpr high).1

private def reducedMap (a : Ending p) (j : Fin (a.cut.val+a.b)) : Fin (a.cut.val+a.b) :=
  if e : j.val<a.cut.val then ⟨(p (a.embed j)).val,(a.head_range (show a.embed j<a.cut from e)).2⟩
  else ⟨a.cut.val+a.b-1-j.val,by have := a.positive;omega⟩

/-- Deleting the r maximum values preserves the prefix through the cut and
leaves the final b values in descending order. -/
noncomputable def reduced (a : Ending p) : Equiv.Perm (Fin (a.cut.val+a.b)) := by
  have inj : Function.Injective a.reducedMap := by
    intro i j eq
    have ev := congrArg Fin.val eq
    unfold reducedMap at ev
    have bp := a.positive
    split_ifs at ev with x y y
    · exact Fin.ext (congrArg (fun x : Fin (n+1) => x.val) (p.injective (Fin.ext ev)))
    · have lim := (a.head_range (show a.embed i<a.cut from x)).1
      dsimp only at ev
      omega
    · have lim := (a.head_range (show a.embed j<a.cut from y)).1
      dsimp only at ev
      omega
    · apply Fin.ext
      dsimp only at ev
      have := i.isLt; have := j.isLt
      omega
  exact Equiv.ofBijective _ ⟨inj,Finite.surjective_of_injective inj⟩

theorem reduced_head (a : Ending p) (j : Fin (a.cut.val+a.b)) (hj : j.val<a.cut.val) :
    (a.reduced j).val=(p (a.embed j)).val := by
  change (a.reducedMap j).val=_
  simp [reducedMap,hj]

theorem reduced_tail (a : Ending p) (j : Fin (a.cut.val+a.b)) (hj : a.cut.val ≤ j.val) :
    (a.reduced j).val=a.cut.val+a.b-1-j.val := by
  change (a.reducedMap j).val=_
  simp [reducedMap,not_lt.mpr hj]

private noncomputable def liftIndex (a : Ending p) (j : Fin (a.cut.val+a.b)) : Fin (n+1) :=
  if j.val<a.cut.val then a.embed j else p.symm (a.embed (a.reduced j))

private theorem liftImage (a : Ending p) (j : Fin (a.cut.val+a.b)) :
    (p (a.liftIndex j)).val=(a.reduced j).val := by
  unfold liftIndex
  split_ifs with c
  · exact (a.reduced_head j c).symm
  · rw [p.apply_symm_apply]
    rfl

private theorem lift_mono (a : Ending p) (hp : Avoids312 p) : StrictMono a.liftIndex := by
  intro j k jk
  by_cases y : k.val<a.cut.val
  · have x : j.val<a.cut.val := (show j.val<k.val from jk).trans y
    simp only [liftIndex,if_pos x,if_pos y]
    exact jk
  have rk := a.reduced_tail k (le_of_not_gt y)
  have sk : (p (a.liftIndex k)).val<a.b := by
    rw [a.liftImage k,rk];have := a.positive;omega
  by_cases x : j.val<a.cut.val
  · have jj : a.liftIndex j<a.cut := by
      rw [liftIndex,if_pos x]
      exact x
    exact jj.trans_le (a.beforeLow _ sk)
  have rj := a.reduced_tail j (le_of_not_gt x)
  have value : p (a.liftIndex k)<p (a.liftIndex j) := by
    change (p _).val<(p _).val
    rw [a.liftImage,a.liftImage,rk,rj];have := k.isLt;omega
  by_contra! ge
  rcases ge.eq_or_lt with eq|lt
  · rw [eq] at value;exact value.false
  · have small : p (a.liftIndex j) ≤ p 0 := by
      change (p _).val ≤ (p 0).val
      rw [a.liftImage,rj];have := a.first;omega
    exact value.asymm (low_values_decrease hp lt small)

theorem reduced_avoids312 (a : Ending p) (hp : Avoids312 p) : Avoids312 a.reduced := by
  intro i j k ij jk bad
  apply hp (a.liftIndex i) (a.liftIndex j) (a.liftIndex k) (a.lift_mono hp ij) (a.lift_mono hp jk)
  change (p _).val<(p _).val ∧ (p _).val<(p _).val
  rw [a.liftImage,a.liftImage,a.liftImage]
  exact bad

private theorem order_avoids312 (a : Ending p) (hp : Avoids312 p) : Avoids312 a.order := by
  intro i j k ij jk bad
  apply hp (a.slot i) (a.slot j) (a.slot k)
    (show a.cut.val-a.b+i.val<a.cut.val-a.b+j.val by omega)
    (show a.cut.val-a.b+j.val<a.cut.val-a.b+k.val by omega)
  change (p _).val<(p _).val ∧ (p _).val<(p _).val
  rw [a.order_read,a.order_read,a.order_read]
  exact ⟨Nat.add_lt_add_left bad.1 _,Nat.add_lt_add_left bad.2 _⟩

private theorem reduced_square_regions (a : Ending p) (hp : Good p) (hl : p (Fin.last n)=0)
    (long : (p 0).val+1 < 2*(n-(p 0).val)) (j : Fin (a.cut.val+a.b)) :
    (j.val<a.cut.val-a.b ∧ (a.reduced (a.reduced j)).val=(p (p (a.embed j))).val ∧
      2*a.b ≤ (a.reduced (a.reduced j)).val) ∨
    (∃ u : Fin a.b, j.val=a.cut.val-a.b+u.val ∧
      (a.reduced (a.reduced j)).val=a.b-1-(a.order u).val) ∨
    (a.cut.val ≤ j.val ∧ (a.reduced (a.reduced j)).val=j.val-a.cut.val+a.b) := by
  have bp := a.positive;have large := a.cutLarge;have len := a.size_eq;have first := a.first
  have bv := a.block (a.embed j)
  change (_ ∧ _) ↔ a.cut.val-a.b ≤ j.val ∧ j.val<a.cut.val at bv
  by_cases early : j.val<a.cut.val-a.b
  · have head : j.val<a.cut.val := by omega
    have range := a.head_range (show a.embed j<a.cut from head)
    have im := a.reduced_head j head
    have low : (p (a.embed j)).val<a.cut.val := by
      by_contra! ge
      exact early.not_ge ((bv.mp ⟨ge,range.2⟩).1)
    have kept := a.reduced_head (a.reduced j) (by omega)
    have eq : a.embed (a.reduced j)=p (a.embed j) := Fin.ext im
    rw [eq] at kept
    have s := square_low_suffix hp hl (a.embed j)
    change (p (p (a.embed j))).val ≤ (p 0).val ↔ n-(p 0).val ≤ j.val at s
    exact Or.inl ⟨early,kept,by omega⟩
  by_cases mid : j.val<a.cut.val
  · let u : Fin a.b := ⟨j.val-(a.cut.val-a.b),by omega⟩
    have pos : j.val=a.cut.val-a.b+u.val := by dsimp [u];omega
    have je : a.embed j=a.slot u := Fin.ext pos
    have im := a.reduced_head j mid
    rw [je,a.order_read] at im
    have ret := a.reduced_tail (a.reduced j) (by omega)
    exact Or.inr (Or.inl ⟨u,pos,by rw [ret,im];omega⟩)
  · have im := a.reduced_tail j (by omega)
    have hj := j.isLt
    have ret := a.reduced_head (a.reduced j) (by omega)
    obtain ⟨b,_,value,front,_,_⟩ := long_first_geometry hp hl long
    have eb : b=a.b := by omega
    have small : (a.embed (a.reduced j)).val<b := show (a.reduced j).val<b by omega
    have old := front _ small
    change (p (a.embed (a.reduced j))).val=2*b-1-(a.reduced j).val at old
    exact Or.inr (Or.inr ⟨by omega,by rw [ret,old];omega⟩)

set_option maxHeartbeats 950000 in
theorem reduced_good (a : Ending p) (hp : Good p) (hl : p (Fin.last n)=0)
    (long : (p 0).val+1 < 2*(n-(p 0).val)) : Good a.reduced := by
  refine ⟨a.reduced_avoids312 hp.1,?_⟩
  intro i j k ij jk bad
  have B := a.positive;have H := a.cutLarge;have := i.isLt;have := j.isLt;have := k.isLt
  change i.val<j.val at ij
  change j.val<k.val at jk
  change (a.reduced (a.reduced i)).val<(a.reduced (a.reduced k)).val ∧
    (a.reduced (a.reduced k)).val<(a.reduced (a.reduced j)).val at bad
  rcases a.reduced_square_regions hp hl long i with ⟨_,_,_⟩|⟨u,_,_⟩|⟨_,_⟩ <;>
    rcases a.reduced_square_regions hp hl long j with ⟨_,_,_⟩|⟨v,_,_⟩|⟨_,_⟩ <;>
    rcases a.reduced_square_regions hp hl long k with ⟨_,_,_⟩|⟨w,_,_⟩|⟨_,_⟩ <;>
    first | omega | exact a.order_avoids312 hp.1 u v w (by omega) (by omega) ⟨by omega,by omega⟩
          | exact hp.2 (a.embed i) (a.embed j) (a.embed k) ij jk
              ⟨show (p (p (a.embed i))).val<(p (p (a.embed k))).val by omega,
               show (p (p (a.embed k))).val<(p (p (a.embed j))).val by omega⟩

end Ending


/-- The strictly high first-card class. At size N the omitted boundary
3(N-a)=N belongs to the short-middle family in the published formula. -/
def StrictHigh (n : ℕ) := {p : Equiv.Perm (Fin (n+1)) // Good p ∧
  p (Fin.last n)=0 ∧ 3*(n-(p 0).val)<n+1}

private def strictHighEquiv (n : ℕ) :
    (Σ m : Fin (n/3+1), FirstClass (n+1) (n+1-m.val)) ≃ StrictHigh n where
  toFun v := ⟨v.2.val,v.2.property.1,by
    obtain ⟨pos,hl,ha⟩ := v.2.property.2
    change (v.2.val 0).val+1=n+1-v.1.val at ha
    have := v.1.isLt
    exact ⟨Fin.ext hl,by omega⟩⟩
  invFun v :=
    ⟨⟨n-(v.val 0).val,by have := v.property.2.2;omega⟩,v.val,v.property.1,by omega,
      congrArg Fin.val v.property.2.1,by
        change (v.val 0).val+1=n+1-(n-(v.val 0).val)
        have := (v.val 0).isLt
        omega⟩
  left_inv := by
    rintro ⟨m,⟨p,hp,pos,hl,ha⟩⟩
    change (p 0).val+1=n+1-m.val at ha
    have := m.isLt
    have valEq : n-(p 0).val=m.val := by omega
    cases m with | mk m hm =>
      change n-(p 0).val=m at valEq
      subst m
      rfl
  right_inv _ := rfl

private theorem powers_sum (j : ℕ) : ∑ i ∈ Finset.range (j+1), 2^(i-1)=2^j := by
  induction j with
  | zero => simp
  | succ j ih => rw [Finset.sum_range_succ,ih,pow_succ];simp;omega

theorem strict_high_count (n : ℕ) : Nat.card (StrictHigh n)=2^(n/3) := by
  classical
  let (m : Fin (n/3+1)) : Finite (FirstClass (n+1) (n+1-m.val)) := by unfold FirstClass;infer_instance
  rw [Nat.card_congr (strictHighEquiv n).symm,Nat.card_sigma]
  calc
    _ = ∑ m : Fin (n/3+1), 2^(m.val-1) := by
      apply Finset.sum_congr rfl
      intro m _
      have := m.isLt
      rw [high_first_count (by omega) (by omega) (by omega)]
      congr 1
      omega
    _ = _ := by rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => 2^(j-1))];exact powers_sum _

noncomputable def strictHighSeries : PowerSeries ℤ := PowerSeries.mk fun n =>
  match n with
  | 0 => 0
  | k+1 => (Nat.card (StrictHigh k) : ℤ)

/-- The first rational summand of the indecomposable generating function,
proved from cardinalities of actual permutations. -/
theorem strict_high_generating_function :
    let x : PowerSeries ℤ := PowerSeries.X
    (1-x)*(1-2*x^3)*strictHighSeries=x*(1-x^3) := by
  let x : PowerSeries ℤ := PowerSeries.X
  have coeff_id : (1-2*x^3)*strictHighSeries=x+x^2+x^3 := by
    rw [show (1-2*x^3)*strictHighSeries=strictHighSeries-
      (x^3*strictHighSeries+x^3*strictHighSeries) by ring]
    apply PowerSeries.ext
    intro n
    simp only [map_sub,map_add,x,PowerSeries.coeff_X_pow_mul',PowerSeries.coeff_X_pow,
      PowerSeries.coeff_X,strictHighSeries,PowerSeries.coeff_mk]
    by_cases small : n<4
    · interval_cases n <;> norm_num [strict_high_count]
    · obtain ⟨k,rfl⟩ : ∃ k,n=(k+3)+1 := ⟨n-4,by omega⟩
      simp only [show 3≤k+3+1 by omega,if_true,show k+3+1-3=k+1 by omega,
        show k+3+1≠1 by omega,show k+3+1≠2 by omega,show k+3+1≠3 by omega,
        if_false,strict_high_count,show (k+3)/3=k/3+1 by omega,pow_succ]
      push_cast
      ring
  change (1-x)*(1-2*x^3)*strictHighSeries=x*(1-x^3)
  rw [mul_assoc,coeff_id]
  ring


/-- The manuscript's generating functions use only nonempty decks, even
though an empty trailing sequence of decreasing blocks is allowed. -/
noncomputable def nonemptySeries : PowerSeries ℤ := PowerSeries.mk fun n =>
  match n with
  | 0 => 0
  | k+1 => (Nat.card (GoodDeck (k+1)) : ℤ)

noncomputable def headSeries : PowerSeries ℤ := PowerSeries.mk fun n =>
  match n with
  | 0 => 0
  | k+1 => (Nat.card (HeadDeck k) : ℤ)

private noncomputable def suffixSeries : PowerSeries ℤ :=
  PowerSeries.mk fun n => (Nat.card (TailDeck n) : ℤ)

private theorem nonempty_factorization : nonemptySeries=headSeries*suffixSeries := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simp [nonemptySeries,headSeries,suffixSeries,PowerSeries.coeff_mul]
  | succ n =>
    simp only [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      nonemptySeries,headSeries,suffixSeries,PowerSeries.coeff_mk]
    rw [Finset.sum_range_succ']
    simp only [zero_mul,add_zero,Nat.add_sub_add_right]
    rw [actual_renewal,Fin.sum_univ_eq_sum_range (fun j => Nat.card (HeadDeck j)*Nat.card (TailDeck (n-j)))]
    push_cast
    rfl

private theorem suffix_generating_function :
    let x : PowerSeries ℤ := PowerSeries.X
    (1-2*x)*suffixSeries=1-x := by
  let x : PowerSeries ℤ := PowerSeries.X
  change (1-2*x)*suffixSeries=1-x
  rw [show (1-2*x)*suffixSeries=suffixSeries-(x^1*suffixSeries+x^1*suffixSeries) by ring]
  apply PowerSeries.ext
  intro n
  simp only [x,map_sub,map_add,PowerSeries.coeff_X_pow_mul',PowerSeries.coeff_one,
    PowerSeries.coeff_X,suffixSeries,PowerSeries.coeff_mk]
  cases n with
  | zero => norm_num [tail_empty]
  | succ n =>
    cases n with
    | zero => norm_num [tail_empty,tail_count]
    | succ n => simp [tail_count,pow_succ]; ring

/-- Unconditional passage from indecomposable cards to all cards. -/
theorem unrestricted_generating_function_from_heads :
    let x : PowerSeries ℤ := PowerSeries.X
    (1-2*x)*nonemptySeries=(1-x)*headSeries := by
  dsimp only
  rw [nonempty_factorization]
  linear_combination headSeries*suffix_generating_function


/-! The precise middle-square test after terminal compression. -/
namespace Middle

private def forward {m : ℕ} (b : ℕ) (s : Equiv.Perm (Fin m)) (i : ℕ) : ℕ :=
  if i<b then 2*b-1-i else if h : i-b<m then 2*b+(s ⟨i-b,h⟩).val else b+m+b-1-i

private def backward {m : ℕ} (b : ℕ) (s : Equiv.Perm (Fin m)) (i : ℕ) : ℕ :=
  if i<b then b+m+b-1-i else if i<2*b then 2*b-1-i else
    if h : i-2*b<m then b+(s.symm ⟨i-2*b,h⟩).val else 0

/-- Consecutive ending on b letters, with an arbitrary standardized middle. -/
def frame {m : ℕ} (b : ℕ) (s : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (b+m+b)) where
  toFun i := ⟨forward b s i.val,by have := i.isLt;unfold forward;split_ifs <;> omega⟩
  invFun i := ⟨backward b s i.val,by have := i.isLt;unfold backward;split_ifs <;> omega⟩
  left_inv i := by
    apply Fin.ext
    change backward b s (forward b s i.val)=i.val
    have := i.isLt
    unfold backward forward
    split_ifs <;> first | omega | (simp_all;omega)
  right_inv i := by
    apply Fin.ext
    change forward b s (backward b s i.val)=i.val
    have := i.isLt
    unfold backward forward
    split_ifs <;> first | omega | (simp_all;omega)

private theorem head {m b : ℕ} (s : Equiv.Perm (Fin m)) {i : Fin (b+m+b)} (hi : i.val<b) :
    ((frame b s) i).val=2*b-1-i.val := by simp [frame,forward,hi]

private theorem mid {m b : ℕ} (s : Equiv.Perm (Fin m)) {i : Fin (b+m+b)}
    (lo : b≤ i.val) (hi : i.val<b+m) :
    ((frame b s) i).val=2*b+(s ⟨i.val-b,by omega⟩).val := by
  simp [frame,forward,not_lt.mpr lo,show i.val-b<m by omega]

private theorem ending {m b : ℕ} (s : Equiv.Perm (Fin m)) {i : Fin (b+m+b)} (hi : b+m≤ i.val) :
    ((frame b s) i).val=b+m+b-1-i.val := by
  simp [frame,forward,show ¬ i.val<b by omega,show ¬ i.val-b<m by omega]

private def middleIndex {m : ℕ} (b : ℕ) (i : Fin m) : Fin (b+m+b) := ⟨b+i.val,by omega⟩

private theorem frame_mid_index {m b : ℕ} (s : Equiv.Perm (Fin m)) (i : Fin m) :
    ((frame b s) (middleIndex b i)).val=2*b+(s i).val := by
  rw [mid s (show b≤b+i.val by omega) (show b+i.val<b+m by omega)]
  simp [middleIndex]

private theorem frame_cases {m b : ℕ} (s : Equiv.Perm (Fin m)) (i : Fin (b+m+b)) :
    (i.val<b ∧ ((frame b s) i).val=2*b-1-i.val) ∨
    (∃ k : Fin m, i.val=b+k.val ∧ ((frame b s) i).val=2*b+(s k).val) ∨
    (b+m≤ i.val ∧ ((frame b s) i).val=b+m+b-1-i.val) := by
  by_cases hi : i.val<b
  · exact Or.inl ⟨hi,head s hi⟩
  by_cases mi : i.val<b+m
  · exact Or.inr (Or.inl ⟨⟨i.val-b,by omega⟩,by dsimp;omega,mid s (by omega) mi⟩)
  · exact Or.inr (Or.inr ⟨by omega,ending s (by omega)⟩)

set_option maxHeartbeats 600000 in
theorem frame_avoids_iff {m b : ℕ} (s : Equiv.Perm (Fin m)) :
    Avoids312 (frame b s) ↔ Avoids312 s := by
  constructor
  · intro hs i j k ij jk bad
    apply hs (middleIndex b i) (middleIndex b j) (middleIndex b k)
      (show b+i.val<b+j.val by omega) (show b+j.val<b+k.val by omega)
    change ((frame b s) _).val<((frame b s) _).val ∧ ((frame b s) _).val<((frame b s) _).val
    simp only [frame_mid_index,Nat.add_lt_add_iff_left]
    exact bad
  · intro hs i j k ij jk bad
    change i.val<j.val at ij
    change j.val<k.val at jk
    change ((frame b s) j).val<((frame b s) k).val ∧ ((frame b s) k).val<((frame b s) i).val at bad
    have := i.isLt;have := j.isLt;have := k.isLt
    rcases frame_cases s i with ⟨_,_⟩|⟨u,_,_⟩|⟨_,_⟩ <;>
      rcases frame_cases s j with ⟨_,_⟩|⟨v,_,_⟩|⟨_,_⟩ <;>
      rcases frame_cases s k with ⟨_,_⟩|⟨w,_,_⟩|⟨_,_⟩ <;>
      first | omega | exact hs u v w (by omega) (by omega) ⟨by omega,by omega⟩

/-- Formula (2) of the even-first classification. The first b letters
of the middle are read backwards. The remaining letters are read
by applying the middle at the b-shift of each first-block value. -/
def testWord {u b : ℕ} (g : Equiv.Perm (Fin u)) (t : Equiv.Perm (Fin b))
    (i : Fin (b+u)) : Fin (u+b) :=
  if h : i.val<b then directSum g t ⟨b-1-i.val,by omega⟩
  else directSum g t ⟨b+(g ⟨i.val-b,by have := i.isLt;omega⟩).val,by omega⟩

private theorem inLeft {u b : ℕ} (g : Equiv.Perm (Fin u)) (t : Equiv.Perm (Fin b))
    (j : Fin (u+b)) (hi : j.val<u) :
    (directSum g t j).val=(g ⟨j.val,hi⟩).val := by
  let k : Fin u := ⟨j.val,hi⟩
  have eq : j=k.castAdd b := rfl
  exact congrArg Fin.val (directSum_left g t k)

private theorem inRight {u b : ℕ} (g : Equiv.Perm (Fin u)) (t : Equiv.Perm (Fin b))
    (j : Fin (u+b)) (hi : u≤j.val) :
    (directSum g t j).val=u+(t ⟨j.val-u,by have := j.isLt;omega⟩).val := by
  let k : Fin b := ⟨j.val-u,by have := j.isLt;omega⟩
  have e : j=k.natAdd u := Fin.ext (show j.val=u+(j.val-u) by omega)
  calc
    (directSum g t j).val=(directSum g t (k.natAdd u)).val :=
      congrArg (fun x => (directSum g t x).val) e
    _=u+(t k).val := by rw [directSum_right];rfl

private abbrev deck {u b : ℕ} (g : Equiv.Perm (Fin u)) (t : Equiv.Perm (Fin b)) :=
  frame b (directSum g t)
private def squareIndex {u b : ℕ} (i : Fin (b+u)) : Fin (b+(u+b)+b) := ⟨i.val,by omega⟩

private theorem first_square {u b : ℕ} (g : Equiv.Perm (Fin u)) (t : Equiv.Perm (Fin b))
    (i : Fin (b+u)) : (deck g t (deck g t (squareIndex i))).val=2*b+(testWord g t i).val := by
  let j := squareIndex i
  have hj : j.val=i.val := rfl
  change (deck g t (deck g t j)).val=_
  by_cases left : i.val<b
  · have initial := head (directSum g t) (i:=j) (by omega)
    change (deck g t j).val=2*b-1-j.val at initial
    rw [mid (directSum g t) (show b≤(deck g t j).val by omega)
      (show (deck g t j).val<b+(u+b) by omega),testWord,dif_pos left]
    congr 3
    apply Fin.ext
    dsimp only
    omega
  · have ii := i.isLt
    have ceq := mid (directSum g t) (i:=j) (by omega) (by omega)
    rw [inLeft g t _ (show j.val-b<u by omega)] at ceq
    let k : Fin u := ⟨i.val-b,by omega⟩
    change (deck g t j).val=2*b+(g k).val at ceq
    rw [mid (directSum g t) (show b≤(deck g t j).val by omega)
      (show (deck g t j).val<b+(u+b) by omega),testWord,dif_neg left]
    congr 3
    apply Fin.ext
    change (deck g t j).val-b=b+(g k).val
    omega

private theorem square_cases {u b : ℕ} (g : Equiv.Perm (Fin u)) (t : Equiv.Perm (Fin b))
    (i : Fin (b+(u+b)+b)) :
    (∃ j : Fin (b+u), i.val=j.val ∧ (deck g t (deck g t i)).val=2*b+(testWord g t j).val) ∨
    (∃ j : Fin b, i.val=b+u+j.val ∧ (deck g t (deck g t i)).val=b-1-(t j).val) ∨
    (b+(u+b)≤ i.val ∧ (deck g t (deck g t i)).val=i.val-(b+u)) := by
  by_cases early : i.val<b+u
  · let k : Fin (b+u) := ⟨i.val,early⟩
    exact Or.inl ⟨k,rfl,first_square g t k⟩
  by_cases inside : i.val<b+(u+b)
  · let k : Fin b := ⟨i.val-b-u,by omega⟩
    have pos : i.val=b+u+k.val := by dsimp only [k];omega
    have im := mid (directSum g t) (i:=i) (by omega) inside
    rw [inRight g t _ (show u≤ i.val-b by omega)] at im
    change (deck g t i).val=2*b+(u+(t k).val) at im
    have last := ending (directSum g t) (i:=deck g t i) (by omega)
    exact Or.inr (Or.inl ⟨k,pos,by rw [last];omega⟩)
  · have im := ending (directSum g t) (i:=i) (by omega)
    change (deck g t i).val=b+(u+b)+b-1-i.val at im
    have lim := i.isLt
    have first := head (directSum g t) (i:=deck g t i) (by omega)
    exact Or.inr (Or.inr ⟨by omega,by rw [first];omega⟩)

set_option maxHeartbeats 800000 in
/-- The exact middle test of the manuscript. The first two conditions are
ordinary pattern avoidance on the two direct-sum components. The last tests
every triple of positions of the explicit high square word. -/
theorem consecutive_ending_test {u b : ℕ} (g : Equiv.Perm (Fin u)) (t : Equiv.Perm (Fin b)) :
    Good (frame b (directSum g t)) ↔ Avoids312 g ∧ Avoids312 t ∧
      ∀ i j k : Fin (b+u), i<j → j<k →
        ¬(testWord g t i<testWord g t k ∧ testWord g t k<testWord g t j) := by
  constructor
  · intro good
    obtain ⟨ga,ta⟩ := (avoid312_sum _ _).mp ((frame_avoids_iff _).mp good.1)
    refine ⟨ga,ta,?_⟩
    intro i j k ij jk bad
    apply good.2 (squareIndex i) (squareIndex j) (squareIndex k) ij jk
    change (deck g t (deck g t _)).val<(deck g t (deck g t _)).val ∧
      (deck g t (deck g t _)).val<(deck g t (deck g t _)).val
    simp only [first_square,Nat.add_lt_add_iff_left]
    exact bad
  · rintro ⟨ga,ta,sq⟩
    refine ⟨(frame_avoids_iff _).mpr ((avoid312_sum _ _).mpr ⟨ga,ta⟩),?_⟩
    intro i j k ij jk bad
    change i.val<j.val at ij
    change j.val<k.val at jk
    change (deck g t (deck g t i)).val<(deck g t (deck g t k)).val ∧
      (deck g t (deck g t k)).val<(deck g t (deck g t j)).val at bad
    have := i.isLt;have := j.isLt;have := k.isLt
    rcases square_cases g t i with ⟨x,_,_⟩|⟨x,_,_⟩|⟨_,_⟩ <;>
      rcases square_cases g t j with ⟨y,_,_⟩|⟨y,_,_⟩|⟨_,_⟩ <;>
      rcases square_cases g t k with ⟨z,_,_⟩|⟨z,_,_⟩|⟨_,_⟩ <;>
      first | omega | exact sq x y z (by omega) (by omega) ⟨by omega,by omega⟩
            | exact ta x y z (by omega) (by omega) ⟨by omega,by omega⟩

end Middle

namespace Ending
variable {n : ℕ} {p : Equiv.Perm (Fin (n+1))}

private def corePos (a : Ending p) (s : Fin (a.cut.val-2*a.b)) : Fin (n+1) :=
  ⟨a.b+s.val,by have := a.size_eq;have := a.cutLarge;have := s.isLt;omega⟩

private theorem core_range (a : Ending p) (hp : Good p) (hl : p (Fin.last n)=0)
    (long : (p 0).val+1 < 2*(n-(p 0).val)) (s : Fin (a.cut.val-2*a.b)) :
    2*a.b≤(p (a.corePos s)).val ∧ (p (a.corePos s)).val<a.cut.val := by
  have pos : (a.corePos s).val=a.b+s.val := rfl
  have hs := s.isLt;have L := a.cutLarge;have A := a.first;have P := a.positive
  have h := a.head_range (show a.corePos s<a.cut by change (a.corePos s).val<a.cut.val;omega)
  have B := a.block (a.corePos s)
  obtain ⟨v,_,vv,_,_,low⟩ := long_first_geometry hp hl long
  have ev : v=a.b := by omega
  subst v
  constructor
  · by_contra! small
    have lim : p (a.corePos s) ≤ p 0 := by change (p (a.corePos s)).val ≤ (p 0).val;omega
    have under := (low _ lim).mp (by omega)
    omega
  · by_contra! high
    have above := (B.mp ⟨high,h.2⟩).1
    omega

/-- The two genuine permutations in the middle of each shortened long word.
The second is its recovered terminal order. Equality is at each index and
on the original label scale. -/
theorem reduced_middle_form (a : Ending p) (hp : Good p) (hl : p (Fin.last n)=0)
    (long : (p 0).val+1 < 2*(n-(p 0).val)) :
    ∃ g : Equiv.Perm (Fin (a.cut.val-2*a.b)), ∀ j : Fin (a.cut.val+a.b),
      (a.reduced j).val=
        (Middle.frame a.b (directSum g a.order)
          ⟨j.val,by have := j.isLt;have := a.cutLarge;omega⟩).val := by
  let f (s : Fin (a.cut.val-2*a.b)) : Fin (a.cut.val-2*a.b) :=
    ⟨(p (a.corePos s)).val-2*a.b,by have := a.core_range hp hl long s;omega⟩
  have inj : Function.Injective f := by
    intro i j eq
    have ev := congrArg Fin.val eq
    change (p (a.corePos i)).val-2*a.b=(p (a.corePos j)).val-2*a.b at ev
    have := a.core_range hp hl long i;have := a.core_range hp hl long j
    have ij : a.corePos i=a.corePos j := p.injective (Fin.ext (by omega))
    have vv := congrArg Fin.val ij
    change a.b+i.val=a.b+j.val at vv
    exact Fin.ext (by omega)
  let g := Equiv.ofBijective f ⟨inj,Finite.surjective_of_injective inj⟩
  refine ⟨g,?_⟩
  intro j
  let k : Fin (a.b+((a.cut.val-2*a.b)+a.b)+a.b) := ⟨j.val,by have := a.cutLarge;have := j.isLt;omega⟩
  have eqk : k.val=j.val := rfl
  change (a.reduced j).val=(Middle.frame a.b (directSum g a.order) k).val
  have H := a.cutLarge
  by_cases fr : j.val<a.b
  · rw [a.reduced_head j (by omega),Middle.head _ (show k.val<a.b by omega)]
    obtain ⟨v,_,vv,front,_,_⟩ := long_first_geometry hp hl long
    have := a.first
    have ev : v=a.b := by omega
    subst v
    exact front _ fr
  by_cases cut : j.val<a.cut.val
  · have mid := Middle.mid (directSum g a.order) (i:=k) (by omega) (by omega)
    rw [a.reduced_head j cut,mid]
    by_cases low : j.val<a.cut.val-a.b
    · rw [Middle.inLeft g a.order _ (show k.val-a.b<a.cut.val-2*a.b by omega)]
      let s : Fin (a.cut.val-2*a.b) := ⟨k.val-a.b,by omega⟩
      have idx : a.embed j=a.corePos s := Fin.ext (show j.val=a.b+(k.val-a.b) by omega)
      rw [idx]
      change (p (a.corePos s)).val=2*a.b+((p (a.corePos s)).val-2*a.b)
      have := a.core_range hp hl long s
      omega
    · rw [Middle.inRight g a.order _ (show a.cut.val-2*a.b≤k.val-a.b by omega)]
      let s : Fin a.b := ⟨k.val-a.b-(a.cut.val-2*a.b),by omega⟩
      have idx : a.embed j=a.slot s := Fin.ext
        (show j.val=a.cut.val-a.b+(k.val-a.b-(a.cut.val-2*a.b)) by omega)
      rw [idx,a.order_read]
      change a.cut.val+(a.order s).val=2*a.b+(a.cut.val-2*a.b+(a.order s).val)
      omega
  · rw [a.reduced_tail j (by omega),Middle.ending _ (show a.b+(a.cut.val-2*a.b+a.b)≤k.val by omega)]
    omega

end Ending

namespace Middle
variable {b u : ℕ}

def suffixSlot (ub : u≤b) (s : Fin u) : Fin b := ⟨b-u+s.val,by omega⟩
private def suffixInput (b : ℕ) (s : Fin u) : Fin (b+u) := ⟨b+s.val,by omega⟩
private def reversedFirst (u : ℕ) (v : Fin b) (_small : v.val<b-u) : Fin (b+u) :=
  ⟨b-u-1-v.val,by omega⟩
private def reversedMiddle (b : ℕ) (v : Fin u) (ub : u≤b) : Fin (b+u) :=
  ⟨b-1-v.val,by omega⟩

private theorem first_short (g : Equiv.Perm (Fin u)) (t : Equiv.Perm (Fin b))
    (ub : u≤b) (s : Fin b) (sp : s.val<b-u) :
    (testWord g t (reversedFirst u s sp)).val=u+(t s).val := by
  let j := reversedFirst u s sp
  have jv : j.val=b-u-1-s.val := rfl
  change (testWord g t j).val=_
  rw [testWord,dif_pos (show j.val<b by omega),inRight g t _ (show u≤b-1-j.val by omega)]
  congr 3
  apply Fin.ext
  dsimp only
  omega

private theorem second_short (g : Equiv.Perm (Fin u)) (t : Equiv.Perm (Fin b))
    (ub : u≤b) (s : Fin u) :
    (testWord g t (reversedMiddle b s ub)).val=(g s).val := by
  let j := reversedMiddle b s ub
  have jv : j.val=b-1-s.val := rfl
  change (testWord g t j).val=_
  rw [testWord,dif_pos (show j.val<b by omega),inLeft g t _ (show b-1-j.val<u by omega)]
  congr 2
  apply Fin.ext
  dsimp only
  omega

private theorem third_short (g : Equiv.Perm (Fin u)) (t : Equiv.Perm (Fin b))
    (ub : u≤b) (s : Fin u) :
    (testWord g t (suffixInput b s)).val=u+(t (suffixSlot ub (g s))).val := by
  rw [testWord,dif_neg (show ¬(suffixInput b s).val<b from by change ¬b+s.val<b;omega)]
  simp only [suffixInput,Nat.add_sub_cancel_left]
  rw [inRight g t _ (show u≤b+(g s).val by omega)]
  congr 3
  apply Fin.ext
  change b+(g s).val-u=b-u+(g s).val
  omega

private theorem short_cases (g : Equiv.Perm (Fin u)) (t : Equiv.Perm (Fin b))
    (ub : u≤b) (j : Fin (b+u)) :
    (∃ s : Fin b, s.val<b-u ∧ j.val+s.val+1=b-u ∧ (testWord g t j).val=u+(t s).val) ∨
    (∃ s : Fin u, j.val+s.val+1=b ∧ (testWord g t j).val=(g s).val) ∨
    (∃ s : Fin u, j.val=b+s.val ∧ (testWord g t j).val=u+(t (suffixSlot ub (g s))).val) := by
  by_cases early : j.val<b-u
  · let s : Fin b := ⟨b-u-1-j.val,by omega⟩
    have sv : s.val=b-u-1-j.val := rfl
    have sp : s.val<b-u := by omega
    have ix : j=reversedFirst u s sp := Fin.ext (show j.val=b-u-1-s.val by omega)
    exact Or.inl ⟨s,sp,by omega,ix ▸ first_short g t ub s sp⟩
  by_cases midp : j.val<b
  · let s : Fin u := ⟨b-1-j.val,by omega⟩
    have sv : s.val=b-1-j.val := rfl
    have ix : j=reversedMiddle b s ub := Fin.ext (show j.val=b-1-s.val by omega)
    exact Or.inr (Or.inl ⟨s,by omega,ix ▸ second_short g t ub s⟩)
  · let s : Fin u := ⟨j.val-b,by have := j.isLt;omega⟩
    have sv : s.val=j.val-b := rfl
    have ix : j=suffixInput b s := Fin.ext (show j.val=b+s.val by omega)
    exact Or.inr (Or.inr ⟨s,by omega,ix ▸ third_short g t ub s⟩)

def Avoids231Prefix {b : ℕ} (t : Equiv.Perm (Fin b)) (l : ℕ) : Prop :=
  ∀ i j k : Fin b, i<j → j<k → k.val<l → ¬(t k<t i ∧ t i<t j)

set_option maxHeartbeats 1000000 in
private theorem short_test (g : Equiv.Perm (Fin u)) (t : Equiv.Perm (Fin b)) (ub : u≤b) :
    Good (frame b (directSum g t)) ↔ Layered g ∧ Avoids312 t ∧ Avoids231Prefix t (b-u) ∧
      StrictMono (fun s => t (suffixSlot ub (g s))) := by
  rw [consecutive_ending_test]
  constructor
  · rintro ⟨ga,ta,sq⟩
    refine ⟨⟨ga,?_⟩,ta,?_,?_⟩
    · intro i j k ij jk bad
      apply sq (reversedMiddle b k ub) (reversedMiddle b j ub) (reversedMiddle b i ub)
        (show b-1-k.val<b-1-j.val by omega) (show b-1-j.val<b-1-i.val by omega)
      change (testWord g t _).val<(testWord g t _).val ∧ (testWord g t _).val<(testWord g t _).val
      simp only [second_short];exact bad
    · intro i j k ij jk lim bad
      apply sq (reversedFirst u k lim) (reversedFirst u j (by omega)) (reversedFirst u i (by omega))
        (show b-u-1-k.val<b-u-1-j.val by omega) (show b-u-1-j.val<b-u-1-i.val by omega)
      change (testWord g t _).val<(testWord g t _).val ∧ (testWord g t _).val<(testWord g t _).val
      simp only [first_short g t ub,Nat.add_lt_add_iff_left];exact bad
    · intro i j ij
      have ne : t (suffixSlot ub (g i))≠t (suffixSlot ub (g j)) := by
        intro eq
        have v := congrArg Fin.val (t.injective eq)
        change b-u+(g i).val=b-u+(g j).val at v
        exact ij.ne (g.injective (Fin.ext (by omega)))
      by_contra! neg
      have down := lt_of_le_of_ne neg ne.symm
      apply sq (reversedMiddle b i ub) (suffixInput b i) (suffixInput b j)
        (show b-1-i.val<b+i.val by omega) (show b+i.val<b+j.val by omega)
      change (testWord g t _).val<(testWord g t _).val ∧ (testWord g t _).val<(testWord g t _).val
      rw [second_short g t ub,third_short g t ub,third_short g t ub]
      exact ⟨by have := (g i).isLt;omega,Nat.add_lt_add_left down _⟩
  · rintro ⟨ga,ta,pa,mono⟩
    refine ⟨ga.1,ta,?_⟩
    intro i j k ij jk bad
    change i.val<j.val at ij
    change j.val<k.val at jk
    change (testWord g t i).val<(testWord g t k).val ∧ (testWord g t k).val<(testWord g t j).val at bad
    rcases short_cases g t ub i with ⟨x,_,_,_⟩|⟨x,_,_⟩|⟨x,_,_⟩ <;>
      rcases short_cases g t ub j with ⟨y,_,_,_⟩|⟨y,_,_⟩|⟨y,_,_⟩ <;>
      rcases short_cases g t ub k with ⟨z,_,_,_⟩|⟨z,_,_⟩|⟨z,_,_⟩ <;>
      first | omega | exact pa z y x (by omega) (by omega) (by omega) ⟨by omega,by omega⟩
            | exact ga.2 z y x (by omega) (by omega) ⟨by omega,by omega⟩
            | exact (mono (show y<z by omega)).not_gt (show (t (suffixSlot ub (g z))).val<
                (t (suffixSlot ub (g y))).val by omega)
            | exact ta y x (suffixSlot ub (g z)) (by omega)
                (show x.val<b-u+(g z).val by omega) ⟨by omega,by omega⟩

/-- The designated suffix of the terminal order must avoid 231 too. -/
def ShortOrder (ub : u≤b) (t : Equiv.Perm (Fin b)) : Prop :=
  Avoids312 t ∧ Avoids231Prefix t (b-u) ∧ ∀ i j k : Fin u, i<j → j<k →
    ¬(t (suffixSlot ub k)<t (suffixSlot ub i) ∧ t (suffixSlot ub i)<t (suffixSlot ub j))

private theorem suffix_mono (ub : u≤b) : StrictMono (suffixSlot ub) := by
  intro i j ij
  exact Nat.add_lt_add_left (show i.val<j.val from ij) _

/-- Short-middle classification in terms of the terminal order and the
relative ranks of its final u values. Those ranks determine g uniquely. -/
theorem short_middle_classification (g : Equiv.Perm (Fin u)) (t : Equiv.Perm (Fin b)) (ub : u≤b) :
    Good (frame b (directSum g t)) ↔ ShortOrder ub t ∧
      ∀ i j : Fin u, g i<g j ↔ t (suffixSlot ub i)<t (suffixSlot ub j) := by
  rw [short_test g t ub]
  constructor
  · rintro ⟨ga,ta,pa,mono⟩
    have invol := ((layered_iff_involution g).mp ga).2
    have same (i j : Fin u) : g i<g j ↔ t (suffixSlot ub i)<t (suffixSlot ub j) := by
      have test : t (suffixSlot ub (g (g i)))<t (suffixSlot ub (g (g j))) ↔ g i<g j :=
        mono.lt_iff_lt
      simpa only [invol] using test.symm
    refine ⟨⟨ta,pa,?_⟩,same⟩
    intro i j k ij jk bad
    exact ga.2 i j k ij jk ⟨(same k i).mpr bad.1,(same i j).mpr bad.2⟩
  · rintro ⟨⟨ta,pa,qa⟩,same⟩
    have ga : Layered g := by
      constructor
      · intro i j k ij jk bad
        exact ta _ _ _ (suffix_mono ub ij) (suffix_mono ub jk)
          ⟨(same j k).mp bad.1,(same k i).mp bad.2⟩
      · intro i j k ij jk bad
        exact qa _ _ _ ij jk ⟨(same k i).mp bad.1,(same i j).mp bad.2⟩
    refine ⟨ga,ta,pa,?_⟩
    have invol := ((layered_iff_involution g).mp ga).2
    intro i j ij
    apply (same (g i) (g j)).mp
    simpa only [invol] using ij

private theorem exists_standardization {u b : ℕ} (f : Fin u → Fin b) (hf : Function.Injective f) :
    ∃ g : Equiv.Perm (Fin u), ∀ i j, g i<g j ↔ f i<f j := by
  classical
  let S := Finset.univ.image f
  have card : S.card=u := by simp [S,Finset.card_image_of_injective _ hf]
  let embed (i : Fin u) : S := ⟨f i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
  let rank (i : Fin u) := (S.orderIsoOfFin card).symm (embed i)
  have rankInj : Function.Injective rank := by
    intro i j eq
    have h := (S.orderIsoOfFin card).symm.injective eq
    exact hf (congrArg Subtype.val h)
  let g := Equiv.ofBijective rank ⟨rankInj,Finite.surjective_of_injective rankInj⟩
  refine ⟨g,?_⟩
  intro i j
  exact (S.orderIsoOfFin card).symm.lt_iff_lt

/-- Each qualifying short terminal order supplies exactly one retained
middle of the requested size, including an empty first block. -/
theorem short_order_exactly_once (ub : u≤b) (t : Equiv.Perm (Fin b)) :
    (∃! g : Equiv.Perm (Fin u), Good (frame b (directSum g t))) ↔ ShortOrder ub t := by
  constructor
  · rintro ⟨g,good,_⟩
    exact ((short_middle_classification g t ub).mp good).1
  · intro ok
    obtain ⟨g,order⟩ := exists_standardization (fun i => t (suffixSlot ub i))
      (t.injective.comp (suffix_mono ub).injective)
    refine ⟨g,(short_middle_classification _ _ ub).mpr ⟨ok,order⟩,?_⟩
    intro v good
    apply compare_ext
    intro i j
    exact (((short_middle_classification v t ub).mp good).2 i j).trans (order i j).symm

private theorem frame_injective (b : ℕ) {m : ℕ} :
    Function.Injective (fun s : Equiv.Perm (Fin m) => frame b s) := by
  intro s t eq
  apply Equiv.ext
  intro i
  have v := congrArg (fun q : Equiv.Perm (Fin (b+m+b)) => (q (middleIndex b i)).val) eq
  change ((frame b s) _).val=((frame b t) _).val at v
  rw [frame_mid_index,frame_mid_index] at v
  exact Fin.ext (by omega)

private theorem block_injective (g g' : Equiv.Perm (Fin u)) (t t' : Equiv.Perm (Fin b))
    (eq : directSum g t=directSum g' t') : g=g' ∧ t=t' := by
  constructor
  · apply Equiv.ext
    intro i
    have v := congrArg (fun q : Equiv.Perm (Fin (u+b)) => (q (i.castAdd b)).val) eq
    simpa only [directSum_left,Fin.val_castAdd,Fin.val_inj] using v
  · apply Equiv.ext
    intro i
    have v := congrArg (fun q : Equiv.Perm (Fin (u+b)) => (q (i.natAdd u)).val) eq
    simpa only [directSum_right,Fin.val_natAdd,Nat.add_left_cancel_iff,Fin.val_inj] using v

/-- The additional prefix test for r insertions in the manuscript's
s(b,e,r). Zero-based ranks make omission of the smallest letter literal. -/
def Eligible (t : Equiv.Perm (Fin b)) (r : ℕ) : Prop :=
  Avoids231Prefix t r ∧ ∀ i : Fin b, i.val<r → (t i).val≠0

def CountedOrders (ub : u≤b) (r : ℕ) :=
  {t : Equiv.Perm (Fin b) // ShortOrder ub t ∧ Eligible t r}

/-- Actual shorter permutations, with the same marking test. For r=0
the marking imposes no restriction. Each permutation is counted once. -/
def MarkedShortDecks (b u r : ℕ) := {q : Equiv.Perm (Fin (b+(u+b)+b)) //
  Good q ∧ ∃ (g : Equiv.Perm (Fin u)) (t : Equiv.Perm (Fin b)),
    frame b (directSum g t)=q ∧ Eligible t r}

private noncomputable def realizeShort (ub : u≤b) (r : ℕ) (t : CountedOrders ub r) :
    MarkedShortDecks b u r := by
  let g := ((short_order_exactly_once ub t.val).mpr t.property.1).exists.choose
  have hg : Good (frame b (directSum g t.val)) :=
    ((short_order_exactly_once ub t.val).mpr t.property.1).exists.choose_spec
  exact ⟨_,hg,g,t.val,rfl,t.property.2⟩

/-- The source coefficient s(b,e,r) counts the admissible marked
consecutive-ending cores as actual permutations. -/
theorem short_middle_count (ub : u≤b) (r : ℕ) :
    Nat.card (MarkedShortDecks b u r)=Nat.card (CountedOrders ub r) := by
  classical
  have bij : Function.Bijective (realizeShort ub r) := by
    constructor
    · intro x y eq
      have v := congrArg Subtype.val eq
      change frame b (directSum _ x.val)=frame b (directSum _ y.val) at v
      exact Subtype.ext (block_injective _ _ _ _ (frame_injective b v)).2
    · intro q
      obtain ⟨g,t,eq,mark⟩ := q.property.2
      have hg : Good (frame b (directSum g t)) := eq ▸ q.property.1
      let x : CountedOrders ub r := ⟨t,((short_middle_classification _ _ ub).mp hg).1,mark⟩
      refine ⟨x,Subtype.ext ?_⟩
      let choice := ((short_order_exactly_once ub t).mpr x.property.1).exists.choose
      have chosen := ((short_order_exactly_once ub t).mpr x.property.1).exists.choose_spec
      have cg : choice=g := ((short_order_exactly_once ub t).mpr x.property.1).unique chosen hg
      change frame b (directSum choice t)=q.val
      rw [cg,eq]
  exact Nat.card_congr (Equiv.ofBijective _ bij).symm

end Middle

namespace Insert
variable {b u r : ℕ}

private def kept (rb : r≤b) (i : Fin r) : Fin b := ⟨i.val,by omega⟩
private def rest (rb : r≤b) (i : Fin (b-r)) : Fin b := ⟨r+i.val,by omega⟩
private theorem rest_mono (rb : r≤b) : StrictMono (rest rb) := by
  intro i j ij
  exact Nat.add_lt_add_left (show i.val<j.val from ij) _

private noncomputable def rank (rb : r≤b) (t : Equiv.Perm (Fin b)) : Equiv.Perm (Fin (b-r)) :=
  (Middle.exists_standardization (fun i => t (rest rb i)) (t.injective.comp (rest_mono rb).injective)).choose

private theorem rank_lt (rb : r≤b) (t : Equiv.Perm (Fin b)) (i j : Fin (b-r)) :
    rank rb t i<rank rb t j ↔ t (rest rb i)<t (rest rb j) :=
  (Middle.exists_standardization (fun i => t (rest rb i)) (t.injective.comp (rest_mono rb).injective)).choose_spec i j

private noncomputable def insertedValue (rb : r≤b) (g : Equiv.Perm (Fin u)) (t : Equiv.Perm (Fin b))
    (i : Fin (((b+(u+b))+b)+r)) : ℕ :=
  if hi : i.val<(b+(u+b)) then
    (Middle.frame b (directSum g t) ⟨i.val,by omega⟩).val
  else if ti : i.val<((b+(u+b))+b) then
    let z : Fin b := ⟨i.val-(b+(u+b)),by omega⟩
    let v := t.symm z
    if _vi : v.val<r then ((b+(u+b))+b)+v.val
    else b-1-(rank rb t ⟨v.val-r,by have := v.isLt;omega⟩).val
  else r-1-(i.val-((b+(u+b))+b))

private def original (i : Fin ((b+(u+b)))) : Fin (((b+(u+b))+b)+r) := ⟨i.val,by omega⟩
private def extendedOld (i : Fin ((b+(u+b)))) : Fin (((b+(u+b))+b)) := ⟨i.val,by omega⟩
private def markPos (rb : r≤b) (t : Equiv.Perm (Fin b)) (u : ℕ) (i : Fin r) :
    Fin (((b+(u+b))+b)+r) := ⟨(b+(u+b))+(t (kept rb i)).val,by omega⟩
private def blankPos (rb : r≤b) (t : Equiv.Perm (Fin b)) (u : ℕ) (i : Fin (b-r)) :
    Fin (((b+(u+b))+b)+r) := ⟨(b+(u+b))+(t (rest rb i)).val,by omega⟩
private def endPos (b u : ℕ) (i : Fin r) : Fin (((b+(u+b))+b)+r) := ⟨((b+(u+b))+b)+i.val,by omega⟩

private theorem value_head (rb : r≤b) (g : Equiv.Perm (Fin u)) (t : Equiv.Perm (Fin b))
    (i : Fin ((b+(u+b)))) :
    insertedValue rb g t (original i)=(Middle.frame b (directSum g t) (extendedOld i)).val := by
  simp [insertedValue,original,i.isLt,extendedOld]

private theorem value_mark (rb : r≤b) (g : Equiv.Perm (Fin u)) (t : Equiv.Perm (Fin b))
    (i : Fin r) : insertedValue rb g t (markPos rb t u i)=((b+(u+b))+b)+i.val := by
  simp [insertedValue,markPos,kept,i.isLt]

private theorem value_blank (rb : r≤b) (g : Equiv.Perm (Fin u)) (t : Equiv.Perm (Fin b))
    (i : Fin (b-r)) : insertedValue rb g t (blankPos rb t u i)=b-1-(rank rb t i).val := by
  simp [insertedValue,blankPos,rest]

private theorem value_end (rb : r≤b) (g : Equiv.Perm (Fin u)) (t : Equiv.Perm (Fin b))
    (i : Fin r) : insertedValue rb g t (endPos b u i)=r-1-i.val := by
  simp [insertedValue,endPos,show ¬ ((b+(u+b))+b)+i.val<(b+(u+b)) by omega,show ¬ ((b+(u+b))+b)+i.val<((b+(u+b))+b) by omega]

private theorem input_cases (rb : r≤b) (t : Equiv.Perm (Fin b)) (i : Fin (((b+(u+b))+b)+r)) :
    (∃ j : Fin ((b+(u+b))), i=original j) ∨ (∃ j, i=markPos rb t u j) ∨
    (∃ j, i=blankPos rb t u j) ∨ (∃ j : Fin r, i=endPos b u j) := by
  by_cases hi : i.val<(b+(u+b))
  · exact Or.inl ⟨⟨i.val,hi⟩,rfl⟩
  by_cases mi : i.val<((b+(u+b))+b)
  · let z : Fin b := ⟨i.val-(b+(u+b)),by omega⟩
    let v := t.symm z
    have zv : (t v).val=i.val-(b+(u+b)) := congrArg Fin.val (t.apply_symm_apply z)
    by_cases sm : v.val<r
    · let j : Fin r := ⟨v.val,sm⟩
      exact Or.inr (Or.inl ⟨j,Fin.ext (show i.val=(b+(u+b))+(t v).val by omega)⟩)
    · let j : Fin (b-r) := ⟨v.val-r,by have := v.isLt;omega⟩
      have ev : rest rb j=v := Fin.ext (show r+(v.val-r)=v.val by omega)
      refine Or.inr (Or.inr (Or.inl ⟨j,Fin.ext ?_⟩))
      change i.val=(b+(u+b))+(t (rest rb j)).val
      rw [ev];omega
  · let j : Fin r := ⟨i.val-((b+(u+b))+b),by have := i.isLt;omega⟩
    exact Or.inr (Or.inr (Or.inr ⟨j,Fin.ext (show i.val=((b+(u+b))+b)+(i.val-((b+(u+b))+b)) by omega)⟩))

private theorem before_range (g : Equiv.Perm (Fin u)) (t : Equiv.Perm (Fin b)) (i : Fin ((b+(u+b)))) :
    b≤(Middle.frame b (directSum g t) (extendedOld i)).val := by
  rcases Middle.frame_cases (directSum g t) (extendedOld i) with ⟨hi,ev⟩|⟨s,_,ev⟩|⟨hi,_⟩
  · omega
  · omega
  · exact False.elim (i.isLt.not_ge hi)

/-- Inserts the r new maximum labels into the first b slots of the old ending,
in the positions specified by the terminal order. -/
noncomputable def extend (rb : r≤b) (g : Equiv.Perm (Fin u)) (t : Equiv.Perm (Fin b)) :
    Equiv.Perm (Fin (((b+(u+b))+b)+r)) := by
  let f (i : Fin (((b+(u+b))+b)+r)) : Fin (((b+(u+b))+b)+r) := ⟨insertedValue rb g t i,by
    rcases input_cases rb t i with ⟨k,rfl⟩|⟨k,rfl⟩|⟨k,rfl⟩|⟨k,rfl⟩
    · rw [value_head];have := (Middle.frame b (directSum g t) (extendedOld k)).isLt;omega
    · rw [value_mark];omega
    · rw [value_blank];have := k.isLt;omega
    · rw [value_end];have := k.isLt;omega⟩
  have inj : Function.Injective f := by
    intro i j eq
    have v := congrArg Fin.val eq
    change insertedValue rb g t i=insertedValue rb g t j at v
    rcases input_cases rb t i with ⟨i,rfl⟩|⟨i,rfl⟩|⟨i,rfl⟩|⟨i,rfl⟩ <;>
      rcases input_cases rb t j with ⟨j,rfl⟩|⟨j,rfl⟩|⟨j,rfl⟩|⟨j,rfl⟩ <;>
      simp only [value_head,value_mark,value_blank,value_end] at v
    all_goals try have lowerI := before_range g t i
    all_goals try have lowerJ := before_range g t j
    all_goals try have heightI := (rank rb t i).isLt
    all_goals try have heightJ := (rank rb t j).isLt
    all_goals have boundI := i.isLt; have boundJ := j.isLt
    all_goals first | omega | (congr 1;exact Fin.ext (by omega))
                    | (congr 1;apply (rank rb t).injective;exact Fin.ext (by omega))
                    | (apply Fin.ext;exact congrArg (fun x : Fin (((b+(u+b))+b)) => x.val)
                        ((Middle.frame b (directSum g t)).injective (Fin.ext v)))
  exact Equiv.ofBijective f ⟨inj,Finite.surjective_of_injective inj⟩

private abbrev E (b u : ℕ) := b+(u+b)
private abbrev D (b u : ℕ) := (b+(u+b))+b

private inductive Old (rb : r≤b) (t : Equiv.Perm (Fin b)) (u : ℕ) :
    Fin (D b u+r) → Fin (D b u) → Prop
  | head (i : Fin (E b u)) : Old rb t u (original i) (extendedOld i)
  | blank (i : Fin (b-r)) : Old rb t u (blankPos rb t u i)
      ⟨E b u+(rank rb t i).val,by have := (rank rb t i).isLt;dsimp only [D,E];omega⟩
  | last (i : Fin r) : Old rb t u (endPos b u i)
      ⟨E b u+(b-r)+i.val,by have := i.isLt;dsimp only [D,E];omega⟩

private theorem positions (rb : r≤b) (t : Equiv.Perm (Fin b)) (i : Fin (D b u+r)) :
    (∃ k, Old rb t u i k) ∨ (∃ j, i=markPos rb t u j) := by
  rcases input_cases rb t i with ⟨k,rfl⟩|⟨k,rfl⟩|⟨k,rfl⟩|⟨k,rfl⟩
  · exact Or.inl ⟨_,.head k⟩
  · exact Or.inr ⟨k,rfl⟩
  · exact Or.inl ⟨_,.blank k⟩
  · exact Or.inl ⟨_,.last k⟩

private theorem old_value {rb : r≤b} (g : Equiv.Perm (Fin u)) (t : Equiv.Perm (Fin b))
    {i k} (old : Old rb t u i k) :
    (extend rb g t i).val=(Middle.frame b (directSum g t) k).val := by
  change insertedValue rb g t i=_
  cases old with
  | head i => exact value_head rb g t i
  | blank i =>
    rw [value_blank,Middle.ending _ (show b+(u+b)≤E b u+(rank rb t i).val from by dsimp only [E];omega)]
    dsimp only [E];omega
  | last i =>
    rw [value_end,Middle.ending _ (show b+(u+b)≤E b u+(b-r)+i.val from by dsimp only [E];omega)]
    dsimp only [E];omega

private theorem new_value (rb : r≤b) (g : Equiv.Perm (Fin u)) (t : Equiv.Perm (Fin b)) (i : Fin r) :
    (extend rb g t (markPos rb t u i)).val=D b u+i.val := value_mark rb g t i

private theorem old_mono {rb : r≤b} {t : Equiv.Perm (Fin b)} {i j k l}
    (left : Old rb t u i k) (right : Old rb t u j l) (ij : i<j) : k<l := by
  cases left <;> cases right <;> change (Fin.val _)<(Fin.val _) at ij ⊢ <;>
    dsimp only [original,extendedOld,blankPos,endPos,E,D] at ij ⊢ <;>
    first | omega | (apply Nat.add_lt_add_left;apply (rank_lt rb t _ _).mpr;exact Nat.lt_of_add_lt_add_left ij)

private theorem after_new {rb : r≤b} {t : Equiv.Perm (Fin b)} {i k} (old : Old rb t u i k)
    (x : Fin r) (xi : markPos rb t u x< i) : E b u≤k.val := by
  cases old <;> change (Fin.val _)<(Fin.val _) at xi <;>
    dsimp only [original,extendedOld,blankPos,markPos,endPos,E,D] at xi ⊢ <;> omega

private theorem separated {rb : r≤b} (t : Equiv.Perm (Fin b)) (ta : Avoids312 t)
    {i k} (old : Old rb t u i k) (x y : Fin r)
    (lo : markPos rb t u x< i) (hi : i<markPos rb t u y) : x<y := by
  cases old with
  | head j =>
    change b+(u+b)+(t (kept rb x)).val<j.val at lo
    have z : j.val<b+(u+b) := j.isLt
    omega
  | last j =>
    change (b+(u+b))+b+j.val<b+(u+b)+(t (kept rb y)).val at hi
    omega
  | blank j =>
    change b+(u+b)+(t (kept rb x)).val<b+(u+b)+(t (rest rb j)).val at lo
    change b+(u+b)+(t (rest rb j)).val<b+(u+b)+(t (kept rb y)).val at hi
    rcases lt_trichotomy x y with xy|eq|yx
    · exact xy
    · subst y;omega
    · exact False.elim (ta (kept rb y) (kept rb x) (rest rb j) yx
        (show x.val<r+j.val by omega) ⟨by omega,by omega⟩)

/-- The longer, explicitly constructed permutation still avoids 312.
Only the marked prefix's 231 condition is needed for this direction. -/
theorem extend_avoids312 {rb : r≤b} {g : Equiv.Perm (Fin u)} {t : Equiv.Perm (Fin b)}
    (ga : Avoids312 g) (ta : Avoids312 t) (prefixOk : Middle.Avoids231Prefix t r) :
    Avoids312 (extend rb g t) := by
  have oldGood := (Middle.frame_avoids_iff (b:=b) (directSum g t)).mpr ((avoid312_sum _ _).mpr ⟨ga,ta⟩)
  intro i j k ij jk bad
  change (extend rb g t j).val<(extend rb g t k).val ∧ (extend rb g t k).val<(extend rb g t i).val at bad
  rcases positions rb t i with ⟨x,ox⟩|⟨x,rfl⟩
  · rw [old_value g t ox] at bad
    have upper : ((Middle.frame b (directSum g t)) x).val<D b u := ((Middle.frame b (directSum g t)) x).isLt
    rcases positions rb t j with ⟨y,oy⟩|⟨y,rfl⟩
    · rcases positions rb t k with ⟨z,oz⟩|⟨z,rfl⟩
      · rw [old_value g t oy,old_value g t oz] at bad
        exact oldGood x y z (old_mono ox oy ij) (old_mono oy oz jk) bad
      · rw [new_value] at bad;omega
    · rw [new_value] at bad;omega
  · rw [new_value] at bad
    rcases positions rb t j with ⟨y,oy⟩|⟨y,rfl⟩
    · rcases positions rb t k with ⟨z,oz⟩|⟨z,rfl⟩
      · have yz := old_mono oy oz jk
        rw [old_value g t oy,old_value g t oz,Middle.ending _ (after_new oy x ij),
          Middle.ending _ (after_new oz x (ij.trans jk))] at bad
        omega
      · rw [new_value] at bad
        have := separated t ta oy x z ij jk
        omega
    · rw [new_value] at bad
      rcases positions rb t k with ⟨z,oz⟩|⟨z,rfl⟩
      · rw [old_value g t oz] at bad
        have upper : ((Middle.frame b (directSum g t)) z).val<D b u := ((Middle.frame b (directSum g t)) z).isLt
        omega
      · rw [new_value] at bad
        change E b u+(t (kept rb x)).val<E b u+(t (kept rb y)).val at ij
        change E b u+(t (kept rb y)).val<E b u+(t (kept rb z)).val at jk
        exact prefixOk (kept rb y) (kept rb z) (kept rb x) (show y.val<z.val by omega)
          (show z.val<x.val by omega) x.isLt ⟨by omega,by omega⟩

private def upperPosition (b u r : ℕ) (j : Fin (b+u)) : Fin (D b u+r) :=
  ⟨j.val,by have := j.isLt;dsimp [D,E];omega⟩
private def blockPosition (u r : ℕ) (j : Fin b) : Fin (D b u+r) :=
  ⟨b+u+j.val,by have := j.isLt;dsimp [D,E];omega⟩

private theorem in_head (rb : r≤b) (g : Equiv.Perm (Fin u)) (t : Equiv.Perm (Fin b))
    {i : Fin (D b u+r)} (hi : i.val<E b u) :
    (extend rb g t i).val=(Middle.frame b (directSum g t) ⟨i.val,by dsimp [D,E] at *;omega⟩).val :=
  value_head rb g t ⟨i.val,hi⟩

private theorem square_top (rb : r≤b) (g : Equiv.Perm (Fin u)) (t : Equiv.Perm (Fin b))
    (i : Fin (b+u)) :
    (extend rb g t (extend rb g t (upperPosition b u r i))).val=2*b+(Middle.testWord g t i).val := by
  let j := upperPosition b u r i
  have upper : j.val<E b u := by change i.val<b+(u+b);omega
  have v := in_head rb g t upper
  let h := Middle.squareIndex i
  change (extend rb g t j).val=(Middle.frame b (directSum g t) h).val at v
  have inside : (Middle.frame b (directSum g t) h).val<E b u := by
    have hv : h.val=i.val := rfl
    have iv := i.isLt
    by_cases inHead : i.val<b
    · rw [Middle.head _ (show h.val<b by omega)];dsimp only [E];omega
    · rw [Middle.mid _ (show b≤h.val by omega) (show h.val<b+(u+b) by omega),
        Middle.inLeft _ _ _ (show h.val-b<u by omega)]
      dsimp only [E];omega
  have outer := in_head rb g t (show (extend rb g t j).val<E b u by omega)
  have ii : (⟨(extend rb g t j).val,by dsimp only [D,E] at *;omega⟩ : Fin (D b u))=
      Middle.frame b (directSum g t) h := Fin.ext v
  rw [ii] at outer
  exact outer.trans (Middle.first_square g t i)

private theorem block_value (rb : r≤b) (g : Equiv.Perm (Fin u)) (t : Equiv.Perm (Fin b))
    (i : Fin b) : (extend rb g t (blockPosition u r i)).val=E b u+(t i).val := by
  have initial := in_head rb g t (i:=blockPosition u r i)
    (show b+u+i.val<b+(u+b) by omega)
  rw [initial,Middle.mid _ (show b≤b+u+i.val by omega) (show b+u+i.val<b+(u+b) by omega),
    Middle.inRight _ _ _ (show u≤b+u+i.val-b by omega)]
  have eq : (⟨(blockPosition u r i).val-b-u,by change b+u+i.val-b-u<b;omega⟩ : Fin b)=i :=
    Fin.ext (show b+u+i.val-b-u=i.val by omega)
  rw [eq];dsimp only [E];omega

private theorem square_mark_block (rb : r≤b) (g : Equiv.Perm (Fin u)) (t : Equiv.Perm (Fin b))
    (i : Fin r) :
    (extend rb g t (extend rb g t (blockPosition u r (kept rb i)))).val=D b u+i.val := by
  rw [show extend rb g t (blockPosition u r (kept rb i))=markPos rb t u i from Fin.ext (block_value _ _ _ _)]
  exact new_value _ _ _ _

private theorem square_blank_block (rb : r≤b) (g : Equiv.Perm (Fin u)) (t : Equiv.Perm (Fin b))
    (i : Fin (b-r)) :
    (extend rb g t (extend rb g t (blockPosition u r (rest rb i)))).val=b-1-(rank rb t i).val := by
  rw [show extend rb g t (blockPosition u r (rest rb i))=blankPos rb t u i from Fin.ext (block_value _ _ _ _)]
  exact value_blank _ _ _ _

private theorem square_read_low (rb : r≤b) (g : Equiv.Perm (Fin u)) (t : Equiv.Perm (Fin b))
    {i : Fin (D b u+r)} (hi : i.val<b) : (extend rb g t i).val=2*b-1-i.val := by
  rw [in_head rb g t (show i.val<E b u from by dsimp only [E];omega),Middle.head _ hi]

private theorem square_new (rb : r≤b) (g : Equiv.Perm (Fin u)) (t : Equiv.Perm (Fin b))
    (i : Fin r) : (extend rb g t (extend rb g t (markPos rb t u i))).val=r-1-i.val := by
  rw [show extend rb g t (markPos rb t u i)=endPos b u i from Fin.ext (new_value _ _ _ _)]
  exact value_end _ _ _ _

private theorem square_low {rb : r≤b} {t : Equiv.Perm (Fin b)} (g : Equiv.Perm (Fin u))
    {i k} (old : Old rb t u i k) (lo : E b u≤k.val) :
    (extend rb g t (extend rb g t i)).val=b+(k.val-E b u) := by
  have val := old_value g t old
  rw [Middle.ending _ lo] at val
  have lim : k.val<(b+(u+b))+b := k.isLt
  dsimp only [E] at lo ⊢
  rw [square_read_low _ _ _ (by omega)]
  omega

private theorem square_parts (rb : r≤b) (g : Equiv.Perm (Fin u)) (t : Equiv.Perm (Fin b))
    (i : Fin (D b u+r)) :
    (∃ j : Fin (b+u), i.val=j.val ∧
      (extend rb g t (extend rb g t i)).val=2*b+(Middle.testWord g t j).val) ∨
    (∃ j : Fin r, i.val=b+u+j.val ∧ (extend rb g t (extend rb g t i)).val=D b u+j.val) ∨
    (∃ j : Fin (b-r), i.val=b+u+(r+j.val) ∧
      (extend rb g t (extend rb g t i)).val=b-1-(rank rb t j).val) ∨
    (∃ k, Old rb t u i k ∧ E b u≤ i.val ∧ E b u≤k.val ∧
      (extend rb g t (extend rb g t i)).val=b+(k.val-E b u)) ∨
    (∃ j : Fin r, i=markPos rb t u j ∧ E b u≤ i.val ∧
      (extend rb g t (extend rb g t i)).val=r-1-j.val) := by
  by_cases front : i.val<b+u
  · let k : Fin (b+u) := ⟨i.val,front⟩
    exact Or.inl ⟨k,rfl,square_top rb g t k⟩
  by_cases midrange : i.val<E b u
  · dsimp only [E] at midrange
    by_cases useMark : i.val<b+u+r
    · let k : Fin r := ⟨i.val-(b+u),by omega⟩
      have pos : i.val=b+u+k.val := by dsimp [k];omega
      exact Or.inr (Or.inl ⟨k,pos,(Fin.ext pos : i=blockPosition u r (kept rb k)) ▸ square_mark_block rb g t k⟩)
    · let k : Fin (b-r) := ⟨i.val-(b+u+r),by omega⟩
      have pos : i.val=b+u+(r+k.val) := by dsimp [k];omega
      exact Or.inr (Or.inr (Or.inl ⟨k,pos,
        (Fin.ext pos : i=blockPosition u r (rest rb k)) ▸ square_blank_block rb g t k⟩))
  · rcases positions rb t i with ⟨k,old⟩|⟨j,rfl⟩
    · have kbig : E b u≤k.val := by
        cases old <;> dsimp only [original,extendedOld,blankPos,endPos,E,D] at midrange ⊢ <;> omega
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨k,old,by omega,kbig,square_low g old kbig⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨j,rfl,by omega,square_new rb g t j⟩)))

private theorem ranked_suffix_avoids {rb : r≤b} (t : Equiv.Perm (Fin b)) (ta : Avoids312 t) :
    Avoids312 (rank rb t) := by
  intro x y z xy yz bad
  exact ta _ _ _ (rest_mono rb xy) (rest_mono rb yz)
    ⟨(rank_lt rb t _ _).mp bad.1,(rank_lt rb t _ _).mp bad.2⟩

private theorem three_new {rb : r≤b} {g : Equiv.Perm (Fin u)} {t : Equiv.Perm (Fin b)}
    (avoid : Avoids312 (extend rb g t)) {i j k : Fin (D b u+r)} (ij : i<j) (jk : j<k)
    {x y z : Fin r} (ix : i=markPos rb t u x) (jy : j=markPos rb t u y) (kz : k=markPos rb t u z)
    (bad : y<z ∧ z<x) : False := by
  subst i;subst j;subst k
  apply avoid _ _ _ ij jk
  change (extend rb g t _).val<(extend rb g t _).val ∧ (extend rb g t _).val<(extend rb g t _).val
  rw [new_value,new_value,new_value]
  exact ⟨Nat.add_lt_add_left bad.1 _,Nat.add_lt_add_left bad.2 _⟩

set_option maxHeartbeats 3500000 in
/-- Sufficiency of the ending insertion on actual permutations. The
no-minimum condition is used to keep the original cut; its 231 condition
alone suffices to preserve both avoidance conditions. -/
theorem extend_good {rb : r≤b} {g : Equiv.Perm (Fin u)} {t : Equiv.Perm (Fin b)}
    (base : Good (Middle.frame b (directSum g t))) (prefixOk : Middle.Avoids231Prefix t r) :
    Good (extend rb g t) := by
  obtain ⟨ga,ta,test⟩ := (Middle.consecutive_ending_test g t).mp base
  have av := extend_avoids312 (rb:=rb) ga ta prefixOk
  refine ⟨av,?_⟩
  intro i j k ij jk bad
  have ib : i.val<j.val := ij
  have jb : j.val<k.val := jk
  change (extend rb g t (extend rb g t i)).val<(extend rb g t (extend rb g t k)).val ∧
    (extend rb g t (extend rb g t k)).val<(extend rb g t (extend rb g t j)).val at bad
  have eH : E b u=b+(u+b) := rfl
  have dH : D b u=E b u+b := rfl
  rcases square_parts rb g t i with ⟨x,ix,vx⟩|⟨x,ix,vx⟩|⟨x,ix,vx⟩|⟨x,ox,ix,hx,vx⟩|⟨x,mx,ix,vx⟩ <;>
    rcases square_parts rb g t j with ⟨y,jy,vy⟩|⟨y,jy,vy⟩|⟨y,jy,vy⟩|⟨y,oy,jy,hy,vy⟩|⟨y,my,jy,vy⟩ <;>
    rcases square_parts rb g t k with ⟨z,kz,vz⟩|⟨z,kz,vz⟩|⟨z,kz,vz⟩|⟨z,oz,kz,hz,vz⟩|⟨z,mz,kz,vz⟩
  all_goals have bx := x.isLt;have by' := y.isLt;have bz := z.isLt
  all_goals try have lx := (Middle.testWord g t x).isLt
  all_goals try have ly := (Middle.testWord g t y).isLt
  all_goals try have lz := (Middle.testWord g t z).isLt
  all_goals try have rx := (rank rb t x).isLt
  all_goals try have ry := (rank rb t y).isLt
  all_goals try have rz := (rank rb t z).isLt
  all_goals first | omega | exact test x y z (by omega) (by omega) ⟨by omega,by omega⟩
                  | exact ranked_suffix_avoids t ta x y z (by omega) (by omega) ⟨by omega,by omega⟩
                  | (have order := old_mono oy oz jk;change y.val<z.val at order;omega)
                  | (have order := separated t ta oy x z (mx ▸ ij) (mz ▸ jk);change x.val<z.val at order;omega)
                  | exact three_new av ij jk mx my mz ⟨by omega,by omega⟩

theorem extend_first {rb : r≤b} (g : Equiv.Perm (Fin u)) (t : Equiv.Perm (Fin b))
    (j : Fin (D b u+r)) (hj : j.val<b) :
    (extend rb g t j).val=2*b-1-j.val := square_read_low rb g t hj

/-- At the first tail slot the largest of the b retained low labels is
preserved precisely by omitting the least terminal rank from the markings. -/
theorem extend_cut {r b u : ℕ} (rb : r<b) (g : Equiv.Perm (Fin u)) (t : Equiv.Perm (Fin b))
    (avoidZero : ∀ i : Fin b, i.val<r → (t i).val≠0)
    (j : Fin (D b u+r)) (cut : j.val=E b u) :
    (extend rb.le g t j).val=b-1 := by
  let v := t.symm (⟨0,by omega⟩ : Fin b)
  have tv : (t v).val=0 := congrArg Fin.val (t.apply_symm_apply _)
  have unmarked : r≤v.val := Nat.le_of_not_gt fun m => (avoidZero v m) tv
  let s : Fin (b-r) := ⟨v.val-r,by have := v.isLt;omega⟩
  have sid : rest rb.le s=v := Fin.ext (show r+(v.val-r)=v.val by omega)
  have zero : (rank rb.le t s).val=0 := by
    by_contra! nzero
    let z : Fin (b-r) := ⟨0,by omega⟩
    have lt : rank rb.le t ((rank rb.le t).symm z)<rank rb.le t s := by
      rw [(rank rb.le t).apply_symm_apply]
      exact Nat.pos_of_ne_zero nzero
    have lost := (rank_lt rb.le t _ _).mp lt
    rw [sid] at lost
    exact (Nat.not_lt_zero _) (tv ▸ (show (t _).val<(t v).val from lost))
  have idx : j=blankPos rb.le t u s := by
    apply Fin.ext
    change j.val=E b u+(t (rest rb.le s)).val
    rw [sid,tv,Nat.add_zero,cut]
  rw [idx]
  change insertedValue rb.le g t _=_
  rw [value_blank,zero,Nat.sub_zero]

private theorem zero_rank (t : Equiv.Perm (Fin b)) :
    ∀ i : Fin (b-0), (rank (Nat.zero_le b) t i).val=(t ⟨i.val,by have := i.isLt;omega⟩).val := by
  have eq : rank (Nat.zero_le b) t=t := by
    apply compare_ext
    intro i j
    simpa [rest] using rank_lt (Nat.zero_le b) t i j
  intro i
  rw [eq]
  rfl

theorem extend_zero (g : Equiv.Perm (Fin u)) (t : Equiv.Perm (Fin b)) :
    extend (Nat.zero_le b) g t=Middle.frame b (directSum g t) := by
  apply Equiv.ext
  intro i
  apply Fin.ext
  change insertedValue (Nat.zero_le b) g t i=_
  rcases input_cases (Nat.zero_le b) t i with ⟨k,rfl⟩|⟨k,_⟩|⟨k,rfl⟩|⟨k,_⟩
  · exact value_head _ _ _ _
  · exact Fin.elim0 k
  · rw [value_blank,zero_rank,Middle.ending _ (show b+(u+b)≤b+(u+b)+(t (rest (Nat.zero_le b) k)).val by omega)]
    simp [blankPos,rest]
    omega
  · exact Fin.elim0 k

theorem extend_last {rb : r≤b} (g : Equiv.Perm (Fin u)) (t : Equiv.Perm (Fin b))
    (bp : 0<b) (j : Fin (D b u+r)) (last : j.val+1=D b u+r) :
    (extend rb g t j).val=0 := by
  cases r with
  | zero =>
    rw [extend_zero,Middle.ending _ (show b+(u+b)≤j.val from by dsimp only [D,E] at last;omega)]
    dsimp only [D,E] at last
    omega
  | succ r =>
    let k : Fin (r+1) := Fin.last r
    have e : j=endPos b u k := Fin.ext (show j.val=D b u+r by omega)
    rw [e]
    change insertedValue rb g t (endPos b u k)=0
    rw [value_end]
    change r+1-1-r=0
    omega

end Insert

def castDeck {m n : ℕ} (h : m=n) (p : Equiv.Perm (Fin m)) : Equiv.Perm (Fin n) := h ▸ p

private theorem castDeck_val {m n : ℕ} (h : m=n) (p : Equiv.Perm (Fin m)) (j : Fin n) :
    (castDeck h p j).val=(p (Fin.cast h.symm j)).val := by cases h;rfl

private theorem castDeck_good {m n : ℕ} (h : m=n) (p : Equiv.Perm (Fin m)) :
    Good (castDeck h p) ↔ Good p := by cases h;rfl

namespace Ending
variable {n : ℕ} {p : Equiv.Perm (Fin (n+1))}

theorem order_eligible (a : Ending p) (hg : Good p) (hl : p (Fin.last n)=0) :
    Middle.Eligible a.order a.r := by
  constructor
  · intro i j k ij jk kr bad
    let x : Fin a.r := ⟨i.val,by omega⟩
    let y : Fin a.r := ⟨j.val,by omega⟩
    let z : Fin a.r := ⟨k.val,kr⟩
    exact a.selected_order_avoids231 hg hl x y z ij jk bad
  · intro i ir
    exact (a.selected_order_nonzero hg hl ⟨i.val,ir⟩).ne'

/-- Every long even-first permutation equals its explicit extension from
its uniquely located shorter core. Conversely every qualifying core
and prefix produces an admissible extension by Insert.extend_good. -/
theorem reconstruct (a : Ending p) (hg : Good p) (hl : p (Fin.last n)=0)
    (long : (p 0).val+1 < 2*(n-(p 0).val)) :
    ∃ g : Equiv.Perm (Fin (a.cut.val-2*a.b)),
      Good (Middle.frame a.b (directSum g a.order)) ∧ Middle.Eligible a.order a.r ∧
      p=castDeck (show (a.b+((a.cut.val-2*a.b)+a.b)+a.b)+a.r=n+1 from by
        have := a.size_eq;have := a.cutLarge;omega) (Insert.extend a.short.le g a.order) := by
  obtain ⟨g,repr⟩ := a.reduced_middle_form hg hl long
  let u := a.cut.val-2*a.b
  have height : a.b+(u+a.b)=a.cut.val := by dsimp only [u];have := a.cutLarge;omega
  have rc : (a.b+(u+a.b)+a.b)=a.cut.val+a.b := by omega
  have ex : (a.b+(u+a.b)+a.b)+a.r=n+1 := by have := a.size_eq;omega
  let q := castDeck ex (Insert.extend a.short.le g a.order)
  have baseEq : a.reduced=castDeck rc (Middle.frame a.b (directSum g a.order)) := by
    apply Equiv.ext
    intro i
    apply Fin.ext
    rw [castDeck_val]
    exact repr i
  have base : Good (Middle.frame a.b (directSum g a.order)) :=
    (castDeck_good rc _).mp (baseEq ▸ a.reduced_good hg hl long)
  have eligible := a.order_eligible hg hl
  have qgood : Good q := (castDeck_good ex _).mpr (Insert.extend_good base eligible.1)
  have endq : q (Fin.last n)=0 := by
    apply Fin.ext
    rw [show q=castDeck ex (Insert.extend a.short.le g a.order) from rfl,castDeck_val]
    exact Insert.extend_last g a.order a.positive _ (show n+1 = (a.b+(u+a.b)+a.b)+a.r from ex.symm)
  have pre (j : Fin (n+1)) (hj : j<a.cut) : p j=q j := by
    apply Fin.ext
    rw [show q=castDeck ex (Insert.extend a.short.le g a.order) from rfl,castDeck_val]
    have h : j.val<a.cut.val := hj
    let k : Fin (a.cut.val+a.b) := ⟨j.val,by omega⟩
    have eq1 := a.reduced_head k (show j.val<a.cut.val from h)
    have got := repr k
    have newv := Insert.in_head a.short.le g a.order (i:=Fin.cast ex.symm j)
      (show j.val<a.b+(u+a.b) by omega)
    exact eq1.symm.trans (got.trans newv.symm)
  have zero : p 0=q 0 := pre 0 (show 0<a.cut.val by have := a.positive;have := a.cutLarge;omega)
  have qlong : (q 0).val+1<2*(n-(q 0).val) := zero ▸ long
  obtain ⟨z⟩ := has_ending qgood endq qlong
  have eqb : a.b=z.b := by have h := a.first;rw [zero] at h;have := z.first;omega
  have qcut : (q a.cut).val=a.b-1 := by
    rw [show q=castDeck ex (Insert.extend a.short.le g a.order) from rfl,castDeck_val]
    exact Insert.extend_cut a.short g a.order eligible.2 _ height.symm
  have eqcut : a.cut=z.cut := q.injective (Fin.ext (qcut.trans (by rw [eqb];exact z.cutValue.symm)))
  exact ⟨g,base,eligible,ending_unique a z hg qgood hl endq eqcut pre⟩

end Ending

/-- The finite parameters for every component strictly beyond the
high-first corridor. All combinatorial tests involve only g, t and
their explicit middle word, each shorter than the full component. -/
structure LongCode (n : ℕ) where
  b : ℕ
  u : ℕ
  r : ℕ
  g : Equiv.Perm (Fin u)
  t : Equiv.Perm (Fin b)
  b_pos : 0<b
  r_short : r<b
  pastBoundary : 0<u+r
  size_eq : (b+(u+b)+b)+r=n+1
  firstAvoid : Avoids312 g
  terminalAvoid : Avoids312 t
  highAvoid : ∀ i j k : Fin (b+u), i<j → j<k →
    ¬(Middle.testWord g t i<Middle.testWord g t k ∧ Middle.testWord g t k<Middle.testWord g t j)
  eligible : Middle.Eligible t r

namespace LongCode

private theorem basis {n : ℕ} (c : LongCode n) : Good (Middle.frame c.b (directSum c.g c.t)) :=
  (Middle.consecutive_ending_test _ _).mpr ⟨c.firstAvoid,c.terminalAvoid,c.highAvoid⟩

noncomputable def realize {n : ℕ} (c : LongCode n) : HeadDeck n := by
  let p := castDeck c.size_eq (Insert.extend c.r_short.le c.g c.t)
  refine ⟨p,(castDeck_good _ _).mpr (Insert.extend_good c.basis c.eligible.1),Fin.ext ?_⟩
  change (castDeck c.size_eq _ (Fin.last n)).val=0
  rw [castDeck_val]
  exact Insert.extend_last _ _ c.b_pos _ c.size_eq.symm

private def cut {n : ℕ} (c : LongCode n) : Fin (n+1) :=
  ⟨c.b+(c.u+c.b),by have := c.size_eq;have := c.b_pos;omega⟩

private theorem first {n : ℕ} (c : LongCode n) : (c.realize.val 0).val+1=2*c.b := by
  change (castDeck c.size_eq _ 0).val+1=_
  rw [castDeck_val,Insert.extend_first c.g c.t _ c.b_pos]
  change 2*c.b-1-0+1=2*c.b
  have := c.b_pos
  omega

private theorem cut_read {n : ℕ} (c : LongCode n) : (c.realize.val c.cut).val=c.b-1 := by
  change (castDeck c.size_eq _ c.cut).val=_
  rw [castDeck_val]
  exact Insert.extend_cut c.r_short _ _ c.eligible.2 _ rfl

private theorem past {n : ℕ} (c : LongCode n) :
    (c.realize.val 0).val+1<2*(n-(c.realize.val 0).val) := by
  have := c.first;have := c.pastBoundary;have := c.size_eq;omega

private theorem cast_injective {m n : ℕ} (size : m=n) : Function.Injective (castDeck size) := by
  cases size
  exact fun _ _ e => e

private theorem inputs_determine {b u r : ℕ} (rb : r≤b) (g g' : Equiv.Perm (Fin u)) (t t' : Equiv.Perm (Fin b))
    (eq : Insert.extend rb g t=Insert.extend rb g' t') : g=g' ∧ t=t' := by
  apply Middle.block_injective
  apply Equiv.ext
  intro s
  let i : Fin ((b+(u+b)+b)+r) := ⟨b+s.val,by have := s.isLt;omega⟩
  have ht : i.val<Insert.E b u := show b+s.val<b+(u+b) by omega
  have vals := congrArg (fun p : Equiv.Perm (Fin ((b+(u+b)+b)+r)) => (p i).val) eq
  change (Insert.extend rb g t i).val=(Insert.extend rb g' t' i).val at vals
  rw [Insert.in_head _ _ _ ht,Insert.in_head _ _ _ ht] at vals
  change (Middle.frame b (directSum g t) (Middle.middleIndex b s)).val=
    (Middle.frame b (directSum g' t') (Middle.middleIndex b s)).val at vals
  rw [Middle.frame_mid_index,Middle.frame_mid_index] at vals
  exact Fin.ext (Nat.add_left_cancel vals)

theorem realize_injective (n : ℕ) : Function.Injective (realize (n:=n)) := by
  intro x y eq
  have decks := congrArg Subtype.val eq
  have val0 (j : Fin (n+1)) : x.realize.val j=y.realize.val j := by rw [decks]
  have firstX := x.first
  rw [val0] at firstX
  have eb : x.b=y.b := by have := y.first;omega
  have cutx := x.cut_read
  rw [val0] at cutx
  have equalCuts : x.cut=y.cut := y.realize.val.injective
    (Fin.ext (cutx.trans (by rw [eb];exact y.cut_read.symm)))
  have cv := congrArg Fin.val equalCuts
  change x.b+(x.u+x.b)=y.b+(y.u+y.b) at cv
  have eu : x.u=y.u := by omega
  have er : x.r=y.r := by have := x.size_eq;have := y.size_eq;omega
  cases x with
  | mk b u r g t bp rs past len ga ta qa ok =>
    cases y with
    | mk b' u' r' g' t' bp' rs' past' len' ga' ta' qa' ok' =>
      dsimp only at eb eu er
      subst b';subst u';subst r'
      change castDeck len (Insert.extend rs.le g t)=castDeck len (Insert.extend rs.le g' t') at decks
      obtain ⟨rfl,rfl⟩ := inputs_determine rs.le g g' t t' (cast_injective len decks)
      rfl

theorem realize_range {n : ℕ} (p : HeadDeck n) : (∃ c : LongCode n, c.realize=p) ↔
    (p.val 0).val+1<2*(n-(p.val 0).val) := by
  constructor
  · rintro ⟨c,rfl⟩
    exact c.past
  · intro long
    obtain ⟨a⟩ := has_ending p.property.1 p.property.2 long
    obtain ⟨g,base,eligible,eq⟩ := a.reconstruct p.property.1 p.property.2 long
    obtain ⟨ga,ta,qa⟩ := (Middle.consecutive_ending_test _ _).mp base
    have ax := a.first;have len := a.size_eq;have hc := a.cutLarge
    let c : LongCode n := ⟨a.b,a.cut.val-2*a.b,a.r,g,a.order,a.positive,a.short,by omega,
      by omega,ga,ta,qa,eligible⟩
    exact ⟨c,Subtype.ext eq.symm⟩

end LongCode

def WeakHigh (n : ℕ) := {p : HeadDeck n // 2*(n-(p.val 0).val)≤(p.val 0).val+1}

private def weakHighEquiv (n : ℕ) :
    (Σ m : Fin ((n+1)/3+1), FirstClass (n+1) (n+1-m.val)) ≃ WeakHigh n where
  toFun v := ⟨⟨v.2.val,v.2.property.1,by
      obtain ⟨_,hl,_⟩ := v.2.property.2
      exact Fin.ext hl⟩,by
    obtain ⟨_,_,ha⟩ := v.2.property.2
    change (v.2.val 0).val+1=n+1-v.1.val at ha
    change 2*(n-(v.2.val 0).val)≤(v.2.val 0).val+1
    have := v.1.isLt
    omega⟩
  invFun v := ⟨⟨n-(v.val.val 0).val,by have := v.property;have := (v.val.val 0).isLt;omega⟩,
    v.val.val,v.val.property.1,by omega,congrArg Fin.val v.val.property.2,by
      change (v.val.val 0).val+1=n+1-(n-(v.val.val 0).val)
      have := (v.val.val 0).isLt;omega⟩
  left_inv := by
    rintro ⟨m,⟨p,hp,pos,hl,ha⟩⟩
    change (p 0).val+1=n+1-m.val at ha
    have := m.isLt
    have eq : n-(p 0).val=m.val := by omega
    cases m with | mk m hm =>
      change n-(p 0).val=m at eq
      subst m
      rfl
  right_inv _ := rfl

theorem weak_high_count (n : ℕ) : Nat.card (WeakHigh n)=2^((n+1)/3) := by
  classical
  let (m : Fin ((n+1)/3+1)) : Finite (FirstClass (n+1) (n+1-m.val)) := by unfold FirstClass;infer_instance
  rw [Nat.card_congr (weakHighEquiv n).symm,Nat.card_sigma]
  calc
    _ = ∑ m : Fin ((n+1)/3+1), 2^(m.val-1) := by
      apply Finset.sum_congr rfl
      intro m _
      have := m.isLt
      rw [high_first_count (by omega) (by omega) (by omega)]
      congr 1
      omega
    _ = _ := by rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => 2^(j-1))];exact powers_sum _

/-- Exact counting reduction at every component size. The second term
uses the two shorter permutations and the three explicitly bounded lengths. -/
theorem exact_decomposition (n : ℕ) :
    Nat.card (HeadDeck n)=2^((n+1)/3)+Nat.card (LongCode n) := by
  classical
  let P := fun p : HeadDeck n => 2*(n-(p.val 0).val)≤(p.val 0).val+1
  let f (c : LongCode n) : {p : HeadDeck n // ¬P p} := ⟨c.realize,c.past.not_ge⟩
  have bij : Function.Bijective f := by
    constructor
    · intro x y eq
      exact LongCode.realize_injective n (congrArg Subtype.val eq)
    · intro p
      obtain ⟨c,eq⟩ := (LongCode.realize_range p.val).mpr (lt_of_not_ge p.property)
      exact ⟨c,Subtype.ext eq⟩
  let : Finite (LongCode n) := Finite.of_injective LongCode.realize (LongCode.realize_injective n)
  let : Finite (WeakHigh n) := by unfold WeakHigh;infer_instance
  let e : WeakHigh n ⊕ LongCode n ≃ HeadDeck n :=
    (Equiv.sumCongr (Equiv.refl _) (Equiv.ofBijective f bij)).trans (Equiv.sumCompl P)
  rw [Nat.card_congr e.symm,Nat.card_sum,weak_high_count]


/-- Admissible indices for the finite sum. Once b and r are given,
the other middle size is forced by the original deck size. -/
def Parameters (n : ℕ) := {v : (Σ b : Fin (n+1), Fin b.val) //
  3*v.1.val<n+1 ∧ 3*v.1.val+v.2.val≤n+1}

namespace Parameters
def half {n : ℕ} (v : Parameters n) : ℕ := v.val.1.val
def added {n : ℕ} (v : Parameters n) : ℕ := v.val.2.val
def middle {n : ℕ} (v : Parameters n) : ℕ := n+1-3*v.half-v.added
end Parameters

/-- Both permutations in this finite count are strictly shorter than
the original component. Each test is a classical subsequence test. -/
def PassingPairs (b u r : ℕ) := {z : Equiv.Perm (Fin u) × Equiv.Perm (Fin b) //
  Avoids312 z.1 ∧ Avoids312 z.2 ∧
  (∀ i j k : Fin (b+u), i<j → j<k →
    ¬(Middle.testWord z.1 z.2 i<Middle.testWord z.1 z.2 k ∧ Middle.testWord z.1 z.2 k<Middle.testWord z.1 z.2 j)) ∧
  Middle.Eligible z.2 r}

private def codeByParameters (n : ℕ) :
    (Σ v : Parameters n, PassingPairs v.half v.middle v.added) ≃ LongCode n where
  toFun z := by
    let b := z.1.half
    let u := z.1.middle
    let r := z.1.added
    have cut : 3*b<n+1 ∧ 3*b+r≤n+1 := z.1.property
    have rs : r<b := z.1.val.2.isLt
    have uv : u=n+1-3*b-r := rfl
    exact ⟨b,u,r,z.2.val.1,z.2.val.2,by omega,rs,by omega,by omega,z.2.property.1,
      z.2.property.2.1,z.2.property.2.2.1,z.2.property.2.2.2⟩
  invFun c := by
    have len := c.size_eq
    have past := c.pastBoundary
    let v : Parameters n := ⟨⟨⟨c.b,by omega⟩,⟨c.r,c.r_short⟩⟩,by change 3*c.b<n+1 ∧ 3*c.b+c.r≤n+1;omega⟩
    have eq : c.u=v.middle := show c.u=n+1-3*c.b-c.r by omega
    let z : PassingPairs c.b c.u c.r := ⟨(c.g,c.t),c.firstAvoid,c.terminalAvoid,c.highAvoid,c.eligible⟩
    exact ⟨v,eq ▸ z⟩
  left_inv := by
    rintro ⟨⟨⟨⟨b,bl⟩,⟨r,rs⟩⟩,test⟩,z⟩
    rfl
  right_inv := by
    rintro ⟨b,u,r,g,t,bp,rs,positive,len,ga,ta,hi,ok⟩
    have eq : u=n+1-3*b-r := by omega
    subst u
    rfl

instance (n : ℕ) : Fintype (Parameters n) := by unfold Parameters;infer_instance
instance (b u r : ℕ) : Finite (PassingPairs b u r) := by unfold PassingPairs;infer_instance

noncomputable def finiteHeadCount (n : ℕ) : ℕ := by
  classical
  exact 2^((n+1)/3) + ∑ v : Parameters n, Nat.card (PassingPairs v.half v.middle v.added)

theorem finite_head_count_correct (n : ℕ) : Nat.card (HeadDeck n)=finiteHeadCount n := by
  classical
  rw [exact_decomposition,Nat.card_congr (codeByParameters n).symm,Nat.card_sigma]
  rfl

/-- An exact all-size count on shorter pairs. Evaluation of the periodic
and two long-head families is the extra step to the published Lambert form. -/
theorem unrestricted_finite_pair_sum (n : ℕ) :
    Nat.card (GoodDeck (n+1))=∑ j : Fin (n+1),
      finiteHeadCount j.val*(if n=j.val then 1 else 2^(n-j.val-1)) := by
  rw [unrestricted_from_heads]
  simp only [finite_head_count_correct]


namespace Middle
variable {u b : ℕ}

private def start (u : ℕ) (i : Fin b) : Fin (u+b) := ⟨i.val,by omega⟩
private def offset (b : ℕ) (i : Fin u) : Fin (u+b) := ⟨b+i.val,by omega⟩
private def reverseSite (u : ℕ) (i : Fin b) : Fin (b+u) := ⟨b-1-i.val,by omega⟩

private theorem early_word (g : Equiv.Perm (Fin u)) (t : Equiv.Perm (Fin b)) (i : Fin b) :
    testWord g t (reverseSite u i)=directSum g t (start u i) := by
  rw [testWord,dif_pos (show (reverseSite u i).val<b from by change b-1-i.val<b;omega)]
  congr 1
  exact Fin.ext (show b-1-(b-1-i.val)=i.val by omega)

private theorem late_word (g : Equiv.Perm (Fin u)) (t : Equiv.Perm (Fin b)) (i : Fin u) :
    testWord g t (suffixInput b i)=directSum g t (offset b (g i)) := by
  rw [testWord,dif_neg (show ¬(suffixInput b i).val<b from by change ¬b+i.val<b;omega)]
  simp only [suffixInput,Nat.add_sub_cancel_left]
  rfl

private theorem word_cases (i : Fin (b+u)) :
    (∃ j : Fin b, i=reverseSite u j) ∨ (∃ j : Fin u, i=suffixInput b j) := by
  by_cases left : i.val<b
  · let j : Fin b := ⟨b-1-i.val,by omega⟩
    exact Or.inl ⟨j,Fin.ext (show i.val=b-1-(b-1-i.val) by omega)⟩
  · let j : Fin u := ⟨i.val-b,by have := i.isLt;omega⟩
    exact Or.inr ⟨j,Fin.ext (show i.val=b+(i.val-b) by omega)⟩

private theorem mid_zero {g : Equiv.Perm (Fin u)} {t : Equiv.Perm (Fin b)}
    {i : Fin b} (zero : (directSum g t (start u i)).val=0) (j : Fin u) :
    0<(directSum g t (offset b j)).val := by
  by_contra! ez
  have eq : offset b j=start u i := (directSum g t).injective (Fin.ext (by omega))
  have ev := congrArg Fin.val eq
  change b+j.val=i.val at ev
  omega

/-- Condition for the long middle whose first indecomposable block
contains its minimum among the initial b sites. Its two overlapping
standardized subwords coincide, and both components are layered. -/
theorem periodic_middle_test (g : Equiv.Perm (Fin u)) (t : Equiv.Perm (Fin b)) (bu : b≤u)
    (zero : ∃ i : Fin b, (directSum g t (start u i)).val=0) :
    Good (frame b (directSum g t)) ↔ Layered g ∧ Layered t ∧
      ∀ i j : Fin u, g i<g j ↔ directSum g t (offset b i)<directSum g t (offset b j) := by
  let s := directSum g t
  obtain ⟨z,z0⟩ := zero
  rw [consecutive_ending_test]
  constructor
  · rintro ⟨ga,ta,sq⟩
    have sm : StrictMono (fun i => s (offset b (g i))) := by
      intro i j ij
      have ne : s (offset b (g i)) ≠ s (offset b (g j)) := by
        intro eq
        have v := congrArg Fin.val (s.injective eq)
        change b+(g i).val=b+(g j).val at v
        exact ij.ne (g.injective (Fin.ext (by omega)))
      by_contra! neg
      apply sq (reverseSite u z) (suffixInput b i) (suffixInput b j)
        (show b-1-z.val<b+i.val by omega) (show b+i.val<b+j.val by omega)
      rw [early_word,late_word,late_word]
      exact ⟨show (directSum g t (start u z)).val<(directSum g t (offset b (g j))).val from
        z0 ▸ mid_zero z0 _,lt_of_le_of_ne neg ne.symm⟩
    have sa := (avoid312_sum g t).mpr ⟨ga,ta⟩
    have gl : Layered g := by
      refine ⟨ga,?_⟩
      intro i j k ij jk bad
      exact sa (offset b (g k)) (offset b (g i)) (offset b (g j))
        (Nat.add_lt_add_left (show (g k).val<(g i).val from bad.1) b)
        (Nat.add_lt_add_left (show (g i).val<(g j).val from bad.2) b)
        ⟨sm ij,sm jk⟩
    have invol := ((layered_iff_involution g).mp gl).2
    have matchOrder (i j : Fin u) : g i<g j ↔ s (offset b i)<s (offset b j) := by
      have e : s (offset b (g (g i)))<s (offset b (g (g j))) ↔ g i<g j := sm.lt_iff_lt
      simpa only [invol] using e.symm
    refine ⟨gl,⟨ta,?_⟩,matchOrder⟩
    intro i j k ij jk bad
    let lift (v : Fin b) : Fin u := ⟨u-b+v.val,by omega⟩
    have lv (v : Fin b) : s (offset b (lift v))=(t v).natAdd u := by
      have eq : offset b (lift v)=v.natAdd u := Fin.ext (show b+(u-b+v.val)=u+v.val by omega)
      rw [eq];exact directSum_right _ _ _
    have mt (v w : Fin b) : g (lift v)<g (lift w) ↔ t v<t w := by
      rw [matchOrder,lv,lv,Fin.natAdd_lt_natAdd_iff]
    exact gl.2 (lift i) (lift j) (lift k) (Nat.add_lt_add_left (show i.val<j.val from ij) _)
      (Nat.add_lt_add_left (show j.val<k.val from jk) _) ⟨(mt k i).mpr bad.1,(mt i j).mpr bad.2⟩
  · rintro ⟨gl,tl,matchOrder⟩
    have sa := (avoid312_sum g t).mpr ⟨gl.1,tl.1⟩
    have invol := ((layered_iff_involution g).mp gl).2
    have sm : StrictMono (fun i => directSum g t (offset b (g i))) := by
      intro i j ij
      apply (matchOrder (g i) (g j)).mp
      simpa only [invol] using ij
    have read (v : Fin b) : (directSum g t (start u v)).val=(g ⟨v.val,by omega⟩).val :=
      inLeft _ _ _ (show v.val<u by omega)
    refine ⟨gl.1,tl.1,?_⟩
    intro i j k ij jk bad
    rcases word_cases i with ⟨x,rfl⟩|⟨x,rfl⟩ <;>
      rcases word_cases j with ⟨y,rfl⟩|⟨y,rfl⟩ <;>
      rcases word_cases k with ⟨z,rfl⟩|⟨z,rfl⟩ <;>
      simp only [early_word,late_word] at bad <;>
      change (Fin.val _)<(Fin.val _) at ij jk <;>
      dsimp only [reverseSite,suffixInput] at ij jk <;>
      first | omega | exact (sm (show y<z by omega)).not_gt bad.2
            | exact sa (start u y) (start u x) (offset b (g z)) (show y.val<x.val by omega)
                (show x.val<b+(g z).val by omega) bad
            | (change (directSum g t _).val<(directSum g t _).val ∧ (directSum g t _).val<(directSum g t _).val at bad;
               rw [read,read,read] at bad;
               exact gl.2 ⟨z.val,by omega⟩ ⟨y.val,by omega⟩ ⟨x.val,by omega⟩
                 (show z.val<y.val by omega) (show y.val<x.val by omega) bad)

end Middle

namespace Layers

/-- An ascent of a layered permutation separates the entire interval on
its left from the entire interval on its right. -/
theorem across_ascent {m : ℕ} {p : Equiv.Perm (Fin m)} (layers : Layered p)
    {i j x y : Fin m} (ij : i<j) (rise : p i<p j) (xi : x≤ i) (jy : j≤y) : p x<p y := by
  have iy : p i<p y := by
    rcases jy.eq_or_lt with eq|lt
    · simpa only [←eq] using rise
    · rcases lt_trichotomy (p y) (p i) with lo|eq|hi
      · exact False.elim (layers.2 i j y ij lt ⟨lo,rise⟩)
      · exact False.elim ((ij.trans lt).ne (p.injective eq).symm)
      · exact hi
  rcases xi.eq_or_lt with eq|lt
  · simpa only [eq] using iy
  · rcases lt_trichotomy (p x) (p y) with hi|eq|lo
    · exact hi
    · exact False.elim ((lt.trans (ij.trans_le jy)).ne (p.injective eq))
    · exact False.elim (layers.1 x i y lt (ij.trans_le jy) ⟨iy,lo⟩)

def Ascent {m : ℕ} (p : Equiv.Perm (Fin m)) (k : ℕ) : Prop :=
  ∃ x y : Fin m, x.val=k ∧ y.val=k+1 ∧ p x<p y

private theorem find_ascent {m : ℕ} (p : Equiv.Perm (Fin m)) {i j : Fin m}
    (ij : i<j) (up : p i<p j) : ∃ k : ℕ, i.val≤k ∧ k<j.val ∧ Ascent p k := by
  by_contra! none
  have down (a : ℕ) (bounds : i.val≤a ∧ a≤j.val) :
      ∀ x : Fin m, x.val=a → p x≤p i := by
    induction a with
    | zero =>
      intro x hx
      have eq : x=i := Fin.ext (by omega)
      rw [eq]
    | succ a ih =>
      intro x hx
      by_cases same : a+1=i.val
      · have eq : x=i := Fin.ext (by omega)
        rw [eq]
      · let v : Fin m := ⟨a,by have := x.isLt;omega⟩
        have prev := ih ⟨by omega,by omega⟩ v rfl
        have notRise : ¬ p v<p x := fun r => none a (by omega) (by omega) ⟨v,x,rfl,hx,r⟩
        exact (le_of_not_gt notRise).trans prev
  exact up.not_ge (down j.val ⟨ij.le,le_rfl⟩ j rfl)

/-- The entire relative order is read from the consecutive ascent flags. -/
theorem between_iff {m : ℕ} {p : Equiv.Perm (Fin m)} (layers : Layered p)
    {i j : Fin m} (ij : i<j) :
    p i<p j ↔ ∃ k : ℕ, i.val≤k ∧ k<j.val ∧ Ascent p k := by
  refine ⟨find_ascent p ij,?_⟩
  rintro ⟨k,ik,kj,x,y,hx,hy,rise⟩
  apply across_ascent layers (show x.val<y.val by omega) rise
  · exact show i.val≤x.val by omega
  · exact show y.val≤j.val by omega

private theorem all_order_of_forward {m n l : ℕ} {f : Fin m → Fin n} {g : Fin m → Fin l}
    (fi : Function.Injective f) (gi : Function.Injective g)
    (h : ∀ i j, i<j → (f i<f j ↔ g i<g j)) (i j : Fin m) : f i<f j ↔ g i<g j := by
  rcases lt_trichotomy i j with ij|eq|ji
  · exact h _ _ ij
  · rw [eq];simp
  · have same := h _ _ ji
    have fd := fi.ne ji.ne
    have gd := gi.ne ji.ne
    simpa only [not_lt,le_iff_lt_or_eq,Eq.comm (a:=f i) (b:=f j),Eq.comm (a:=g i) (b:=g j),
      fd,gd,or_false] using same.not

private def boundaryFlags {m : ℕ} (p : Equiv.Perm (Fin m)) (k : Fin (m-1)) : Bool :=
  decide ((p ⟨k.val,by omega⟩).val<(p ⟨k.val+1,by have := k.isLt;omega⟩).val)

private theorem asc_at {m : ℕ} (p : Equiv.Perm (Fin m)) (k : Fin (m-1)) :
    Ascent p k.val ↔ boundaryFlags p k=true := by
  simp only [boundaryFlags,decide_eq_true_eq]
  constructor
  · rintro ⟨x,y,ex,ey,up⟩
    have e1 : x=⟨k.val,by omega⟩ := Fin.ext ex
    have e2 : y=⟨k.val+1,by have := k.isLt;omega⟩ := Fin.ext ey
    exact show (p _).val<(p _).val from (show p _<p _ from e1 ▸ e2 ▸ up)
  · intro rise;exact ⟨_,_,rfl,rfl,rise⟩

theorem flags_injective {m : ℕ} (p q : Equiv.Perm (Fin m)) (lp : Layered p) (lq : Layered q)
    (eq : boundaryFlags p=boundaryFlags q) : p=q := by
  apply compare_ext
  apply all_order_of_forward p.injective q.injective
  intro i j ij
  rw [between_iff lp ij,between_iff lq ij]
  apply exists_congr
  intro k
  apply and_congr_right
  intro _
  apply and_congr_right
  intro kj
  let v : Fin (m-1) := ⟨k,by have := j.isLt;omega⟩
  exact (asc_at p v).trans (eq ▸ (asc_at q v).symm)

private theorem layered_card (m : ℕ) : Nat.card {p : Equiv.Perm (Fin m) // Layered p}=2^(m-1) := by
  let e := Equiv.subtypeEquivRight (fun p : Equiv.Perm (Fin m) => layered_iff_involution p)
  rw [Nat.card_congr e]
  cases m with
  | zero => simpa using tail_empty
  | succ m => simpa using tail_count m

/-- A layered permutation exists for each choice of adjacent ascent
flags, uniquely, including when the length is zero or one. -/
theorem flags_bijective (m : ℕ) : Function.Bijective
    (fun p : {s : Equiv.Perm (Fin m) // Layered s} => boundaryFlags p.val) := by
  classical
  let f := fun p : {s : Equiv.Perm (Fin m) // Layered s} => boundaryFlags p.val
  have inj : Function.Injective f := fun x y eq => Subtype.ext (flags_injective _ _ x.property y.property eq)
  have card : Fintype.card {s : Equiv.Perm (Fin m) // Layered s}=Fintype.card (Fin (m-1) → Bool) := by
    rw [←Nat.card_eq_fintype_card,layered_card,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
  exact (Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,card⟩

end Layers

namespace Periodic
open Layers
variable {u b : ℕ}

private theorem layered_sum (g : Equiv.Perm (Fin u)) (t : Equiv.Perm (Fin b)) (gl : Layered g) (tl : Layered t) :
    Layered (directSum g t) := by
  apply (layered_iff_involution _).mpr
  exact (tail_directSum_iff g t).mpr ⟨(layered_iff_involution g).mp gl,(layered_iff_involution t).mp tl⟩

private theorem asc_compare {m : ℕ} (p : Equiv.Perm (Fin m)) (k : ℕ) (h : k+1<m) :
    Ascent p k ↔ (p ⟨k,by omega⟩).val<(p ⟨k+1,h⟩).val := by
  constructor
  · rintro ⟨i,j,hi,hj,up⟩
    have e1 : i=⟨k,by omega⟩ := Fin.ext hi
    have e2 : j=⟨k+1,h⟩ := Fin.ext hj
    exact show (p _).val<(p _).val from (show p _<p _ from e1 ▸ e2 ▸ up)
  · intro rise;exact ⟨_,_,rfl,rfl,rise⟩

private theorem asc_left (g : Equiv.Perm (Fin u)) (t : Equiv.Perm (Fin b))
    (k : ℕ) (h : k+1<u) : Ascent (directSum g t) k ↔ Ascent g k := by
  rw [asc_compare _ _ (show k+1<u+b by omega),asc_compare _ _ h]
  rw [Middle.inLeft _ _ _ (show k<u by omega),Middle.inLeft _ _ _ h]

private theorem asc_boundary (g : Equiv.Perm (Fin u)) (t : Equiv.Perm (Fin b))
    (uPos : 0<u) (bPos : 0<b) : Ascent (directSum g t) (u-1) := by
  apply (asc_compare _ _ (show u-1+1<u+b by omega)).mpr
  rw [Middle.inLeft _ _ _ (show u-1<u by omega),Middle.inRight _ _ _ (show u≤u-1+1 by omega)]
  omega

private theorem asc_right (g : Equiv.Perm (Fin u)) (t : Equiv.Perm (Fin b))
    (k : ℕ) (h : k+1<b) : Ascent (directSum g t) (u+k) ↔ Ascent t k := by
  rw [asc_compare _ _ (show u+k+1<u+b by omega),asc_compare _ _ h,
    Middle.inRight _ _ _ (show u≤u+k by omega),Middle.inRight _ _ _ (show u≤u+k+1 by omega)]
  simp only [Nat.add_sub_cancel_left,Nat.add_assoc,Nat.add_lt_add_iff_left]

def Overlap (g : Equiv.Perm (Fin u)) (t : Equiv.Perm (Fin b)) : Prop :=
  ∀ k : ℕ, k+1<u → (Ascent g k ↔ Ascent (directSum g t) (b+k))

private theorem order_iff_overlap (g : Equiv.Perm (Fin u)) (t : Equiv.Perm (Fin b))
    (gl : Layered g) (tl : Layered t) :
    (∀ i j : Fin u, g i<g j ↔ directSum g t (Middle.offset b i)<directSum g t (Middle.offset b j)) ↔
    Overlap g t := by
  constructor
  · intro ord k h
    rw [asc_compare _ _ h,asc_compare _ _ (show b+k+1<u+b by omega)]
    simpa only [Middle.offset,Fin.lt_def,Nat.add_assoc] using ord ⟨k,by omega⟩ ⟨k+1,h⟩
  · intro overlap
    apply Layers.all_order_of_forward g.injective
      ((directSum g t).injective.comp (show Function.Injective (Middle.offset (u:=u) b) from by
        intro x y eq
        have v := congrArg Fin.val eq
        change b+x.val=b+y.val at v
        exact Fin.ext (by omega)))
    intro i j ij
    simp only [Function.comp_apply]
    rw [between_iff gl ij,between_iff (layered_sum g t gl tl)
      (show (Middle.offset b i).val<(Middle.offset b j).val from Nat.add_lt_add_left (show i.val<j.val from ij) _)]
    constructor
    · rintro ⟨k,ik,kj,asc⟩
      exact ⟨b+k,show b+i.val≤b+k by omega,show b+k<b+j.val by omega,(overlap k (by omega)).mp asc⟩
    · rintro ⟨k,ik,kj,asc⟩
      change b+i.val≤k at ik
      change k<b+j.val at kj
      refine ⟨k-b,by omega,by omega,(overlap (k-b) (by omega)).mpr ?_⟩
      rwa [show b+(k-b)=k by omega]

private def flag (bp : 0<b) (t : Equiv.Perm (Fin b)) (u k : ℕ) : Bool :=
  if _small : k+1<u then flag bp t u (k+b)
  else if k+1=u then true
  else if h : k-u<b-1 then Layers.boundaryFlags t ⟨k-u,h⟩ else false
termination_by u-k
decreasing_by omega

private theorem flag_shift (bp : 0<b) (t : Equiv.Perm (Fin b)) (k : ℕ) (small : k+1<u) :
    flag bp t u k=flag bp t u (b+k) := by
  rw [flag,dif_pos small,Nat.add_comm k b]

private theorem flag_at (bp : 0<b) (t : Equiv.Perm (Fin b)) (uPos : 0<u) :
    flag bp t u (u-1)=true := by rw [flag];simp [show u-1+1=u by omega]

private theorem flag_after (bp : 0<b) (t : Equiv.Perm (Fin b)) (k : ℕ) (small : k+1<b) :
    flag bp t u (u+k)=true ↔ Ascent t k := by
  rw [flag]
  simp only [show ¬u+k+1<u by omega,show u+k+1≠u by omega,if_false,
    Nat.add_sub_cancel_left,show k<b-1 by omega,dif_pos]
  exact (Layers.asc_at t ⟨k,by omega⟩).symm

private theorem whole_word (bp : 0<b) (uPos : 0<u) (t : Equiv.Perm (Fin b)) (g : Equiv.Perm (Fin u))
    (input : ∀ k, k+1<u → (Ascent g k ↔ flag bp t u k=true)) (k : ℕ) (allow : k+1<u+b) :
    Ascent (directSum g t) k ↔ flag bp t u k=true := by
  by_cases left : k+1<u
  · exact (asc_left g t k left).trans (input k left)
  by_cases mid : k+1=u
  · have last : k=u-1 := by omega
    subst k
    exact iff_of_true (asc_boundary _ _ uPos bp) (flag_at _ _ uPos)
  · obtain ⟨j,eq⟩ : ∃ j,k=u+j := ⟨k-u,by omega⟩
    subst k
    exact (asc_right g t j (by omega)).trans (flag_after bp t j (by omega)).symm

private theorem flags_forced (bp : 0<b) (uPos : 0<u) (g : Equiv.Perm (Fin u)) (t : Equiv.Perm (Fin b))
    (ov : Overlap g t) (k : ℕ) (avail : k+1<u+b) :
    Ascent (directSum g t) k ↔ flag bp t u k=true := by
  by_cases small : k+1<u
  · rw [asc_left _ _ _ small,ov k small,flag_shift bp t k small]
    exact flags_forced bp uPos g t ov (b+k) (by omega)
  by_cases mid : k+1=u
  · have last : k=u-1 := by omega
    subst k
    exact iff_of_true (asc_boundary _ _ uPos bp) (flag_at _ _ uPos)
  · obtain ⟨j,eq⟩ : ∃ j,k=u+j := ⟨k-u,by omega⟩
    subst k
    exact (asc_right g t j (by omega)).trans (flag_after bp t j (by omega)).symm
termination_by u-k
decreasing_by omega

private theorem initial_rise (bp : 0<b) (bu : b≤u) (g : Equiv.Perm (Fin u)) (t : Equiv.Perm (Fin b))
    (ov : Overlap g t) : ∃ k, k<b ∧ Ascent (directSum g t) k := by
  have step (k : ℕ) (ku : k<u) (h : Ascent (directSum g t) k) :
      ∃ j, j<b ∧ Ascent (directSum g t) j := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_cases small : k<b
      · exact ⟨k,small,h⟩
      have prev : k-b+1<u := by omega
      apply ih (k-b) (by omega) (by omega)
      apply (asc_left _ _ _ prev).mpr
      apply (ov _ prev).mpr
      rwa [show b+(k-b)=k by omega]
  exact step (u-1) (by omega) (asc_boundary _ _ (by omega) bp)

private theorem first_minimum (bp : 0<b) (bu : b≤u) (g : Equiv.Perm (Fin u)) (t : Equiv.Perm (Fin b))
    (gl : Layered g) (tl : Layered t) (ov : Overlap g t) :
    ∃ i : Fin b, (directSum g t (Middle.start u i)).val=0 := by
  obtain ⟨k,kb,i,j,ik,jk,rise⟩ := initial_rise bp bu g t ov
  let z := (directSum g t).symm (⟨0,by omega⟩ : Fin (u+b))
  have zero : (directSum g t z).val=0 := congrArg Fin.val ((directSum g t).apply_symm_apply _)
  have before : z.val≤k := by
    by_contra! lost
    have low := across_ascent (layered_sum g t gl tl) (show i.val<j.val by omega) rise le_rfl
      (show j.val≤z.val by omega)
    exact (Nat.not_lt_zero _) (zero ▸ (show (directSum g t i).val<(directSum g t z).val from low))
  exact ⟨⟨z.val,by omega⟩,zero⟩

def EarlyMinimum (g : Equiv.Perm (Fin u)) (t : Equiv.Perm (Fin b)) : Prop :=
  ∃ i : Fin b, (directSum g t (Middle.start u i)).val=0

/-- The periodic family has exactly one initial standardized block for
every layered terminal permutation of size b at every u ≥ b. -/
theorem exactly_once (bp : 0<b) (bu : b≤u) (t : Equiv.Perm (Fin b)) :
    (∃! g : Equiv.Perm (Fin u), Good (Middle.frame b (directSum g t)) ∧ EarlyMinimum g t) ↔ Layered t := by
  constructor
  · rintro ⟨g,⟨base,early⟩,_⟩
    exact ((Middle.periodic_middle_test g t bu early).mp base).2.1
  · intro tl
    obtain ⟨⟨g,gl⟩,eq⟩ := (Layers.flags_bijective u).surjective (fun k => flag bp t u k.val)
    have input (k : ℕ) (small : k+1<u) : Ascent g k ↔ flag bp t u k=true := by
      let v : Fin (u-1) := ⟨k,by omega⟩
      exact (Layers.asc_at g v).trans (by rw [show Layers.boundaryFlags g v=flag bp t u k from congrFun eq v])
    have ov : Overlap g t := by
      intro k small
      rw [input k small,flag_shift bp t k small,whole_word bp (by omega) t g input _ (by omega)]
    have early := first_minimum bp bu g t gl tl ov
    refine ⟨g,⟨(Middle.periodic_middle_test g t bu early).mpr ⟨gl,tl,
      (order_iff_overlap _ _ gl tl).mpr ov⟩,early⟩,?_⟩
    rintro q ⟨base,minq⟩
    obtain ⟨ql,_,ord⟩ := (Middle.periodic_middle_test q t bu minq).mp base
    have qov := (order_iff_overlap q t ql tl).mp ord
    apply Layers.flags_injective q g ql gl
    funext v
    have small : v.val+1<u := by have := v.isLt;omega
    have same := (asc_left q t v.val small).symm.trans (flags_forced bp (by omega) q t qov v.val (by omega))
    apply Bool.eq_iff_iff.mpr
    exact (Layers.asc_at q v).symm.trans (same.trans ((input v.val small).symm.trans (Layers.asc_at g v)))

end Periodic

namespace Layers
variable {b r : ℕ}

/-- For a layered terminal order the least label occurs at the end of
the first layer. Omitting it from r selected sites fixes r ascent flags. -/
theorem eligible_iff_initial_flags (rb : r<b) (t : Equiv.Perm (Fin b)) (tl : Layered t) :
    Middle.Eligible t r ↔ ∀ k : Fin (b-1), k.val<r → boundaryFlags t k=false := by
  constructor
  · intro ok k kr
    cases flagEq : boundaryFlags t k with
    | false => rfl
    | true =>
      obtain ⟨i,j,ik,jk,rise⟩ := (asc_at t k).mpr flagEq
      let low := t.symm (⟨0,by omega⟩ : Fin b)
      have zero : (t low).val=0 := congrArg Fin.val (t.apply_symm_apply _)
      have before : k.val<low.val := by
        by_contra! beyond
        exact ok.2 _ (by omega) zero
      have down := across_ascent tl (show i.val<j.val by omega) rise le_rfl (show j.val≤low.val by omega)
      change (t i).val<(t low).val at down
      omega
  · intro flags
    refine ⟨fun i j k ij jk _ => tl.2 i j k ij jk,?_⟩
    intro i ir zero
    let v : Fin b := ⟨i.val+1,by omega⟩
    have distinct : t i≠t v := t.injective.ne (fun eq => (show i.val≠i.val+1 by omega) (congrArg Fin.val eq))
    have positive : (t v).val≠0 := fun e => distinct (Fin.ext (zero.trans e.symm))
    let k : Fin (b-1) := ⟨i.val,by omega⟩
    have rise : Ascent t k.val := ⟨i,v,rfl,rfl,show (t i).val<(t v).val by omega⟩
    have fail := flags k ir
    rw [(asc_at t k).mp rise] at fail
    contradiction

def MarkedLayers (b r : ℕ) := {t : Equiv.Perm (Fin b) // Layered t ∧ Middle.Eligible t r}

private def suffixFlag (_rb : r<b) (j : Fin (b-r-1)) : Fin (b-1) := ⟨r+j.val,by omega⟩
private def padded (_rb : r<b) (w : Fin (b-r-1) → Bool) (k : Fin (b-1)) : Bool :=
  if k.val<r then false else if h : k.val-r<b-r-1 then w ⟨k.val-r,h⟩ else false

theorem marked_layer_count (rb : r<b) : Nat.card (MarkedLayers b r)=2^(b-r-1) := by
  classical
  let f (p : MarkedLayers b r) (j : Fin (b-r-1)) := boundaryFlags p.val (suffixFlag rb j)
  have bij : Function.Bijective f := by
    constructor
    · intro x y eq
      apply Subtype.ext
      apply flags_injective _ _ x.property.1 y.property.1
      funext i
      by_cases early : i.val<r
      · rw [(eligible_iff_initial_flags rb _ x.property.1).mp x.property.2 i early,
          (eligible_iff_initial_flags rb _ y.property.1).mp y.property.2 i early]
      · let j : Fin (b-r-1) := ⟨i.val-r,by have := i.isLt;omega⟩
        have jv : suffixFlag rb j=i := Fin.ext (show r+(i.val-r)=i.val by omega)
        exact jv ▸ congrFun eq j
    · intro w
      obtain ⟨⟨t,tl⟩,eq⟩ := (flags_bijective b).surjective (padded rb w)
      have same (k : Fin (b-1)) : boundaryFlags t k=padded rb w k := congrFun eq k
      have el := (eligible_iff_initial_flags rb t tl).mpr (fun k small => by rw [same];simp [padded,small])
      refine ⟨⟨t,tl,el⟩,?_⟩
      funext j
      change boundaryFlags t (suffixFlag rb j)=w j
      rw [same]
      simp [padded,suffixFlag,j.isLt]
  rw [Nat.card_congr (Equiv.ofBijective f bij),Nat.card_eq_fintype_card,
    Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]

end Layers

namespace Periodic
variable {b u r : ℕ}

def MarkedPairs (b u r : ℕ) := {z : Equiv.Perm (Fin u) × Equiv.Perm (Fin b) //
  Good (Middle.frame b (directSum z.1 z.2)) ∧ EarlyMinimum z.1 z.2 ∧ Middle.Eligible z.2 r}

/-- At each retained size and for each r, the exact contribution is
two raised to b−r−1, as in the second middle family of item 10. -/
theorem contribution (rb : r<b) (bu : b≤u) : Nat.card (MarkedPairs b u r)=2^(b-r-1) := by
  classical
  have bp : 0<b := by omega
  let f (q : MarkedPairs b u r) : Layers.MarkedLayers b r :=
    ⟨q.val.2,((Middle.periodic_middle_test _ _ bu q.property.2.1).mp q.property.1).2.1,q.property.2.2⟩
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨⟨g,t⟩,base,min,ok⟩ ⟨⟨g',t'⟩,base',min',ok'⟩ eq
      have te : t=t' := congrArg Subtype.val eq
      subst t'
      have tl := ((Middle.periodic_middle_test g t bu min).mp base).2.1
      have same := ((exactly_once bp bu t).mpr tl).unique ⟨base,min⟩ ⟨base',min'⟩
      change g=g' at same
      subst g'
      rfl
    · rintro ⟨t,tl,ok⟩
      obtain ⟨g,⟨base,min⟩,_⟩ := (exactly_once bp bu t).mpr tl
      exact ⟨⟨(g,t),base,min,ok⟩,rfl⟩
  rw [Nat.card_congr (Equiv.ofBijective f bij),Layers.marked_layer_count rb]

end Periodic

namespace Periodic

private noncomputable def progression (step : ℕ) (weight : ℤ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => if step ∣ n then weight^(n/step) else 0

private theorem progression_identity {d : ℕ} (hd : 0<d) (a : ℤ) :
    (1-PowerSeries.C a*PowerSeries.X^d)*progression d a=1 := by
  rw [sub_mul,one_mul,mul_assoc]
  apply PowerSeries.ext
  intro n
  simp only [map_sub,PowerSeries.coeff_C_mul,PowerSeries.coeff_X_pow_mul',
    progression,PowerSeries.coeff_mk,PowerSeries.coeff_one]
  by_cases zero : n=0
  · subst n
    simp [show ¬d≤0 by omega]
  by_cases small : n<d
  · have notDiv : ¬d ∣ n := fun eq => small.not_ge (Nat.le_of_dvd (by omega) eq)
    simp [small.not_ge,notDiv,zero]
  · obtain ⟨k,rfl⟩ : ∃ k,n=k+d := ⟨n-d,by omega⟩
    simp only [Nat.dvd_add_self_right,Nat.add_div_right _ hd,show d≤k+d by omega,if_true,
      Nat.add_sub_cancel,zero,if_false,pow_succ]
    by_cases divides : d ∣ k <;> simp [divides,mul_comm]

/-- A triple of nonnegative indices gives precisely one size triple
for the periodically layered family, including its boundary cases.
The total size is 4+4j+5r+s. -/
theorem reindex_size (j r s : ℕ) :
    let b:=r+j+1
    let u:=b+s
    3*b+u+r=4+4*j+5*r+s ∧ Nat.card (MarkedPairs b u r)=2^j := by
  dsimp only
  refine ⟨by omega,?_⟩
  rw [contribution (by omega) (by omega),show r+j+1-r-1=j by omega]

theorem inverse_reindex {b u r : ℕ} (rb : r<b) (bu : b≤u) :
    r+(b-r-1)+1=b ∧ b+(u-b)=u := by omega

/-- Ordinary generating function of the actual marked permutation pairs.
The outer antidiagonal records the free excess s, the inner one records
4j and 5r. Their divisibility tests enforce the two integer indices. -/
noncomputable def series : PowerSeries ℤ := PowerSeries.mk fun n =>
  if 4≤n then
    ∑ v ∈ Finset.antidiagonal (n-4),
      ∑ w ∈ Finset.antidiagonal v.2,
        if 4 ∣ w.1 ∧ 5 ∣ w.2 then
          let b := w.2/5+w.1/4+1
          (Nat.card (MarkedPairs b (b+v.1) (w.2/5)) : ℤ)
        else 0
  else 0

private theorem series_product :
    series=PowerSeries.X^4*(progression 1 1*(progression 4 2*progression 5 1)) := by
  apply PowerSeries.ext
  intro n
  rw [series,PowerSeries.coeff_mk,PowerSeries.coeff_X_pow_mul']
  split_ifs with hn
  · rw [PowerSeries.coeff_mul]
    apply Finset.sum_congr rfl
    intro v _
    rw [PowerSeries.coeff_mul]
    simp only [progression,PowerSeries.coeff_mk,one_dvd,if_true,one_pow,one_mul]
    apply Finset.sum_congr rfl
    intro w _
    by_cases left : 4 ∣ w.1 <;> by_cases right : 5 ∣ w.2
    · simp [left,right,(reindex_size (w.1/4) (w.2/5) v.1).2]
    · simp [left,right]
    · simp [left,right]
    · simp [left,right]
  · rfl

/-- The periodic family's exact rational summand, with its denominator
cleared in the formal power series ring over the integers. -/
theorem generating_function :
    let x : PowerSeries ℤ := PowerSeries.X
    (1-x)*(1-2*x^4)*(1-x^5)*series=x^4 := by
  let x : PowerSeries ℤ := PowerSeries.X
  change (1-x)*(1-2*x^4)*(1-x^5)*series=x^4
  have one : (1-x)*progression 1 1=1 := by simpa [x] using progression_identity (d:=1) (by decide) 1
  have four : (1-2*x^4)*progression 4 2=1 := by simpa [x] using progression_identity (d:=4) (by decide) 2
  have five : (1-x^5)*progression 5 1=1 := by simpa [x] using progression_identity (d:=5) (by decide) 1
  rw [series_product]
  change (1-x)*(1-2*x^4)*(1-x^5)*(x^4*(progression 1 1*(progression 4 2*progression 5 1)))=x^4
  calc
    _ = x^4*(((1-x)*progression 1 1)*((1-2*x^4)*progression 4 2)*((1-x^5)*progression 5 1)) := by ring
    _ = _ := by rw [one,four,five];ring

end Periodic

namespace LongHead
open Middle
variable {u b h : ℕ}

def CutAt {m : ℕ} (p : Equiv.Perm (Fin m)) (h : ℕ) : Prop :=
  ∀ i : Fin m, (p i).val<h ↔ i.val<h

private theorem cut_of_separation {m : ℕ} (p : Equiv.Perm (Fin m)) (h : ℕ)
    (sep : ∀ i j : Fin m, i.val<h → h≤j.val → p i<p j) : CutAt p h := by
  classical
  let S := Finset.univ.filter fun i : Fin m => i.val<h
  let T := S.image p
  have mem (i : Fin m) : i∈S ↔ i.val<h := by simp [S]
  have card : T.card=S.card := Finset.card_image_of_injective S p.injective
  have eq : T=S := by
    by_contra neq
    have ht : ¬T⊆S := fun le => neq (Finset.eq_of_subset_of_card_le le card.ge)
    have hs : ¬S⊆T := fun le => neq (Finset.eq_of_subset_of_card_le le card.le).symm
    obtain ⟨x,xt,xs⟩ := Finset.not_subset.mp ht
    obtain ⟨y,ys,yt⟩ := Finset.not_subset.mp hs
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp xt
    have hj : h≤(p.symm y).val := by
      by_contra! early
      exact yt (Finset.mem_image.mpr ⟨p.symm y,(mem _).mpr early,p.apply_symm_apply _⟩)
    have bad := sep i (p.symm y) ((mem _).mp hi) hj
    rw [p.apply_symm_apply] at bad
    exact xs ((mem _).mpr ((show (p i).val<y.val from bad).trans ((mem _).mp ys)))
  intro i
  rw [←mem,←mem]
  constructor
  · intro ht
    have : p i∈T := eq ▸ ht
    obtain ⟨j,js,ji⟩ := Finset.mem_image.mp this
    exact p.injective ji ▸ js
  · intro hs
    rw [←eq]
    exact Finset.mem_image.mpr ⟨i,hs,rfl⟩

private theorem sum_cut (g : Equiv.Perm (Fin u)) (t : Equiv.Perm (Fin b)) (hu : h≤u)
    (gc : CutAt g h) : CutAt (directSum g t) h := by
  intro i
  by_cases left : i.val<u
  · rw [inLeft _ _ _ left]
    exact gc _
  · rw [inRight _ _ _ (by omega)]
    omega

/-- Input position of the letter at index x of the original middle
when its letters are rearranged to form the high square word. -/
private def position (g : Equiv.Perm (Fin u)) (x : Fin (u+b)) : Fin (b+u) :=
  if a : x.val<b then ⟨b-1-x.val,by omega⟩
  else ⟨b+(g.symm ⟨x.val-b,by have := x.isLt;omega⟩).val,by omega⟩

private theorem position_word (g : Equiv.Perm (Fin u)) (t : Equiv.Perm (Fin b)) (x : Fin (u+b)) :
    testWord g t (position g x)=directSum g t x := by
  by_cases small : x.val<b
  · rw [position,dif_pos small,testWord,dif_pos (show b-1-x.val<b by omega)]
    apply congrArg
    exact Fin.ext (show b-1-(b-1-x.val)=x.val by omega)
  · let i : Fin u := ⟨x.val-b,by have := x.isLt;omega⟩
    have eq : position g x=suffixInput b (g.symm i) := by rw [position,dif_neg small];rfl
    rw [eq,late_word,g.apply_symm_apply]
    apply congrArg
    exact Fin.ext (show b+(x.val-b)=x.val by omega)

private theorem position_cut (g : Equiv.Perm (Fin u)) (hpos : 0<h) (gc : CutAt g h)
    (x : Fin (u+b)) : (position g x).val<b+h ↔ x.val<b+h := by
  by_cases small : x.val<b
  · rw [position,dif_pos small]
    change b-1-x.val<b+h ↔ _
    omega
  · let k : Fin u := ⟨x.val-b,by have := x.isLt;omega⟩
    have inv := gc (g.symm k)
    rw [g.apply_symm_apply] at inv
    rw [position,dif_neg small]
    change b+(g.symm k).val<b+h ↔ x.val<b+h
    change x.val-b<h ↔ (g.symm k).val<h at inv
    omega

/-- A cut enclosing the first b letters forces a second cut exactly b
letters later. The high square word strictly increases after that cut. -/
theorem shifted_cut_and_increasing (g : Equiv.Perm (Fin u)) (t : Equiv.Perm (Fin b))
    (bp : 0<b) (bh : b≤h) (hu : h≤u) (gc : CutAt g h)
    (good : Good (frame b (directSum g t))) :
    CutAt (directSum g t) (h+b) ∧
    ∀ i j : Fin (b+u), b+h≤ i.val → i<j → testWord g t i<testWord g t j := by
  have sc := sum_cut g t hu gc
  have sq := ((consecutive_ending_test g t).mp good).2.2
  let z : Fin (b+u) := ⟨0,by omega⟩
  have low : (testWord g t z).val<h := by
    rw [testWord,dif_pos (show z.val<b from bp)]
    apply (sc _).mpr
    change b-1-0<h
    omega
  have high (i : Fin (b+u)) (late : b+h≤ i.val) : h≤(testWord g t i).val := by
    let j : Fin u := ⟨i.val-b,by have := i.isLt;omega⟩
    have hgj : h≤(g j).val := by
      have rel := gc j
      change (g j).val<h ↔ i.val-b<h at rel
      omega
    have eq : i=suffixInput b j := Fin.ext (show i.val=b+(i.val-b) by omega)
    rw [eq,late_word]
    have rel := sc (offset b (g j))
    change (directSum g t (offset b (g j))).val<h ↔ b+(g j).val<h at rel
    omega
  have noInversion (i j : Fin (b+u)) (late : b+h≤j.val) (ij : i<j)
      (ne : testWord g t i≠testWord g t j) : testWord g t i<testWord g t j := by
    rcases lt_or_eq_of_le (show z≤ i from Nat.zero_le i.val) with zi|zi
    · have zj : testWord g t z<testWord g t j := low.trans_le (high j late)
      exact (lt_or_gt_of_ne ne).resolve_right fun down => sq z i j zi ij ⟨zj,down⟩
    · exact zi ▸ (show (testWord g t z).val<(testWord g t j).val from low.trans_le (high j late))
  constructor
  · apply cut_of_separation
    intro i j early late
    have ci := position_cut g (by omega) gc i
    have cj := position_cut g (by omega) gc j
    have ji : i≠j := fun e => (show i.val≠j.val by omega) (congrArg Fin.val e)
    have ne := (directSum g t).injective.ne ji
    rw [←position_word g t i,←position_word g t j] at ne ⊢
    exact noInversion _ _ (by omega) (show (position g i).val<(position g j).val by omega) ne
  · intro i j late ij
    let x : Fin u := ⟨i.val-b,by have := i.isLt;omega⟩
    let y : Fin u := ⟨j.val-b,by have := j.isLt;omega⟩
    have ei : i=suffixInput b x := Fin.ext (show i.val=b+(i.val-b) by omega)
    have ej : j=suffixInput b y := Fin.ext (show j.val=b+(j.val-b) by omega)
    apply noInversion i j (by have : i.val<j.val := ij;omega) ij
    rw [ei,ej,late_word,late_word]
    intro eq
    have same := congrArg Fin.val ((directSum g t).injective eq)
    change b+(g x).val=b+(g y).val at same
    have xy := congrArg Fin.val (g.injective (Fin.ext (show (g x).val=(g y).val by omega)))
    change i.val-b=j.val-b at xy
    have : i.val<j.val := ij
    omega

/-- Beyond the first complete component the high square word is the
identity on its positions. In original indices this says exactly that
the suffix shifted by b realizes the inverse of the old suffix. -/
theorem suffix_inverse (g : Equiv.Perm (Fin u)) (t : Equiv.Perm (Fin b))
    (bp : 0<b) (bh : b≤h) (hu : h≤u) (gc : CutAt g h)
    (good : Good (frame b (directSum g t))) (i : Fin u) (hi : h≤ i.val) :
    (directSum g t (offset b (g i))).val=b+i.val := by
  obtain ⟨cut,mono⟩ := shifted_cut_and_increasing g t bp bh hu gc good
  let x (j : Fin (u-h)) : Fin u := ⟨h+j.val,by have := j.isLt;omega⟩
  let v (j : Fin (u-h)) := directSum g t (offset b (g (x j)))
  have lower (j : Fin (u-h)) : h+b≤(v j).val := by
    have lhs := gc (x j)
    have rhs := cut (offset b (g (x j)))
    change (g (x j)).val<h ↔ h+j.val<h at lhs
    change (v j).val<h+b ↔ b+(g (x j)).val<h+b at rhs
    omega
  let f (j : Fin (u-h)) : Fin (u-h) := ⟨(v j).val-(h+b),by have := (v j).isLt;omega⟩
  have inc : StrictMono f := by
    intro j k jk
    have jk' : j.val<k.val := jk
    have up := mono (suffixInput b (x j)) (suffixInput b (x k))
      (show b+h≤b+(h+j.val) by omega) (show b+(h+j.val)<b+(h+k.val) by omega)
    rw [late_word,late_word] at up
    change (v j).val<(v k).val at up
    change (v j).val-(h+b)<(v k).val-(h+b)
    have := lower j
    omega
  let k : Fin (u-h) := ⟨i.val-h,by have := i.isLt;omega⟩
  have fixed := congrArg Fin.val (congrFun inc.eq_id k)
  change (v k).val-(h+b)=i.val-h at fixed
  have eq : x k=i := Fin.ext (show h+(i.val-h)=i.val by omega)
  have vk : v k=directSum g t (offset b (g i)) := by dsimp [v];rw [eq]
  rw [←vk]
  have := lower k
  omega

/-- On the rest of the middle the shift by b preserves every value,
with the same numerical increment b. This rules out any extra choice
of full or partially retained blocks after the first b-letter tail. -/
theorem suffix_period (g : Equiv.Perm (Fin u)) (t : Equiv.Perm (Fin b))
    (bp : 0<b) (bh : b≤h) (hu : h≤u) (gc : CutAt g h)
    (good : Good (frame b (directSum g t))) (i : Fin u) (hi : h≤ i.val) :
    (directSum g t (offset b i)).val=b+(g i).val := by
  obtain ⟨l,rfl⟩ : ∃ l,u=h+l := ⟨u-h,by omega⟩
  let tail := suffixPart g gc
  have embed (i : Fin l) : g (i.natAdd h)=(tail i).natAdd h := (suffixPart_lift g gc i).symm
  have accept := (consecutive_ending_test g t).mp good
  have avs := (avoid312_sum g t).mpr ⟨accept.1,accept.2.1⟩
  have inverse (j : Fin l) :
      (directSum g t (offset b ((tail j).natAdd h))).val=b+(h+j.val) := by
    rw [←embed]
    exact suffix_inverse g t bp bh (by omega) gc good (j.natAdd h) (show h≤h+j.val by omega)
  have layer : Layered tail := by
    constructor
    · intro j k p jk kp bad
      apply accept.1 (j.natAdd h) (k.natAdd h) (p.natAdd h)
        ((Fin.natAdd_lt_natAdd_iff _).mpr jk) ((Fin.natAdd_lt_natAdd_iff _).mpr kp)
      simpa only [embed,Fin.natAdd_lt_natAdd_iff] using bad
    · intro j k p jk kp bad
      let a (i : Fin l) := offset b ((tail i).natAdd h)
      have pk : a p<a j := Nat.add_lt_add_left (Nat.add_lt_add_left (show (tail p).val<(tail j).val from bad.1) h) b
      have kj : a j<a k := Nat.add_lt_add_left (Nat.add_lt_add_left (show (tail j).val<(tail k).val from bad.2) h) b
      apply avs (a p) (a j) (a k) pk kj
      change (directSum g t (a j)).val<(directSum g t (a k)).val ∧
        (directSum g t (a k)).val<(directSum g t (a p)).val
      dsimp only [a]
      rw [inverse,inverse,inverse]
      have : j.val<k.val := jk
      have : k.val<p.val := kp
      omega
  have invol := ((layered_iff_involution tail).mp layer).2
  let j : Fin l := ⟨i.val-h,by have := i.isLt;omega⟩
  have ej : i=j.natAdd h := Fin.ext (show i.val=h+(i.val-h) by omega)
  rw [ej,embed]
  have back := inverse (tail j)
  rwa [invol] at back

end LongHead

namespace SimpleHead
open Middle
variable {b s : ℕ}

private def headVal (rho : Equiv.Perm (Fin b)) (s i : ℕ) :=
  if e : i<b then s+(rho ⟨i,e⟩).val else b+s-1-i

private def headInv (rho : Equiv.Perm (Fin b)) (s i : ℕ) :=
  if i<s then b+s-1-i else if e : i-s<b then (rho.symm ⟨i-s,e⟩).val else 0

/-- The longer head of the first kind. Its first b ranks carry rho,
above a final decreasing block of s smaller letters. -/
def make (rho : Equiv.Perm (Fin b)) (s : ℕ) : Equiv.Perm (Fin (b+s)) where
  toFun i := ⟨headVal rho s i.val,by have := i.isLt;unfold headVal;split_ifs <;> omega⟩
  invFun i := ⟨headInv rho s i.val,by have := i.isLt;unfold headInv;split_ifs <;> omega⟩
  left_inv i := by
    apply Fin.ext
    change headInv rho s (headVal rho s i.val)=i.val
    have := i.isLt
    unfold headInv headVal
    split_ifs <;> first | omega | simp_all
  right_inv i := by
    apply Fin.ext
    change headVal rho s (headInv rho s i.val)=i.val
    have := i.isLt
    unfold headInv headVal
    split_ifs <;> first | omega | (simp_all;omega)

private theorem begin_val (rho : Equiv.Perm (Fin b)) (s : ℕ) (i : Fin b) :
    (make rho s (i.castAdd s)).val=s+(rho i).val := by simp [make,headVal,i.isLt]

private theorem end_val (rho : Equiv.Perm (Fin b)) (s : ℕ) (j : Fin s) :
    (make rho s (j.natAdd b)).val=s-1-j.val := by
  change headVal rho s (b+j.val)=_
  rw [headVal,dif_neg (show ¬b+j.val<b by omega)]
  have := j.isLt
  omega

private theorem head_avoids (rho : Equiv.Perm (Fin b)) (s : ℕ) :
    Avoids312 (make rho s) ↔ Avoids312 rho := by
  constructor
  · intro ha i j k ij jk bad
    apply ha (i.castAdd s) (j.castAdd s) (k.castAdd s) ij jk
    change (make rho s (j.castAdd s)).val<(make rho s (k.castAdd s)).val ∧
      (make rho s (k.castAdd s)).val<(make rho s (i.castAdd s)).val
    simp only [begin_val,Nat.add_lt_add_iff_left]
    exact bad
  · intro ha i j k ij jk bad
    change i.val<j.val at ij
    change j.val<k.val at jk
    change headVal rho s j.val<headVal rho s k.val ∧ headVal rho s k.val<headVal rho s i.val at bad
    have := i.isLt;have := j.isLt;have := k.isLt
    unfold headVal at bad
    split_ifs at bad <;> first | omega | exact ha ⟨i.val,by omega⟩ ⟨j.val,by omega⟩ ⟨k.val,by omega⟩ ij jk ⟨by omega,by omega⟩

private theorem word_first (rho t : Equiv.Perm (Fin b)) (s : ℕ) (j : Fin b) :
    (testWord (make rho s) t (reverseSite (b+s) j)).val=s+(rho j).val := by
  rw [early_word,inLeft _ _ _ (show j.val<b+s by have := j.isLt;omega)]
  exact begin_val rho s j

private theorem word_center (rho t : Equiv.Perm (Fin b)) (s : ℕ) (j : Fin b) :
    (testWord (make rho s) t (suffixInput b (j.castAdd s))).val=b+s+(t (rho j)).val := by
  rw [late_word,inRight _ _ _ (show b+s≤b+(make rho s (j.castAdd s)).val by rw [begin_val];omega)]
  congr 2
  apply congrArg t
  apply Fin.ext
  change b+(make rho s (j.castAdd s)).val-(b+s)=(rho j).val
  rw [begin_val];omega

private theorem word_last (rho t : Equiv.Perm (Fin b)) (s : ℕ) (j : Fin s) :
    (testWord (make rho s) t (suffixInput b (j.natAdd b))).val=j.val := by
  have lim := j.isLt
  rw [late_word,inLeft _ _ _ (show b+(make rho s (j.natAdd b)).val<b+s by rw [end_val];omega)]
  change headVal rho s (b+(make rho s (j.natAdd b)).val)=j.val
  rw [end_val,headVal,dif_neg (show ¬b+(s-1-j.val)<b by omega)]
  omega

private theorem three_ranges (rho t : Equiv.Perm (Fin b)) (s : ℕ) (i : Fin (b+(b+s))) :
    (∃ j : Fin b,i.val=b-1-j.val ∧ (testWord (make rho s) t i).val=s+(rho j).val) ∨
    (∃ j : Fin b,i.val=b+j.val ∧ (testWord (make rho s) t i).val=b+s+(t (rho j)).val) ∨
    (∃ j : Fin s,i.val=b+b+j.val ∧ (testWord (make rho s) t i).val=j.val) := by
  rcases word_cases i with ⟨j,rfl⟩|⟨j,rfl⟩
  · exact Or.inl ⟨j,rfl,word_first _ _ _ _⟩
  · refine Fin.addCases (fun v => ?_) (fun v => ?_) j
    · exact Or.inr (Or.inl ⟨v,rfl,word_center _ _ _ _⟩)
    · exact Or.inr (Or.inr ⟨v,show b+(b+v.val)=b+b+v.val by omega,word_last _ _ _ _⟩)

/-- Before any tail continuation, this longer head occurs exactly
when its head order is layered and the first terminal block repeats it. -/
theorem seed_exact (bp : 0<b) (rho t : Equiv.Perm (Fin b)) (s : ℕ) :
    Good (frame b (directSum (make rho s) t)) ↔ Layered rho ∧ t=rho := by
  rw [consecutive_ending_test,head_avoids]
  constructor
  · rintro ⟨ra,_,sq⟩
    have layer : Layered rho := by
      refine ⟨ra,?_⟩
      intro i j k ij jk bad
      have : i.val<j.val := ij
      have : j.val<k.val := jk
      apply sq (reverseSite (b+s) k) (reverseSite (b+s) j) (reverseSite (b+s) i)
        (show b-1-k.val<b-1-j.val by omega) (show b-1-j.val<b-1-i.val by omega)
      change (testWord _ _ _).val<(testWord _ _ _).val ∧ (testWord _ _ _).val<(testWord _ _ _).val
      rw [word_first,word_first,word_first]
      exact ⟨Nat.add_lt_add_left bad.1 s,Nat.add_lt_add_left bad.2 s⟩
    have id : StrictMono (t ∘ rho) := by
      intro i j ij
      have ne := (t.injective.comp rho.injective).ne ij.ne
      apply (lt_or_gt_of_ne ne).resolve_right
      intro backwards
      let z : Fin b := ⟨0,bp⟩
      apply sq (reverseSite (b+s) z) (suffixInput b (i.castAdd s)) (suffixInput b (j.castAdd s))
        (show b-1-z.val<b+i.val by omega) (Nat.add_lt_add_left (show i.val<j.val from ij) b)
      change (testWord _ _ _).val<(testWord _ _ _).val ∧ (testWord _ _ _).val<(testWord _ _ _).val
      rw [word_first,word_center,word_center]
      have := (rho z).isLt
      exact ⟨by omega,Nat.add_lt_add_left backwards _⟩
    refine ⟨layer,Equiv.ext fun i => ?_⟩
    have eq := congrFun id.eq_id (rho i)
    change t (rho (rho i))=rho i at eq
    rwa [((layered_iff_involution rho).mp layer).2] at eq
  · rintro ⟨layer,eq⟩
    subst t
    refine ⟨layer.1,layer.1,?_⟩
    intro i j k ij jk bad
    change i.val<j.val at ij
    change j.val<k.val at jk
    change (testWord _ _ _).val<(testWord _ _ _).val ∧ (testWord _ _ _).val<(testWord _ _ _).val at bad
    have inv := ((layered_iff_involution rho).mp layer).2
    rcases three_ranges rho rho s i with ⟨x,xi,xv⟩|⟨x,xi,xv⟩|⟨x,xi,xv⟩ <;>
      rcases three_ranges rho rho s j with ⟨y,yi,yv⟩|⟨y,yi,yv⟩|⟨y,yi,yv⟩ <;>
      rcases three_ranges rho rho s k with ⟨z,zi,zv⟩|⟨z,zi,zv⟩|⟨z,zi,zv⟩ <;>
      (try simp only [inv] at xv yv zv) <;>
      first | omega | exact layer.2 z y x (by omega) (by omega) ⟨by omega,by omega⟩

end SimpleHead

namespace LongHead
open Middle
variable {b n : ℕ}

/-- In a nonperiodic first component ending in the minimum, the b
initial values occupy exactly the b ranks immediately above the next
value. Their relative order avoids both 312 and 231. -/
theorem initial_interval (g : Equiv.Perm (Fin (n+1))) (t : Equiv.Perm (Fin b))
    (bp : 0<b) (short : b<n+1) (last : g (Fin.last n)=0)
    (good : Good (frame b (directSum g t))) :
    let q : Fin (n+1) := ⟨b,short⟩
    (∀ i : Fin (n+1), i<q ↔ g q<g i ∧ (g i).val≤(g q).val+b) ∧
    (∀ i j k : Fin (n+1), i<j → j<k → k<q → ¬(g k<g i ∧ g i<g j)) := by
  classical
  let q : Fin (n+1) := ⟨b,short⟩
  change (∀ i, i<q ↔ g q<g i ∧ (g i).val≤(g q).val+b) ∧ _
  obtain ⟨ga,_,sq⟩ := (consecutive_ending_test g t).mp good
  have early (i : Fin (n+1)) (hi : i<q) :
      testWord g t (reverseSite (n+1) ⟨i.val,hi⟩)=(g i).castAdd b := by
    rw [early_word]
    exact directSum_left _ _ i
  have final : (testWord g t (suffixInput b (Fin.last n))).val=(g q).val := by
    rw [late_word,last,inLeft _ _ _ (show b+(0 : Fin (n+1)).val<n+1 by simpa using short)]
    rfl
  let a := g.symm (Fin.last n)
  have gaeq : g a=Fin.last n := g.apply_symm_apply _
  have an : a<Fin.last n := by
    apply lt_of_le_of_ne (Fin.le_last _)
    intro eq
    have e : Fin.last n=(0 : Fin (n+1)) := gaeq.symm.trans (eq ▸ last)
    have en : n=0 := congrArg Fin.val e
    omega
  have high : n+1≤(testWord g t (suffixInput b a)).val := by
    rw [late_word,gaeq,inRight _ _ _ (show n+1≤b+n by omega)]
    omega
  have lower (i : Fin (n+1)) (hi : i<q) : g q<g i := by
    have ne := g.injective.ne hi.ne
    apply (lt_or_gt_of_ne ne).resolve_left
    intro low
    apply sq (reverseSite (n+1) ⟨i.val,hi⟩) (suffixInput b a) (suffixInput b (Fin.last n))
      (show b-1-i.val<b+a.val by omega) (Nat.add_lt_add_left (show a.val<n from an) b)
    change (testWord _ _ _).val<(testWord _ _ _).val ∧ (testWord _ _ _).val<(testWord _ _ _).val
    rw [early _ hi,final]
    exact ⟨low,lt_of_lt_of_le (g q).isLt high⟩
  obtain ⟨a,am,maxi⟩ := Finset.exists_max_image (Finset.Iio q) g
    ⟨0,Finset.mem_Iio.mpr (show (0 : Fin (n+1)).val<b from bp)⟩
  have cut (j : Fin (n+1)) : j<q ↔ g q<g j ∧ g j≤g a := by
    constructor
    · intro jq;exact ⟨lower _ jq,maxi _ (Finset.mem_Iio.mpr jq)⟩
    · rintro ⟨qj,ja⟩
      by_contra! qle
      rcases qle.eq_or_lt with eq|qj'
      · subst j;exact qj.false
      have neq : g j≠g a := g.injective.ne (fun e => (show a<q from Finset.mem_Iio.mp am).not_ge (e ▸ qle))
      exact ga a q j (Finset.mem_Iio.mp am) qj' ⟨qj,ja.lt_of_ne neq⟩
  have count := filter_perm_card g (Finset.Iio q) (Finset.Ioc (g q) (g a)) (by
    intro j;simpa only [Finset.mem_Iio,Finset.mem_Ioc] using cut j)
  rw [Fin.card_Iio,Fin.card_Ioc] at count
  change b=(g a).val-(g q).val at count
  constructor
  · intro j
    rw [cut]
    have lim : (g q).val<(g a).val := lower _ (Finset.mem_Iio.mp am)
    change (_ ∧ (g j).val≤(g a).val) ↔ _
    rw [show (g a).val=(g q).val+b by omega]
  · intro i j k ij jk kq bad
    have iq := ij.trans (jk.trans kq)
    have jq := jk.trans kq
    have : i.val<j.val := ij
    have : j.val<k.val := jk
    have : k.val<b := kq
    apply sq (reverseSite (n+1) ⟨k.val,kq⟩) (reverseSite (n+1) ⟨j.val,jq⟩) (reverseSite (n+1) ⟨i.val,iq⟩)
      (show b-1-k.val<b-1-j.val by omega) (show b-1-j.val<b-1-i.val by omega)
    rw [early _ kq,early _ jq,early _ iq]
    exact bad

end LongHead

namespace SimpleHead
open Middle
variable {b s : ℕ}

/-- This is the complete first long-head branch at its shortest tail.
Its defining case is that the largest value of the first component has
already appeared among its first b positions. -/
theorem classify_maximum_early (bp : 0<b) (g : Equiv.Perm (Fin (b+(s+1))))
    (t : Equiv.Perm (Fin b)) (ending : g (Fin.last (b+s))=0)
    (hit : ∃ i : Fin b, g (i.castAdd (s+1))=Fin.last (b+s)) :
    Good (frame b (directSum g t)) ↔ Layered t ∧ g=make t (s+1) := by
  constructor
  · intro good
    let q : Fin (b+(s+1)) := ⟨b,by omega⟩
    have init := (LongHead.initial_interval (n:=b+s) g t bp (show b<b+s+1 by omega) ending good).1
    obtain ⟨m,largest⟩ := hit
    have maxBound := ((init (m.castAdd (s+1))).mp (show m.val<b from m.isLt)).2
    rw [largest] at maxBound
    have sep (i : Fin b) (j : Fin (s+1)) : g (j.natAdd b)<g (i.castAdd (s+1)) := by
      have hi := ((init (i.castAdd (s+1))).mp (show i.val<b from i.isLt)).1
      have hj := (init (j.natAdd b)).mpr
      have late : ¬(j.natAdd b).val<b := by change ¬b+j.val<b;omega
      have lim : (g (j.natAdd b)).val≤(g q).val+b :=
        (show (g (j.natAdd b)).val≤b+s from Nat.le_of_lt_succ (g (j.natAdd b)).isLt).trans maxBound
      have le : g (j.natAdd b)≤g q := le_of_not_gt fun up => late (hj ⟨up,lim⟩)
      exact le.trans_lt hi
    have down : StrictAnti (fun j : Fin (s+1) => g (j.natAdd b)) := by
      intro j k jk
      have ga := ((consecutive_ending_test g t).mp good).1
      have jk' := (Fin.natAdd_lt_natAdd_iff b).mpr jk
      apply (lt_or_gt_of_ne (g.injective.ne jk'.ne)).resolve_left
      intro up
      exact ga (m.castAdd (s+1)) (j.natAdd b) (k.natAdd b)
        (show m.val<b+j.val by have := m.isLt;omega) jk' ⟨up,sep m k⟩
    obtain ⟨rho,ord⟩ := exists_standardization (fun i : Fin b => g (i.castAdd (s+1)))
      (g.injective.comp (Fin.castAdd_injective b (s+1)))
    have geq : g=make rho (s+1) := by
      apply compare_ext
      intro i j
      induction i using Fin.addCases with
      | left i =>
        induction j using Fin.addCases with
        | left j =>
          change _ ↔ (make rho _ (i.castAdd _)).val<(make rho _ (j.castAdd _)).val
          rw [begin_val,begin_val,Nat.add_lt_add_iff_left]
          exact (ord _ _).symm
        | right j =>
          apply iff_of_false (sep i j).not_gt
          change ¬(make rho _ (i.castAdd _)).val<(make rho _ (j.natAdd _)).val
          rw [begin_val,end_val];omega
      | right i =>
        induction j using Fin.addCases with
        | left j =>
          apply iff_of_true (sep j i)
          change (make rho _ (i.natAdd _)).val<(make rho _ (j.castAdd _)).val
          rw [begin_val,end_val];omega
        | right j =>
          change _ ↔ (make rho _ (i.natAdd _)).val<(make rho _ (j.natAdd _)).val
          rw [end_val,end_val]
          have same := down.lt_iff_gt (a:=i) (b:=j)
          change g (i.natAdd b)<g (j.natAdd b) ↔ _ at same
          rw [same]
          have := i.isLt;have := j.isLt
          change j.val< i.val ↔ _
          omega
    rw [geq] at good
    obtain ⟨layer,eq⟩ := (seed_exact bp rho t (s+1)).mp good
    subst t
    exact ⟨layer,geq⟩
  · rintro ⟨layer,eq⟩
    rw [eq]
    exact (seed_exact bp t t _).mpr ⟨layer,rfl⟩

end SimpleHead

namespace Continuation
open Middle

private def atIndex {n : ℕ} (p : Equiv.Perm (Fin n)) (i : ℕ) : ℕ :=
  if h : i<n then (p ⟨i,h⟩).val else 0

private theorem at_fin {n : ℕ} (p : Equiv.Perm (Fin n)) (i : Fin n) :
    atIndex p i.val=(p i).val := by simp [atIndex,i.isLt]

private theorem at_left {m n : ℕ} (p : Equiv.Perm (Fin m)) (q : Equiv.Perm (Fin n)) {i : ℕ}
    (hi : i<m) : atIndex (directSum p q) i=atIndex p i := by
  rw [atIndex,dif_pos (show i<m+n by omega),inLeft _ _ _ hi,atIndex,dif_pos hi]

private theorem at_right {m n : ℕ} (p : Equiv.Perm (Fin m)) (q : Equiv.Perm (Fin n)) {i : ℕ}
    (lo : m≤ i) (hi : i<m+n) : atIndex (directSum p q) i=m+atIndex q (i-m) := by
  rw [atIndex,dif_pos hi,inRight _ _ _ lo,atIndex,dif_pos (show i-m<n by omega)]

private theorem at_lim {n : ℕ} (p : Equiv.Perm (Fin n)) {i : ℕ} (hi : i<n) : atIndex p i<n := by
  rw [atIndex,dif_pos hi]
  exact (p _).isLt

private theorem word_at {m n : ℕ} (p : Equiv.Perm (Fin m)) (q : Equiv.Perm (Fin n)) (i : Fin (n+m)) :
    (testWord p q i).val=
      if i.val<n then atIndex (directSum p q) (n-1-i.val)
      else atIndex (directSum p q) (n+atIndex p (i.val-n)) := by
  rw [testWord]
  by_cases early : i.val<n
  · simp [early,atIndex,show n-1-i.val<m+n by omega]
  · let j : Fin m := ⟨i.val-n,by have := i.isLt;omega⟩
    rw [dif_neg early,if_neg early,show atIndex p (i.val-n)=(p j).val from at_fin p j]
    exact (at_fin (directSum p q) ⟨n+(p j).val,by have := (p j).isLt;omega⟩).symm

variable {u l k : ℕ}

private abbrev oldMiddle (g : Equiv.Perm (Fin u)) (a : Equiv.Perm (Fin l)) (v : Equiv.Perm (Fin k)) :=
  directSum g (directSum a v)
private abbrev newMiddle (g : Equiv.Perm (Fin u)) (a : Equiv.Perm (Fin l)) (v : Equiv.Perm (Fin k)) :=
  directSum (directSum g a) (directSum v a)

private theorem unchanged (g : Equiv.Perm (Fin u)) (a : Equiv.Perm (Fin l)) (v : Equiv.Perm (Fin k))
    {i : ℕ} (hi : i<u+(l+k)) : atIndex (newMiddle g a v) i=atIndex (oldMiddle g a v) i := by
  unfold newMiddle oldMiddle
  by_cases early : i<u
  · rw [at_left _ _ (show i<u+l by omega),at_left _ _ early,at_left _ _ early]
  by_cases mid : i<u+l
  · rw [at_left _ _ mid,at_right _ _ (show u≤ i by omega) mid,at_right _ _ (show u≤ i by omega) hi,
      at_left _ _ (show i-u<l by omega)]
  · rw [at_right _ _ (show u+l≤ i by omega) (show i<u+l+(k+l) by omega),
      at_left _ _ (show i-(u+l)<k by omega),at_right _ _ (show u≤ i by omega) hi,
      at_right _ _ (show l≤ i-u by omega) (show i-u<l+k by omega)]
    rw [show i-u-l=i-(u+l) by omega]
    omega

private theorem old_word (g : Equiv.Perm (Fin u)) (a : Equiv.Perm (Fin l)) (v : Equiv.Perm (Fin k))
    (i : Fin (k+l+(u+l))) (hi : i.val<l+k+u) :
    (testWord (directSum g a) (directSum v a) i).val=(testWord g (directSum a v) ⟨i.val,hi⟩).val := by
  rw [word_at,word_at]
  by_cases early : i.val<k+l
  · rw [if_pos early,if_pos (show i.val<l+k by omega),show k+l-1-i.val=l+k-1-i.val by omega]
    exact unchanged _ _ _ (by omega)
  · rw [if_neg early,if_neg (show ¬i.val<l+k by omega),show i.val-(k+l)=i.val-(l+k) by omega,
      at_left _ _ (show i.val-(l+k)<u by omega)]
    rw [show k+l+atIndex g (i.val-(l+k))=l+k+atIndex g (i.val-(l+k)) by omega]
    exact unchanged _ _ _ (by have := at_lim g (show i.val-(l+k)<u by omega);omega)

private theorem appended_word (g : Equiv.Perm (Fin u)) (a : Equiv.Perm (Fin l)) (v : Equiv.Perm (Fin k))
    (inv : ∀ i,a (a i)=i) (i : Fin (k+l+(u+l))) (hi : l+k+u≤ i.val) :
    (testWord (directSum g a) (directSum v a) i).val=i.val := by
  have len := i.isLt
  let j : Fin l := ⟨i.val-(l+k+u),by omega⟩
  have jv : j.val=i.val-(l+k+u) := rfl
  rw [word_at,if_neg (show ¬i.val<k+l by omega),at_right _ _ (show u≤ i.val-(k+l) by omega)
    (show i.val-(k+l)<u+l by omega),show i.val-(k+l)-u=j.val by omega,at_fin]
  rw [at_right _ _ (show u+l≤k+l+(u+(a j).val) by omega)
    (show k+l+(u+(a j).val)<u+l+(k+l) by have := (a j).isLt;omega)]
  rw [at_right _ _ (show k≤k+l+(u+(a j).val)-(u+l) by omega)
    (show k+l+(u+(a j).val)-(u+l)<k+l by have := (a j).isLt;omega),
    show k+l+(u+(a j).val)-(u+l)-k=(a j).val by omega,at_fin,inv]
  omega

/-- Moving a layered initial block of the terminal order into the head
and appending a copy produces an exact reversible extension. The high
square word acquires a last increasing block on its new largest values. -/
theorem rotate_layer (g : Equiv.Perm (Fin u)) (a : Equiv.Perm (Fin l)) (v : Equiv.Perm (Fin k))
    (layer : Layered a) :
    Good (frame (k+l) (newMiddle g a v)) ↔ Good (frame (l+k) (oldMiddle g a v)) := by
  have inv := ((layered_iff_involution a).mp layer).2
  rw [consecutive_ending_test,consecutive_ending_test,avoid312_sum g a,avoid312_sum v a,avoid312_sum a v]
  constructor
  · rintro ⟨⟨ga,_⟩,⟨va,_⟩,sq⟩
    refine ⟨ga,⟨layer.1,va⟩,?_⟩
    intro i j p ij jp bad
    let lift (x : Fin (l+k+u)) : Fin (k+l+(u+l)) := ⟨x.val,by have := x.isLt;omega⟩
    apply sq (lift i) (lift j) (lift p) (show i.val<j.val from ij) (show j.val<p.val from jp)
    change (testWord _ _ _).val<(testWord _ _ _).val ∧ (testWord _ _ _).val<(testWord _ _ _).val
    rw [old_word _ _ _ _ i.isLt,old_word _ _ _ _ p.isLt,old_word _ _ _ _ j.isLt]
    exact bad
  · rintro ⟨ga,⟨_,va⟩,sq⟩
    refine ⟨⟨ga,layer.1⟩,⟨va,layer.1⟩,?_⟩
    intro i j p ij jp bad
    change i.val<j.val at ij
    change j.val<p.val at jp
    change (testWord _ _ _).val<(testWord _ _ _).val ∧ (testWord _ _ _).val<(testWord _ _ _).val at bad
    by_cases early : p.val<l+k+u
    · rw [old_word _ _ _ _ early,old_word _ _ _ _ (show i.val<l+k+u by omega),
        old_word _ _ _ _ (show j.val<l+k+u by omega)] at bad
      exact sq ⟨i.val,by omega⟩ ⟨j.val,by omega⟩ ⟨p.val,early⟩ ij jp bad
    · rw [appended_word _ _ _ inv p (by omega)] at bad
      by_cases mid : j.val<l+k+u
      · rw [old_word _ _ _ _ mid] at bad
        have lim := (testWord g (directSum a v) ⟨j.val,mid⟩).isLt
        omega
      · rw [appended_word _ _ _ inv j (by omega)] at bad
        omega

end Continuation

namespace LongHead
open Middle

/-- For a 132-avoider whose first b values are the interval directly
above its last value, all larger letters occur immediately after the
first b positions, in increasing order. -/
private theorem forced_high_position {m b r : ℕ} (p : Equiv.Perm (Fin (m+1)))
    (bp : 0<b) (rp : 0<r) (av : Avoids132 p) (last : (p (Fin.last m)).val=r-1)
    (band : ∀ i : Fin (m+1), i.val<b ↔ r≤(p i).val ∧ (p i).val<r+b)
    (j : Fin (m+1)) (high : r+b≤(p j).val) :
    j.val=b+((p j).val-(r+b)) := by
  have jj := j.isLt
  have pj := (p j).isLt
  have l0 := (band 0).mp (show (0 : Fin (m+1)).val<b from bp)
  have jlate : b≤j.val := by have := band j;omega
  have jend : j<Fin.last m := lt_of_le_of_ne (Fin.le_last _) fun eq => by rw [eq,last] at high;omega
  let begin : Fin (m+1) := ⟨b,by omega⟩
  let lower : Fin (m+1) := ⟨r+b,by omega⟩
  have rank := filter_perm_card p (Finset.Ico begin j) (Finset.Ico lower (p j)) (by
    intro i
    simp only [Finset.mem_Ico]
    change b≤ i.val ∧ i.val<j.val ↔ r+b≤(p i).val ∧ (p i).val<(p j).val
    constructor
    · rintro ⟨il,ij⟩
      have ne : p i≠p (Fin.last m) := p.injective.ne (lt_trans (show i<j from ij) jend).ne
      have ih : r+b≤(p i).val := by
        by_contra! sm
        have bandi := band i
        have low : (p i).val<r := by omega
        have diff : (p i).val≠r-1 := fun eq => ne (Fin.ext (eq.trans last.symm))
        exact av i j (Fin.last m) ij jend ⟨show (p i).val<(p (Fin.last m)).val by omega,
          show (p (Fin.last m)).val<(p j).val by omega⟩
      refine ⟨ih,?_⟩
      have diff := p.injective.ne (show i<j from ij).ne
      apply (lt_or_gt_of_ne diff).resolve_right
      intro down
      exact av 0 i j (show (0 : Fin (m+1)).val< i.val by change 0< i.val;omega) ij
        ⟨show (p 0).val<(p j).val by omega,down⟩
    · rintro ⟨ih,ij⟩
      have bnd := band i
      refine ⟨by omega,?_⟩
      by_contra! le
      have diff : j≠i := fun eq => (show p i<p j from ij).ne (congrArg p eq.symm)
      exact av 0 j i (show (0 : Fin (m+1)).val<j.val by change 0<j.val;omega)
        (lt_of_le_of_ne (show j≤ i from le) diff)
        ⟨show (p 0).val<(p i).val by omega,ij⟩)
  rw [Fin.card_Ico,Fin.card_Ico] at rank
  change j.val-b=(p j).val-(r+b) at rank
  omega

private noncomputable def squareWordPerm {u b : ℕ} (g : Equiv.Perm (Fin u)) (t : Equiv.Perm (Fin b)) :
    Equiv.Perm (Fin (b+u)) :=
  let f := testWord g t
  let onto : Function.Surjective f := fun y =>
    ⟨position g ((directSum g t).symm y),
      (position_word g t _).trans ((directSum g t).apply_symm_apply y)⟩
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card _).mpr
    ⟨onto,by simp only [Fintype.card_fin];omega⟩)
  e.trans (finCongr (Nat.add_comm _ _))

private theorem highIntervalBound {n b : ℕ} (g : Equiv.Perm (Fin (n+1)))
    (q : Fin (n+1)) (qb : q.val=b) (low : ∀ i, i<q → g q<g i) :
    (g q).val+1+b≤n+1 := by
  classical
  have inclusion : (Finset.Iio q).image g ⊆ Finset.Ioi (g q) := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_Ioi.mpr (low i (Finset.mem_Iio.mp hi))
  have card := Finset.card_le_card inclusion
  rw [Finset.card_image_of_injective _ g.injective,Fin.card_Iio,Fin.card_Ioi,qb] at card
  have := (g q).isLt
  omega

/-- Position identity (3) for every high letter, including the b
largest ones whose images are in the terminal permutation. The identity
is on actual indices of the original first component. -/
theorem high_equation {b n : ℕ} (g : Equiv.Perm (Fin (n+1))) (t : Equiv.Perm (Fin b))
    (bp : 0<b) (short : b<n+1) (ending : g (Fin.last n)=0)
    (good : Good (frame b (directSum g t))) (j : Fin (n+1))
    (isHigh : (g ⟨b,short⟩).val+1+b+j.val<n+1+b) :
    (directSum g t (offset b (g j))).val=(g ⟨b,short⟩).val+1+b+j.val := by
  let q : Fin (n+1) := ⟨b,short⟩
  let r := (g q).val+1
  let P := squareWordPerm g t
  have convert (i : Fin (b+(n+1))) : (P i).val=(testWord g t i).val := rfl
  have cut : ∀ i : Fin (n+1), i<q ↔ g q<g i ∧ (g i).val≤(g q).val+b :=
    (initial_interval g t bp short ending good).1
  have upper : (g q).val+1+b≤n+1 := highIntervalBound (b:=b) g q rfl (fun i hi => ((cut i).mp hi).1)
  change (g q).val+1+b+j.val<n+1+b at isHigh
  have fst (i : Fin (n+1)) (hi : i<q) : (P (reverseSite (n+1) ⟨i.val,hi⟩)).val=(g i).val := by
    rw [convert,early_word,inLeft _ _ _ (show i.val<n+1 from i.isLt)]
    rfl
  have band (i : Fin (b+(n+1))) : i.val<b ↔ r≤(P i).val ∧ (P i).val<r+b := by
    constructor
    · intro early
      let y : Fin (n+1) := ⟨b-1-i.val,by omega⟩
      have ys : y<q := show b-1-i.val<b by omega
      have eq : i=reverseSite (n+1) ⟨y.val,ys⟩ := Fin.ext (show i.val=b-1-(b-1-i.val) by omega)
      rw [eq,fst _ ys]
      have small := (cut y).mp ys
      change (g q).val+1≤(g y).val ∧ (g y).val<(g q).val+1+b
      have : (g q).val<(g y).val := small.1
      omega
    · intro range
      have rdef : r=(g q).val+1 := rfl
      let v : Fin (n+1) := ⟨(P i).val,by omega⟩
      let y := g.symm v
      have vy : (g y).val=(P i).val := congrArg Fin.val (g.apply_symm_apply v)
      have yq : y<q := (cut y).mpr ⟨show (g q).val<(g y).val by omega,by omega⟩
      have eq : i=reverseSite (n+1) ⟨y.val,yq⟩ := P.injective (Fin.ext ((fst y yq).trans vy).symm)
      rw [eq]
      change b-1-y.val<b
      omega
  have pLast : (P (Fin.last (b+n))).val=r-1 := by
    have eq : Fin.last (b+n)=suffixInput b (Fin.last n) := rfl
    rw [eq,convert,late_word,ending,inLeft _ _ _ (show b+(0 : Fin (n+1)).val<n+1 by simpa using short)]
    change (g q).val=(g q).val+1-1
    omega
  have pav : Avoids132 P := ((consecutive_ending_test g t).mp good).2.2
  let y : Fin (b+(n+1)) := ⟨r+b+j.val,by change (g q).val+1+b+j.val<b+(n+1);omega⟩
  let i := P.symm y
  have iy : (P i).val=r+b+j.val := congrArg Fin.val (P.apply_symm_apply y)
  have pos := forced_high_position (m:=b+n) P bp (show 0<r by dsimp [r];omega) pav pLast band i
    (show r+b≤(P i).val by omega)
  have eq : i=suffixInput b j := Fin.ext (show i.val=b+j.val by omega)
  rw [eq,convert,late_word] at iy
  exact iy

end LongHead

namespace LongHead
open Middle

/-- The two clauses in the paper's position formula (3). Every high
letter has the stated unique preimage. The positions of the b largest
letters are exactly the interval from k through k+b−1. -/
theorem high_positions {b n : ℕ} (g : Equiv.Perm (Fin (n+1))) (t : Equiv.Perm (Fin b))
    (bp : 0<b) (short : b<n+1) (ending : g (Fin.last n)=0)
    (good : Good (frame b (directSum g t))) :
    let q : Fin (n+1) := ⟨b,short⟩
    let a := (g q).val+1+b
    let k := n+1-a
    (∀ i : Fin (n+1), i.val<k → ∃ j : Fin (n+1), j.val=b+(g i).val ∧ (g j).val=a+i.val) ∧
    (∀ i : Fin (n+1), n+1-b≤(g i).val ↔ k≤ i.val ∧ i.val<k+b) ∧
    (k=0 ∨ b<k) := by
  classical
  let q : Fin (n+1) := ⟨b,short⟩
  let a := (g q).val+1+b
  let k := n+1-a
  change (∀ i : Fin (n+1), i.val<k → ∃ j : Fin (n+1), j.val=b+(g i).val ∧ (g j).val=a+i.val) ∧
    (∀ i : Fin (n+1), n+1-b≤(g i).val ↔ k≤ i.val ∧ i.val<k+b) ∧ (k=0 ∨ b<k)
  have init := (initial_interval g t bp short ending good).1
  have acap : a≤n+1 := highIntervalBound g q rfl (fun i hi => ((init i).mp hi).1)
  have eqk : a+k=n+1 := show a+(n+1-a)=n+1 by omega
  have apos : b<a := show b<(g q).val+1+b by omega
  have calculate (i : Fin (n+1)) (ez : i.val<k+b) :
      (directSum g t (offset b (g i))).val=a+i.val :=
    high_equation g t bp short ending good i (show a+i.val<n+1+b by omega)
  have find (i : Fin (n+1)) (ik : i.val<k) :
      ∃ j : Fin (n+1), j.val=b+(g i).val ∧ (g j).val=a+i.val := by
    have loc := calculate i (by omega)
    have inside : b+(g i).val<n+1 := by
      by_contra! outside
      rw [inRight _ _ _ outside] at loc
      omega
    rw [inLeft _ _ _ inside] at loc
    exact ⟨_,rfl,loc⟩
  have top (i : Fin (n+1)) (ik : k≤ i.val) (last : i.val<k+b) : n+1-b≤(g i).val := by
    have eq := calculate i last
    by_contra! small
    have ok : b+(g i).val<n+1 := by omega
    rw [inLeft _ _ _ ok] at eq
    have bound := (g ⟨b+(g i).val,ok⟩).isLt
    change (g ⟨b+(g i).val,ok⟩).val=a+i.val at eq
    omega
  let lo : Fin (n+1) := ⟨k,by omega⟩
  let hi : Fin (n+1) := ⟨k+b,by omega⟩
  let lowValue : Fin (n+1) := ⟨n+1-b,by omega⟩
  let S := Finset.Ico lo hi
  let T := Finset.Ici lowValue
  have inc : S.image g ⊆ T := by
    intro y hy
    obtain ⟨i,ii,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨lb,ub⟩ := Finset.mem_Ico.mp ii
    exact Finset.mem_Ici.mpr (top i lb ub)
  have eq : S.image g=T := Finset.eq_of_subset_of_card_le inc (by
    rw [Finset.card_image_of_injective _ g.injective]
    simp only [S,T,Fin.card_Ico,Fin.card_Ici]
    change n+1-(n+1-b)≤k+b-k
    omega)
  refine ⟨find,?_,?_⟩
  · intro i
    refine ⟨?_,fun v => top i v.1 v.2⟩
    intro bound
    have it : g i∈T := Finset.mem_Ici.mpr bound
    rw [←eq] at it
    obtain ⟨j,js,ij⟩ := Finset.mem_image.mp it
    have limits : lo≤j ∧ j<hi := Finset.mem_Ico.mp js
    exact g.injective ij ▸ (show k≤j.val ∧ j.val<k+b from limits)
  · by_cases kz : k=0
    · exact Or.inl kz
    right
    by_contra! small
    have limits (i : Fin k) : a≤b+(g ⟨i.val,by omega⟩).val ∧ b+(g ⟨i.val,by omega⟩).val<n := by
      let w : Fin (n+1) := ⟨i.val,by omega⟩
      have first := ((init w).mp (show i.val<b by have := i.isLt;omega)).1
      obtain ⟨j,pj,yj⟩ := find w i.isLt
      have jn : j≠Fin.last n := fun endEq => by
        rw [endEq,ending] at yj
        change 0=a+i.val at yj
        omega
      have bound := lt_of_le_of_ne (Fin.le_last j) jn
      change j.val<n at bound
      change (g q).val<(g w).val at first
      change (g q).val+1+b≤b+(g w).val ∧ b+(g w).val<n
      omega
    let f (i : Fin k) : Fin (k-1) := ⟨b+(g ⟨i.val,by omega⟩).val-a,by
      obtain ⟨_,lim⟩ := limits i
      omega⟩
    have inj : Function.Injective f := by
      intro i j eq
      have v := congrArg Fin.val eq
      change b+(g ⟨i.val,by omega⟩).val-a=b+(g ⟨j.val,by omega⟩).val-a at v
      have li := (limits i).1
      have lj := (limits j).1
      have raw := g.injective (Fin.ext (show (g ⟨i.val,by omega⟩).val=(g ⟨j.val,by omega⟩).val by omega))
      exact Fin.ext (congrArg (fun x : Fin (n+1) => x.val) raw)
    have impossible := Fintype.card_le_of_injective f inj
    simp only [Fintype.card_fin] at impossible
    omega

end LongHead

namespace Continuation
open Middle LongHead
variable {u v b h : ℕ}

private theorem read_period (g : Equiv.Perm (Fin u)) (t : Equiv.Perm (Fin b))
    (bp : 0<b) (bh : b≤h) (hu : h≤u) (gc : CutAt g h)
    (good : Good (frame b (directSum g t))) {i : ℕ} (lo : h≤ i) (hi : i<u) :
    atIndex (directSum g t) (b+i)=b+atIndex (directSum g t) i := by
  let j : Fin u := ⟨i,hi⟩
  change atIndex (directSum g t) (offset b j).val=_
  rw [at_fin,at_left _ _ hi,show atIndex g i=(g j).val from at_fin g j]
  exact suffix_period g t bp bh hu gc good j lo

/-- Any two tail completions of the same prefix agree numerically all
the way to the end of the shorter one, even when their sizes differ. -/
theorem agree_through_common_length
    (g : Equiv.Perm (Fin u)) (t : Equiv.Perm (Fin b))
    (g' : Equiv.Perm (Fin v)) (t' : Equiv.Perm (Fin b))
    (bp : 0<b) (bh : b≤h) (hu : h≤u) (hv : h≤v) (gc : CutAt g h) (gc' : CutAt g' h)
    (good : Good (frame b (directSum g t))) (good' : Good (frame b (directSum g' t')))
    (initial : ∀ k, k<h+b → atIndex (directSum g t) k=atIndex (directSum g' t') k)
    (k : ℕ) (ku : k<u+b) (kv : k<v+b) :
    atIndex (directSum g t) k=atIndex (directSum g' t') k := by
  induction k using Nat.strong_induction_on with
  | h k smaller =>
    by_cases inside : k<h+b
    · exact initial _ inside
    have eq : b+(k-b)=k := by omega
    have old := read_period g t bp bh hu gc good (i:=k-b) (by omega) (by omega)
    have new := read_period g' t' bp bh hv gc' good' (i:=k-b) (by omega) (by omega)
    rw [eq] at old new
    rw [old,new,smaller (k-b) (by omega) (by omega) (by omega)]

private theorem no_unequal_extension {r r' : ℕ}
    (g : Equiv.Perm (Fin u)) (t : Equiv.Perm (Fin b))
    (g' : Equiv.Perm (Fin v)) (t' : Equiv.Perm (Fin b))
    (rb : r<b) (eligible : Eligible t r) (sizes : u+r=v+r')
    (agree : ∀ k, k<u+b → k<v+b → atIndex (directSum g t) k=atIndex (directSum g' t') k) : ¬u<v := by
  intro lt
  let y : Fin v := g'.symm ⟨u,lt⟩
  have yy : (g' y).val=u := congrArg Fin.val (g'.apply_symm_apply _)
  have yu : y.val<u+b := by have := y.isLt;omega
  have left := agree y.val yu (by have := y.isLt;omega)
  rw [at_left _ _ y.isLt,at_fin,yy] at left
  by_cases sm : y.val<u
  · rw [at_left _ _ sm] at left
    have := at_lim g sm
    omega
  · rw [at_right _ _ (by omega) yu] at left
    let j : Fin b := ⟨y.val-u,by omega⟩
    have tj : (t j).val=0 := by rw [show atIndex t (y.val-u)=(t j).val from at_fin t j] at left;omega
    exact eligible.2 j (show y.val-u<r by have := y.isLt;omega) tj

/-- At each total length, a head and its first b tail letters permit at
most one choice of retained length and number of reinserted maxima.
The boundary obstruction uses the missing minimum in exactly the
prefix required by the insertion theorem. -/
theorem unique_marked_sizes {r r' : ℕ} (g : Equiv.Perm (Fin u)) (t : Equiv.Perm (Fin b))
    (g' : Equiv.Perm (Fin v)) (t' : Equiv.Perm (Fin b))
    (rb : r<b) (rb' : r'<b) (bh : b≤h) (hu : h≤u) (hv : h≤v)
    (gc : CutAt g h) (gc' : CutAt g' h) (good : Good (frame b (directSum g t)))
    (good' : Good (frame b (directSum g' t'))) (el : Eligible t r) (el' : Eligible t' r')
    (base : ∀ k, k<h+b → atIndex (directSum g t) k=atIndex (directSum g' t') k)
    (len : u+r=v+r') : u=v ∧ r=r' := by
  have agree := agree_through_common_length g t g' t' (by omega) bh hu hv gc gc' good good' base
  have noLeft := no_unequal_extension g t g' t' rb el len agree
  have noRight := no_unequal_extension g' t' g t rb' el' len.symm (fun k h1 h2 => (agree k h2 h1).symm)
  omega

end Continuation

namespace Continuation
open Middle LongHead

private theorem layer_cast {m n : ℕ} (eq : m=n) (p : Equiv.Perm (Fin m)) :
    Layered (castDeck eq p) ↔ Layered p := by cases eq;rfl

private theorem rev_layer (n : ℕ) : Layered (Fin.revPerm : Equiv.Perm (Fin n)) :=
  (layered_iff_involution _).mpr ⟨(fun _ _ _ _ jk bad => (Fin.rev_strictAnti jk).not_gt bad.1),Fin.rev_rev⟩

private theorem first_factor_at {p k : ℕ} (t : Equiv.Perm (Fin ((p+1)+k))) (tl : Layered t)
    (zero : (t ((Fin.last p).castAdd k)).val=0) :
    ∃ v : Equiv.Perm (Fin k), Layered v ∧ t=directSum Fin.revPerm v := by
  let _ : NeZero ((p+1)+k) := ⟨by omega⟩
  have cut := minimum_is_cut tl.1 (z:=(Fin.last p).castAdd k) (Fin.ext zero)
  have atCut : CutAt t (p+1) := by
    intro j
    have atJ := cut j
    change (t j).val≤p ↔ j.val≤p at atJ
    omega
  obtain ⟨⟨a,v⟩,eq,_⟩ := split_at_boundary t atCut
  rw [←eq] at tl zero
  obtain ⟨al,vl⟩ := (layered_directSum_iff a v).mp tl
  rw [directSum_left] at zero
  have first := layered_last_zero a al (Fin.ext zero)
  exact ⟨v,vl,by rw [←eq,first]⟩

private theorem first_factor {b : ℕ} (bp : 0<b) (t : Equiv.Perm (Fin b)) (tl : Layered t) :
    ∃ p k, ∃ eq : b=p+1+k, ∃ v : Equiv.Perm (Fin k), Layered v ∧
      castDeck eq t=directSum Fin.revPerm v := by
  let x := t.symm (⟨0,bp⟩ : Fin b)
  let p := x.val
  let k := b-(p+1)
  have eq : b=p+1+k := by change b=x.val+1+(b-(x.val+1));have := x.isLt;omega
  have vlow : (castDeck eq t ((Fin.last p).castAdd k)).val=0 := by
    rw [castDeck_val]
    have same : Fin.cast eq.symm ((Fin.last p).castAdd k)=x := Fin.ext rfl
    rw [same]
    exact congrArg Fin.val (t.apply_symm_apply _)
  obtain ⟨v,vl,head⟩ := first_factor_at (castDeck eq t) ((layer_cast eq t).mpr tl) vlow
  exact ⟨p,k,eq,v,vl,head⟩

/-- A completed retained middle and its terminal insertion count,
with a prescribed first component and first b subsequent letters. -/
structure Completion (b h N : ℕ) (base : ℕ → ℕ) where
  u : ℕ
  r : ℕ
  g : Equiv.Perm (Fin u)
  t : Equiv.Perm (Fin b)
  len : u+r=N
  marked : r<b
  contains : h≤u
  valid : Good (frame b (directSum g t))
  el : Eligible t r
  cut : CutAt g h
  initial : ∀ k, k<h+b → atIndex (directSum g t) k=base k

private theorem unique_completion {b h N : ℕ} {base : ℕ → ℕ} (bh : b≤h) :
    Subsingleton (Completion b h N base) := by
  constructor
  rintro ⟨u,r,g,t,len,rb,hu,hg,el,gc,head⟩ ⟨v,r',g',t',len',rb',hv,hg',el',gc',head'⟩
  have baseEq (k : ℕ) (hk : k<h+b) := (head k hk).trans (head' k hk).symm
  obtain ⟨eq,er⟩ := unique_marked_sizes g t g' t' rb rb' bh hu hv gc gc' hg hg' el el' baseEq
    (len.trans len'.symm)
  subst v
  subst r'
  have allEq := agree_through_common_length g t g' t' (by omega) bh hu hv gc gc' hg hg' baseEq
  have geq : g=g' := by
    apply Equiv.ext
    intro i
    have eq := allEq i.val (by have := i.isLt;omega) (by have := i.isLt;omega)
    rw [at_left _ _ i.isLt,at_left _ _ i.isLt,at_fin,at_fin] at eq
    exact Fin.ext eq
  have teq : t=t' := by
    apply Equiv.ext
    intro i
    have bound : u+i.val<u+b := by have := i.isLt;omega
    have eq := allEq (u+i.val) bound bound
    rw [at_right _ _ (by omega) bound,at_right _ _ (by omega) bound,Nat.add_sub_cancel_left,at_fin,at_fin] at eq
    exact Fin.ext (by omega)
  subst g'
  subst t'
  rfl

private theorem append_one {b h N : ℕ} {base : ℕ → ℕ} (c : Completion b h N base)
    (layer : Layered c.t) :
    ∃ next : Completion b h (N+1) base, Layered next.t := by
  rcases c with ⟨u,r,g,t,len,rb,hu,good,el,gc,initial⟩
  change Layered t at layer
  obtain ⟨p,k,eq,v,vl,factor⟩ := first_factor (by omega) t layer
  subst b
  change t=directSum (Fin.revPerm : Equiv.Perm (Fin (p+1))) v at factor
  subst t
  let a : Equiv.Perm (Fin (p+1)) := Fin.revPerm
  have firstZero : (directSum a v ((Fin.last p).castAdd k)).val=0 := by rw [directSum_left];exact congrArg Fin.val (Fin.rev_last p)
  have le : r≤p := by
    by_contra! bad
    exact el.2 ((Fin.last p).castAdd k) bad firstZero
  rcases le.lt_or_eq with less|eq
  · have allowed : Eligible (directSum a v) (r+1) := by
      refine ⟨fun i j q ij jq _ => layer.2 i j q ij jq,?_⟩
      intro i small zero
      have eq := (directSum a v).injective (Fin.ext (zero.trans firstZero.symm))
      have vals := congrArg Fin.val eq
      change i.val=p at vals
      omega
    exact ⟨⟨u,r+1,g,directSum a v,by omega,by omega,hu,good,allowed,gc,initial⟩,layer⟩
  · subst r
    let aa := rev_layer (p+1)
    have nextGood := (rotate_layer g a v aa).mpr good
    have nextLayer := (layered_directSum_iff v a).mpr ⟨vl,aa⟩
    let next : Completion (k+(p+1)) h (N+1) base :=
      ⟨u+(p+1),0,directSum g a,directSum v a,by omega,by omega,by omega,nextGood,
       ⟨fun i j q ij jq _ => nextLayer.2 i j q ij jq,fun _ small => False.elim (Nat.not_lt_zero _ small)⟩,
       sum_cut g a hu gc,fun i hi => (unchanged g a v (i:=i) (by omega)).trans (initial i (by omega))⟩
    have permute : k+(p+1)=p+1+k := Nat.add_comm _ _
    exact Eq.mp (congrArg (fun b' => ∃ y : Completion b' h (N+1) base, Layered y.t) permute)
      ⟨next,nextLayer⟩

/-- For every valid seed with a layered terminal order, there is exactly
one completion at *each* larger total length, including after incomplete
copies of a period. No classification of the seed itself is assumed. -/
theorem exactly_one_at_every_length {b h : ℕ} (alpha : Equiv.Perm (Fin h)) (sigma : Equiv.Perm (Fin b))
    (bp : 0<b) (bh : b≤h) (tl : Layered sigma) (valid : Good (frame b (directSum alpha sigma))) (extra : ℕ) :
    Nat.card (Completion b h (h+extra) (atIndex (directSum alpha sigma)))=1 := by
  let base := atIndex (directSum alpha sigma)
  have init : ∃ c : Completion b h h base, Layered c.t :=
    ⟨⟨h,0,alpha,sigma,by omega,bp,le_rfl,valid,
        ⟨fun i j q ij jq _ => tl.2 i j q ij jq,fun _ x => False.elim (Nat.not_lt_zero _ x)⟩,
        fun i => iff_of_true (alpha i).isLt i.isLt,fun _ _ => rfl⟩,tl⟩
  have exist (d : ℕ) : ∃ c : Completion b h (h+d) base, Layered c.t := by
    induction d with
    | zero => simpa using init
    | succ d ih =>
      obtain ⟨c,layer⟩ := ih
      exact append_one c layer
  obtain ⟨c,_⟩ := exist extra
  let _ : Subsingleton (Completion b h (h+extra) base) := unique_completion bh
  let _ : Unique (Completion b h (h+extra) base) := { default := c, uniq := fun _ => Subsingleton.elim _ _ }
  exact Nat.card_unique

end Continuation

namespace LongHead
open Middle

/-- The order of the b largest values is the inverse of the terminal
permutation. Avoidance in that interval forces the terminal permutation
to be layered even in the second long-head family. -/
theorem seed_terminal_layered {b n : ℕ} (g : Equiv.Perm (Fin (n+1))) (t : Equiv.Perm (Fin b))
    (bp : 0<b) (short : b<n+1) (ending : g (Fin.last n)=0)
    (good : Good (frame b (directSum g t))) : Layered t := by
  let q : Fin (n+1) := ⟨b,short⟩
  let a := (g q).val+1+b
  let k := n+1-a
  have init := (initial_interval g t bp short ending good).1
  have acap : a≤n+1 := highIntervalBound (b:=b) g q rfl (fun i hi => ((init i).mp hi).1)
  have eqk : a+k=n+1 := show a+(n+1-a)=n+1 by omega
  have apos : b<a := show b<(g q).val+1+b by omega
  have top := (high_positions g t bp short ending good).2.1
  let ix (i : Fin b) : Fin (n+1) := ⟨k+i.val,by have := i.isLt;omega⟩
  have rank (i : Fin b) : (g (ix i)).val=n+1-b+(t.symm i).val := by
    have hi : n+1-b≤(g (ix i)).val := (top (ix i)).mpr
      (show k≤k+i.val ∧ k+i.val<k+b by have := i.isLt;omega)
    have eq := high_equation g t bp short ending good (ix i) (show a+(k+i.val)<n+1+b by have := i.isLt;omega)
    have ge : n+1≤b+(g (ix i)).val := by omega
    rw [inRight _ _ _ ge] at eq
    let x : Fin b := ⟨b+(g (ix i)).val-(n+1),by have := (g (ix i)).isLt;omega⟩
    have eq' : n+1+(t x).val=a+(k+i.val) := eq
    have equal : t x=i := Fin.ext (by omega)
    have ex : x=t.symm i := t.injective (equal.trans (t.apply_symm_apply _).symm)
    have num := congrArg Fin.val ex
    change b+(g (ix i)).val-(n+1)=(t.symm i).val at num
    omega
  have checks := (consecutive_ending_test g t).mp good
  have inverseAv : Avoids312 t.symm := by
    intro i j z ij jz bad
    apply checks.1 (ix i) (ix j) (ix z)
      (Nat.add_lt_add_left (show i.val<j.val from ij) k) (Nat.add_lt_add_left (show j.val<z.val from jz) k)
    change (g (ix j)).val<(g (ix z)).val ∧ (g (ix z)).val<(g (ix i)).val
    rw [rank,rank,rank]
    exact ⟨Nat.add_lt_add_left bad.1 _,Nat.add_lt_add_left bad.2 _⟩
  refine ⟨checks.2.1,?_⟩
  intro i j z ij jz bad
  apply inverseAv (t z) (t i) (t j) bad.1 bad.2
  simp only [t.symm_apply_apply]
  exact ⟨ij,jz⟩

end LongHead

namespace Continuation
open Middle LongHead

/-- The first h+b letters of a completed middle reproduce the square
test of its seed. Any completion, at any length, therefore certifies
the seed's own classical avoidance conditions. -/
theorem truncate {b h N : ℕ} (alpha : Equiv.Perm (Fin h)) (sigma : Equiv.Perm (Fin b))
    (c : Completion b h N (atIndex (directSum alpha sigma))) :
    Good (frame b (directSum alpha sigma)) := by
  let mid := directSum c.g c.t
  let seed := directSum alpha sigma
  have hu := c.contains
  have input (i : Fin (h+b)) : (mid ⟨i.val,by have := i.isLt;omega⟩).val=(seed i).val := by
    exact ((at_fin mid ⟨i.val,by have := i.isLt;omega⟩).symm.trans (c.initial i.val i.isLt)).trans (at_fin seed i)
  have ga := (frame_avoids_iff _).mp c.valid.1
  have sav : Avoids312 seed := by
    intro i j k ij jk bad
    apply ga ⟨i.val,by have := i.isLt;omega⟩ ⟨j.val,by have := j.isLt;omega⟩
      ⟨k.val,by have := k.isLt;omega⟩ (show i.val<j.val from ij) (show j.val<k.val from jk)
    change (mid _).val<(mid _).val ∧ (mid _).val<(mid _).val
    rw [input j,input k,input i]
    exact bad
  have sameG (k : ℕ) (kh : k<h) : atIndex c.g k=atIndex alpha k := by
    have eq := c.initial k (by omega)
    rw [at_left _ _ (by omega),at_left _ _ kh] at eq
    exact eq
  have square (i : Fin (b+h)) : (testWord c.g c.t ⟨i.val,by have := i.isLt;omega⟩).val=(testWord alpha sigma i).val := by
    rw [word_at,word_at]
    by_cases early : i.val<b
    · rw [if_pos early,if_pos early]
      exact c.initial _ (by omega)
    · rw [if_neg early,if_neg early,sameG (i.val-b) (by have := i.isLt;omega)]
      exact c.initial _ (by have := at_lim alpha (show i.val-b<h by have := i.isLt;omega);omega)
  obtain ⟨aa,sa⟩ := (avoid312_sum alpha sigma).mp sav
  refine (consecutive_ending_test alpha sigma).mpr ⟨aa,sa,?_⟩
  intro i j k ij jk bad
  apply ((consecutive_ending_test c.g c.t).mp c.valid).2.2
    ⟨i.val,by have := i.isLt;omega⟩ ⟨j.val,by have := j.isLt;omega⟩ ⟨k.val,by have := k.isLt;omega⟩
    (show i.val<j.val from ij) (show j.val<k.val from jk)
  change (testWord _ _ _).val<(testWord _ _ _).val ∧ (testWord _ _ _).val<(testWord _ _ _).val
  rw [square i,square k,square j]
  exact bad

/-- For genuine long indecomposable seeds the completion count is
exactly the zero-or-one indicator of the seed square test, at all sizes. -/
theorem full_seed_count {b n : ℕ} (alpha : Equiv.Perm (Fin (n+1))) (sigma : Equiv.Perm (Fin b))
    (bp : 0<b) (short : b<n+1) (endInMinimum : alpha (Fin.last n)=0) (extra : ℕ) :
    Nat.card (Completion b (n+1) (n+1+extra) (atIndex (directSum alpha sigma)))=
      @ite ℕ (Good (frame b (directSum alpha sigma))) (Classical.propDecidable _) 1 0 := by
  classical
  by_cases good : Good (frame b (directSum alpha sigma))
  · rw [if_pos good]
    exact exactly_one_at_every_length alpha sigma bp short.le
      (seed_terminal_layered alpha sigma bp short endInMinimum good) good extra
  · rw [if_neg good]
    let _ : IsEmpty (Completion b (n+1) (n+1+extra) (atIndex (directSum alpha sigma))) :=
      ⟨fun c => good (truncate alpha sigma c)⟩
    exact Nat.card_of_isEmpty

end Continuation

namespace SimpleHead
open Continuation Middle

/-- A marked permutation pair in the first longer-head family. The
seed's maximum occurs in its initial b positions, and the outer length
is 4b+(s+1)+extra. -/
structure Family (b s extra : ℕ) where
  alpha : Equiv.Perm (Fin (b+(s+1)))
  sigma : Equiv.Perm (Fin b)
  ends : alpha (Fin.last (b+s))=0
  early : ∃ i : Fin b, alpha (i.castAdd (s+1))=Fin.last (b+s)
  body : Completion b (b+(s+1)) (b+(s+1)+extra) (atIndex (directSum alpha sigma))

private theorem make_properties {b : ℕ} (bp : 0<b) (t : Equiv.Perm (Fin b)) (s : ℕ) :
    make t (s+1) (Fin.last (b+s))=0 ∧
    ∃ i : Fin b, make t (s+1) (i.castAdd (s+1))=Fin.last (b+s) := by
  constructor
  · apply Fin.ext
    change (make t _ ((Fin.last s).natAdd b)).val=0
    rw [end_val]
    change s+1-1-s=0
    omega
  · let hi : Fin b := ⟨b-1,by omega⟩
    refine ⟨t.symm hi,Fin.ext ?_⟩
    rw [begin_val,t.apply_symm_apply]
    change s+1+(b-1)=b+s
    omega

/-- Every marked size in the first longer-head family has exactly one
permutation pair per layered terminal seed, including all incomplete
rightmost periods. -/
theorem family_count {b : ℕ} (bp : 0<b) (s extra : ℕ) : Nat.card (Family b s extra)=2^(b-1) := by
  classical
  let f (x : Family b s extra) : {p : Equiv.Perm (Fin b) // Layered p} :=
    ⟨x.sigma,((classify_maximum_early bp x.alpha x.sigma x.ends x.early).mp
      (truncate x.alpha x.sigma x.body)).1⟩
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨a,t,e,m,c⟩ ⟨a',t',e',m',c'⟩ eq
      have teq : t=t' := congrArg Subtype.val eq
      subst t'
      have e1 := ((classify_maximum_early bp a t e m).mp (truncate a t c)).2
      have e2 := ((classify_maximum_early bp a' t e' m').mp (truncate a' t c')).2
      have ae : a=a' := e1.trans e2.symm
      clear e1 e2
      subst a'
      have ce : c=c' := (unique_completion (show b≤b+(s+1) by omega)).allEq c c'
      subst c'
      rfl
    · rintro ⟨t,tl⟩
      let a := make t (s+1)
      obtain ⟨e,m⟩ := make_properties bp t s
      have valid := (seed_exact bp t t (s+1)).mpr ⟨tl,rfl⟩
      have one := exactly_one_at_every_length a t bp (show b≤b+(s+1) by omega) tl valid extra
      obtain ⟨c⟩ : Nonempty (Completion b (b+(s+1)) (b+(s+1)+extra) (atIndex (directSum a t))) := by
        by_contra! empty
        let _ : IsEmpty (Completion b (b+(s+1)) (b+(s+1)+extra) (atIndex (directSum a t))) := empty
        rw [Nat.card_of_isEmpty] at one
        contradiction
      exact ⟨⟨a,t,e,m,c⟩,rfl⟩
  rw [Nat.card_congr (Equiv.ofBijective f bij),Layers.layered_card]

noncomputable def familySeries : PowerSeries ℤ := PowerSeries.mk fun n =>
  if 5≤n then
    ∑ v ∈ Finset.antidiagonal (n-5),
      ∑ w ∈ Finset.antidiagonal v.2,
        if 4 ∣ w.1 then (Nat.card (Family (w.1/4+1) v.1 w.2) : ℤ) else 0
  else 0

/-- The first longer-head summand of the unrestricted enumeration,
obtained from all its individually counted permutations. -/
theorem family_generating_function :
    let x : PowerSeries ℤ := PowerSeries.X
    (1-x)^2*(1-2*x^4)*familySeries=x^5 := by
  let x : PowerSeries ℤ := PowerSeries.X
  let p := Periodic.progression 1 1
  let q := Periodic.progression 4 2
  have product : familySeries=x^5*(p*(q*p)) := by
    apply PowerSeries.ext
    intro n
    rw [familySeries,PowerSeries.coeff_mk,show x^5=(PowerSeries.X : PowerSeries ℤ)^5 from rfl,
      PowerSeries.coeff_X_pow_mul']
    split_ifs with hn
    · rw [PowerSeries.coeff_mul]
      apply Finset.sum_congr rfl
      intro v _
      rw [PowerSeries.coeff_mul]
      simp only [p,q,Periodic.progression,PowerSeries.coeff_mk,one_dvd,if_true,one_pow,one_mul,mul_one]
      apply Finset.sum_congr rfl
      intro w _
      by_cases divides : 4 ∣ w.1
      · simp [divides,family_count]
      · simp [divides]
    · rfl
  have one : (1-x)*p=1 := by simpa [x,p] using Periodic.progression_identity (d:=1) (by decide) 1
  have four : (1-2*x^4)*q=1 := by simpa [x,q] using Periodic.progression_identity (d:=4) (by decide) 2
  change (1-x)^2*(1-2*x^4)*familySeries=x^5
  rw [product]
  calc
    _ = x^5*((1-x)*p)^2*((1-2*x^4)*q) := by ring
    _ = _ := by rw [one,four];ring

end SimpleHead

namespace EqualBlocks
open SimpleHead Continuation Middle

private theorem read_cast {m n : ℕ} (eq : m=n) (p : Equiv.Perm (Fin m)) (i : ℕ) :
    atIndex (castDeck eq p) i=atIndex p i := by cases eq;rfl

def blocks (B : ℕ) : (count : ℕ) → Equiv.Perm (Fin (count*B))
  | 0 => Equiv.refl _
  | c+1 => castDeck (Nat.succ_mul c B).symm (directSum (blocks B c) Fin.revPerm)

private theorem blocks_layer (B c : ℕ) : Layered (blocks B c) := by
  induction c with
  | zero =>
    constructor <;> intro i <;> have impossible := i.isLt <;> simp at impossible
  | succ c ih =>
    rw [blocks,layer_cast,layered_directSum_iff]
    exact ⟨ih,rev_layer B⟩

private theorem block_position {B d c j : ℕ} (dc : d<c) (jb : j<B) : d*B+j<c*B := by
  have bound := Nat.mul_le_mul_right B (Nat.succ_le_of_lt dc)
  rw [Nat.succ_mul] at bound
  omega

private theorem blocks_at {B c d j : ℕ} (dc : d<c) (jb : j<B) :
    atIndex (blocks B c) (d*B+j)=d*B+(B-1-j) := by
  induction c with
  | zero => omega
  | succ c ih =>
    rw [blocks,read_cast]
    by_cases small : d<c
    · rw [at_left _ _ (block_position small jb),ih small]
    · have eq : d=c := by omega
      subst d
      rw [at_right _ _ (show c*B≤c*B+j by omega) (show c*B+j<c*B+B by omega),Nat.add_sub_cancel_left,
        atIndex,dif_pos jb]
      change c*B+(B-(j+1))=_
      omega

private theorem make_begin {b : ℕ} (p : Equiv.Perm (Fin b)) (s : ℕ) {i : ℕ} (ib : i<b) :
    atIndex (make p s) i=s+atIndex p i := by
  rw [atIndex,dif_pos (show i<b+s by omega),atIndex,dif_pos ib]
  exact begin_val p s ⟨i,ib⟩

private theorem make_end {b : ℕ} (p : Equiv.Perm (Fin b)) (s : ℕ) {i : ℕ} (lo : b≤ i) (lim : i<b+s) :
    atIndex (make p s) i=b+s-1-i := by
  rw [atIndex,dif_pos lim]
  change headVal p s i=_
  rw [headVal,dif_neg lo.not_gt]

/-- The second longer head has c+1 full descending blocks of length
b+s, shifted upward by s, followed by all s smaller entries decreasing. -/
def head (b s c : ℕ) := make (blocks (b+s) (c+1)) s

private theorem within {b s c d j : ℕ} (dc : d<c+1) (jb : j<b+s) :
    atIndex (head b s c) (d*(b+s)+j)=s+d*(b+s)+(b+s-1-j) := by
  rw [head,make_begin _ _ (block_position dc jb),blocks_at dc jb]
  omega

private theorem below {b s c i : ℕ} (lo : (c+1)*(b+s)≤ i) (lim : i<(c+1)*(b+s)+s) :
    atIndex (head b s c) i=(c+1)*(b+s)+s-1-i :=
  make_end _ _ lo lim

private theorem rev_at {b i : ℕ} (ib : i<b) : atIndex (Fin.revPerm : Equiv.Perm (Fin b)) i=b-1-i := by
  rw [atIndex,dif_pos ib]
  change b-(i+1)=b-1-i
  omega

/-- The seed's high square word has just one cut, with two increasing
intervals. The lower interval has exactly 2s values. -/
private theorem square_values {b s c : ℕ} (bp : 0<b)
    (i : Fin (b+((c+1)*(b+s)+s))) :
    (testWord (head b s c) (Fin.revPerm : Equiv.Perm (Fin b)) i).val=
      if i.val<c*(b+s)+2*b then 2*s+i.val else i.val-(c*(b+s)+2*b) := by
  let B := b+s
  have Bpos : 0<B := by dsimp [B];omega
  have length : (c+1)*(b+s)=c*(b+s)+(b+s) := Nat.succ_mul _ _
  have bound := i.isLt
  rw [word_at]
  by_cases first : i.val<b
  · rw [if_pos first,if_pos (show i.val<c*(b+s)+2*b by omega),
      at_left _ _ (show b-1-i.val<(c+1)*(b+s)+s by omega)]
    have eq := within (b:=b) (s:=s) (d:=0) (c:=c) (j:=b-1-i.val) (by omega) (by omega)
    simp only [Nat.zero_mul,zero_add,add_zero] at eq
    omega
  · rw [if_neg first]
    let j := i.val-b
    have jv : b+j=i.val := by dsimp [j];omega
    by_cases body : j<(c+1)*(b+s)
    · let d := j/B
      let e := j%B
      have ej : e<b+s := Nat.mod_lt _ Bpos
      have de : d*(b+s)+e=j := by
        change (j/B)*B+j%B=j
        rw [Nat.mul_comm,Nat.add_comm,Nat.mod_add_div]
      have dc : d<c+1 := (Nat.div_lt_iff_lt_mul Bpos).mpr body
      have image : atIndex (head b s c) (i.val-b)=s+d*(b+s)+(b+s-1-e) := by
        change atIndex _ j=_
        rw [←de]
        exact within dc ej
      rw [image]
      have step : (d+1)*(b+s)=d*(b+s)+(b+s) := Nat.succ_mul _ _
      by_cases before : d<c
      · have boundD := Nat.mul_le_mul_right (b+s) (Nat.succ_le_of_lt before)
        change (d+1)*(b+s)≤c*(b+s) at boundD
        have indexEq : b+(s+d*(b+s)+(b+s-1-e))=(d+1)*(b+s)+(b+s-1-e) := by omega
        rw [indexEq,at_left _ _ (show (d+1)*(b+s)+(b+s-1-e)<(c+1)*(b+s)+s by omega),
          within (show d+1<c+1 by omega) (show b+s-1-e<b+s by omega),
          if_pos (show i.val<c*(b+s)+2*b by omega)]
        omega
      · have lastD : d=c := by omega
        rw [lastD] at de ⊢
        by_cases es : e<b
        · rw [at_right _ _ (show (c+1)*(b+s)+s≤b+(s+c*(b+s)+(b+s-1-e)) by omega)
            (show b+(s+c*(b+s)+(b+s-1-e))<(c+1)*(b+s)+s+b by omega),
            rev_at (show b+(s+c*(b+s)+(b+s-1-e))-((c+1)*(b+s)+s)<b by omega),
            if_pos (show i.val<c*(b+s)+2*b by omega)]
          omega
        · rw [at_left _ _ (show b+(s+c*(b+s)+(b+s-1-e))<(c+1)*(b+s)+s by omega),
            below (show (c+1)*(b+s)≤b+(s+c*(b+s)+(b+s-1-e)) by omega)
              (show b+(s+c*(b+s)+(b+s-1-e))<(c+1)*(b+s)+s by omega),
            if_neg (show ¬i.val<c*(b+s)+2*b by omega)]
          omega
    · have lim : i.val-b<(c+1)*(b+s)+s := by omega
      rw [below (show (c+1)*(b+s)≤ i.val-b from Nat.le_of_not_gt body) lim]
      have xsmall : b+((c+1)*(b+s)+s-1-(i.val-b))<b+s := by dsimp [j] at body;omega
      rw [at_left _ _ (show b+((c+1)*(b+s)+s-1-(i.val-b))<(c+1)*(b+s)+s by omega)]
      have eq := within (b:=b) (s:=s) (d:=0) (c:=c) (by omega) xsmall
      simp only [Nat.zero_mul,zero_add,add_zero] at eq
      rw [eq,if_neg (show ¬i.val<c*(b+s)+2*b by dsimp [j] at body;omega)]
      omega

/-- Every equal-block head prescribed by the fourth structural family
is realized by a genuine 312-avoider with 132-avoiding square. -/
theorem seed_good {b s c : ℕ} (bp : 0<b) :
    Good (frame b (directSum (head b s c) (Fin.revPerm : Equiv.Perm (Fin b)))) := by
  refine (consecutive_ending_test _ _).mpr ⟨(head_avoids _ _).mpr (blocks_layer _ _).1,(rev_layer _).1,?_⟩
  intro i j k ij jk bad
  change i.val<j.val at ij
  change j.val<k.val at jk
  change (testWord _ _ _).val<(testWord _ _ _).val ∧ (testWord _ _ _).val<(testWord _ _ _).val at bad
  rw [square_values bp i,square_values bp k,square_values bp j] at bad
  have := k.isLt
  have length : (c+1)*(b+s)=c*(b+s)+(b+s) := Nat.succ_mul _ _
  split_ifs at bad <;> omega

end EqualBlocks

namespace LongHead
open Continuation Middle

/-- All equations below concern the original permutation on positions
strictly below n. A single structure names the parameters used by
the interval argument for the second longer-head branch. -/
structure Routing where
  n : ℕ
  b : ℕ
  r : ℕ
  k : ℕ
  f : ℕ → ℕ
  bpos : 0<b
  rpos : 0<r
  kbig : b<k
  size : n=r+b+k
  bounded : ∀ i,i<n → f i<n
  onto : ∀ j,j<n → ∃ i,i<n ∧ f i=j
  inject : ∀ i j,i<n → j<n → f i=f j → i=j
  avoids : ∀ i j l,i<j → j<l → l<n → ¬(f j<f l ∧ f l<f i)
  low : ∀ i,i<n → (i<b ↔ r≤f i ∧ f i<r+b)
  after : f b=r-1
  terminal : f (n-1)=0
  copy : ∀ j,j<k → b+f j<n ∧ f (b+f j)=r+b+j
  end_band : ∀ i,i<n → (n-b≤f i ↔ k≤ i ∧ i<k+b)

namespace Routing
variable (c : Routing)

def ReversedBlock (B l : ℕ) : Prop :=
  ∀ j,j<B → c.f (l*B+j)=(B-c.b)+l*B+(B-1-j)

private theorem propagate {B : ℕ} (width : c.b<B) (shape : c.r+c.b=B+(B-c.b))
    (first : c.ReversedBlock B 0) (i : ℕ) (allow : i*B≤c.k) : c.ReversedBlock B i := by
  induction i with
  | zero => exact first
  | succ i ih =>
    have step : (i+1)*B=i*B+B := Nat.succ_mul _ _
    change (i+1)*B≤c.k at allow
    have prev := ih (by omega)
    intro j jb
    let l := B-1-j
    have small : l<B := by dsimp [l];omega
    have back : B-1-l=j := by dsimp [l];omega
    have eq := (c.copy (i*B+l) (by omega)).2
    rw [prev l small,back] at eq
    rw [show c.b+(B-c.b+i*B+j)=(i+1)*B+j by omega] at eq
    change c.f ((i+1)*B+j)=_
    rw [eq]
    dsimp [l]
    omega

/-- An initial reverse block of the forced half-size propagates.
A partial final block would place a high value outside the head or
one of its b largest values outside its compulsory position interval. -/
theorem no_partial_block {B : ℕ} (width : c.b<B) (shape : c.r+c.b=B+(B-c.b))
    (first : c.ReversedBlock B 0) : B ∣ c.k := by
  let m := c.k/B
  let q := c.k%B
  have positive : 0<B := by omega
  have qsmall : q<B := Nat.mod_lt _ positive
  have mq : m*B+q=c.k := by
    change (c.k/B)*B+c.k%B=c.k
    rw [Nat.mul_comm,Nat.add_comm,Nat.mod_add_div]
  have current := c.propagate width shape first m (by omega)
  by_cases zero : q=0
  · exact ⟨m,by rw [←mq,zero,Nat.add_zero,Nat.mul_comm]⟩
  by_cases stop : q≤c.b
  · have loc := c.copy (m*B) (by omega)
    have f := current 0 positive
    simp only [Nat.add_zero,Nat.sub_zero] at f
    rw [f] at loc
    have sz := c.size
    have z := c.terminal
    obtain ⟨lim,copy⟩ := loc
    have same : c.b+(B-c.b+m*B+(B-1))=c.n-1 := by omega
    rw [same,z] at copy
    have := c.bpos
    omega
  · let j := q-c.b
    have jb : j<B := by dsimp [j];omega
    have before : m*B+j<c.k := by dsimp [j];have := c.bpos;omega
    obtain ⟨lim,output⟩ := c.copy (m*B+j) before
    have top : c.n-c.b≤c.f (c.b+c.f (m*B+j)) := by rw [output];dsimp [j];have := c.size;omega
    have wherePos := ((c.end_band _ lim).mp top).2
    rw [current j jb] at wherePos
    dsimp [j] at wherePos
    omega

end Routing

/-- Every good seed outside the already classified maximum-early
branch supplies these routing data without any extra hypothesis. -/
noncomputable def routingOfHead {b n : ℕ} (g : Equiv.Perm (Fin (n+1))) (t : Equiv.Perm (Fin b))
    (bp : 0<b) (short : b<n+1) (ends : g (Fin.last n)=0)
    (good : Good (frame b (directSum g t))) (late : ∀ i : Fin (n+1), i.val<b → g i≠Fin.last n) : Routing := by
  let q : Fin (n+1) := ⟨b,short⟩
  let r := (g q).val+1
  let k := n+1-(r+b)
  have init : ∀ i : Fin (n+1), i.val<b ↔ g q<g i ∧ (g i).val≤(g q).val+b :=
    (initial_interval g t bp short ends good).1
  have cap : r+b≤n+1 := highIntervalBound (b:=b) g q rfl (fun i hi => ((init i).mp hi).1)
  have tsize : n+1=r+b+k := by change n+1=r+b+(n+1-(r+b));omega
  have positions := high_positions g t bp short ends good
  have far : b<k := by
    rcases (show k=0 ∨ b<k from positions.2.2) with empty|ok
    · let x := g.symm (Fin.last n)
      have xx : g x=Fin.last n := g.apply_symm_apply _
      have low : x.val<b := (init x).mpr ⟨show (g q).val<(g x).val by
        rw [xx];change (g q).val<n;dsimp [r] at tsize;omega,by
        rw [xx];change n≤(g q).val+b;dsimp [r] at tsize;omega⟩
      exact False.elim (late x low xx)
    · exact ok
  refine ⟨n+1,b,r,k,atIndex g,bp,by dsimp [r];omega,far,tsize,fun _ hi => at_lim _ hi,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro j bound
    let x := g.symm ⟨j,bound⟩
    exact ⟨x.val,x.isLt,(at_fin g x).trans (congrArg Fin.val (g.apply_symm_apply _))⟩
  · intro i j hi hj same
    let x : Fin (n+1) := ⟨i,hi⟩
    let y : Fin (n+1) := ⟨j,hj⟩
    have xx := at_fin g x
    have yy := at_fin g y
    exact congrArg Fin.val (g.injective (Fin.ext (xx.symm.trans (same.trans yy))))
  · intro i j l ij jl bounds bad
    let x : Fin (n+1) := ⟨i,by omega⟩
    let y : Fin (n+1) := ⟨j,by omega⟩
    let z : Fin (n+1) := ⟨l,bounds⟩
    have xx := at_fin g x;have yy := at_fin g y;have zz := at_fin g z
    apply ((consecutive_ending_test g t).mp good).1 x y z ij jl
    change (g y).val<(g z).val ∧ (g z).val<(g x).val
    change atIndex g i=(g x).val at xx
    change atIndex g j=(g y).val at yy
    change atIndex g l=(g z).val at zz
    omega
  · intro i hi
    let x : Fin (n+1) := ⟨i,hi⟩
    have cond := init x
    have xx := at_fin g x
    change i<b ↔ (g q).val<(g x).val ∧ (g x).val≤(g q).val+b at cond
    change atIndex g i=(g x).val at xx
    dsimp [r];omega
  · change atIndex g q.val=_
    rw [at_fin];dsimp [r]
  · rw [show n+1-1=(Fin.last n).val by change n+1-1=n;omega,at_fin,ends];rfl
  · intro i small
    let x : Fin (n+1) := ⟨i,by omega⟩
    obtain ⟨j,ix,im⟩ := positions.1 x small
    have xx : atIndex g i=(g x).val := at_fin g x
    rw [xx,←ix,at_fin]
    exact ⟨j.isLt,im⟩
  · intro i lim
    let x : Fin (n+1) := ⟨i,lim⟩
    rw [show atIndex g i=(g x).val from at_fin g x]
    exact positions.2.1 x

namespace Routing
variable (c : Routing)

def a := c.r+c.b
def d := c.a+c.b

private theorem capD : c.d<c.n := by dsimp [d,a];have := c.size;have := c.kbig;omega

/-- The b smallest high values occupy the same numerical interval
of positions. No order choice is assumed inside the interval. -/
theorem lower_high_band {i : ℕ} (bound : i<c.n) :
    c.a≤ i ∧ i<c.d ↔ c.a≤c.f i ∧ c.f i<c.d := by
  have limits := c.size
  have kb := c.kbig
  have rp := c.rpos
  have bp := c.bpos
  dsimp [d,a]
  constructor
  · rintro ⟨lo,hi⟩
    obtain ⟨j,jbnd,valEq⟩ := c.onto (i-c.b) (by omega)
    have early : j<c.b := (c.low j jbnd).mpr ⟨by omega,by omega⟩
    have eq := (c.copy j (by omega)).2
    rw [show c.b+c.f j=i by omega] at eq
    omega
  · rintro ⟨lo,hi⟩
    let j := c.f i-(c.r+c.b)
    have js : j<c.b := by dsimp [j];omega
    have jc := c.copy j (by omega)
    have arith : c.r+c.b+j=c.f i := by dsimp [j];omega
    have eq : c.b+c.f j=i := c.inject _ _ jc.1 bound (jc.2.trans arith)
    have inside := (c.low j (by omega)).mp js
    omega

private theorem min_high : ∃ j,c.a≤j ∧ j<c.d ∧ c.f j=c.a := by
  have := c.capD
  have bp := c.bpos
  have ad : c.d=c.a+c.b := rfl
  obtain ⟨j,jn,low⟩ := c.onto c.a (by omega)
  have pos := (c.lower_high_band jn).mpr ⟨by omega,by omega⟩
  exact ⟨j,pos.1,pos.2,low⟩

private theorem no_small_after_high {i j : ℕ} (ij : i<j) (jd : j<c.d) (ih : c.a≤c.f i) :
    c.a≤c.f j := by
  have cap := c.capD
  by_contra! low
  have jb : j<c.a := by
    by_contra! atEnd
    exact low.not_ge ((c.lower_high_band (by omega)).mp ⟨atEnd,jd⟩).1
  have high : c.d≤c.f i := by
    by_contra! small
    have late := ((c.lower_high_band (show i<c.n by omega)).mpr ⟨ih,small⟩).1
    omega
  obtain ⟨z,za,zd,zero⟩ := c.min_high
  have ad : c.d=c.a+c.b := rfl
  have := c.bpos
  exact c.avoids i j z ij (by omega) (by omega) ⟨by omega,by omega⟩

/-- In the first d places of every nontrivial remaining head the
low values form one initial interval and the highs one final interval. -/
theorem front_boundary : ∃ B, c.b<B ∧ B≤c.a ∧
    ∀ i,i<c.d → (c.f i<c.a ↔ i<B) := by
  classical
  have cap := c.capD
  have ex : ∃ i,i<c.d ∧ c.a≤c.f i := by
    have ad : c.d=c.a+c.b := rfl
    have := c.bpos
    have ar := (c.lower_high_band (show c.a<c.n by omega)).mp ⟨le_rfl,by omega⟩
    exact ⟨c.a,by omega,ar.1⟩
  let B := Nat.find ex
  have earliest : B<c.d ∧ c.a≤c.f B := Nat.find_spec ex
  have bounds (i : ℕ) (id : i<c.d) : c.f i<c.a ↔ i<B := by
    constructor
    · intro sm
      by_contra! le
      rcases le.eq_or_lt with eq|lt
      · subst i;omega
      · exact sm.not_ge (c.no_small_after_high lt id earliest.2)
    · intro before
      by_contra! high
      exact before.not_ge (Nat.find_min' ex ⟨id,high⟩)
  have positive := c.bpos
  have rp := c.rpos
  have ad : c.d=c.a+c.b := rfl
  have ar : c.a=c.r+c.b := rfl
  have small := c.after
  have after := (bounds c.b (by omega)).mp (by omega)
  have highAt := ((c.lower_high_band (show c.a<c.n by omega)).mp ⟨le_rfl,by omega⟩).1
  exact ⟨B,after,by have := bounds c.a (by omega);omega,bounds⟩

private theorem length_of_bijection {l u L U : ℕ} (g : ℕ → ℕ)
    (inside : ∀ i,l≤ i → i<u → L≤g i ∧ g i<U)
    (unique : ∀ i j,l≤ i → i<u → l≤j → j<u → g i=g j → i=j)
    (full : ∀ y,L≤y → y<U → ∃ i,l≤ i ∧ i<u ∧ g i=y) : u-l=U-L := by
  have h : (Finset.Ico l u).card=(Finset.Ico L U).card := by
    apply Finset.card_bij (fun i _ => g i)
    · simpa only [Finset.mem_Ico, and_imp] using inside
    · intro x hx y hy eq
      exact unique x y (Finset.mem_Ico.mp hx).1 (Finset.mem_Ico.mp hx).2
        (Finset.mem_Ico.mp hy).1 (Finset.mem_Ico.mp hy).2 eq
    · intro y hy
      obtain ⟨x,lx,xu,eq⟩ := full y (Finset.mem_Ico.mp hy).1 (Finset.mem_Ico.mp hy).2
      exact ⟨x,Finset.mem_Ico.mpr ⟨lx,xu⟩,eq⟩
  simpa only [Nat.card_Ico] using h

private theorem wide_boundary {B : ℕ} (Bbound : B≤c.a)
    (front : ∀ i,i<c.d → (c.f i<c.a ↔ i<B)) (crosses : c.d≤c.k) : c.d=2*B := by
  have cap := c.capD
  have bp := c.bpos
  have rp := c.rpos
  have kb := c.kbig
  have size := c.size
  have ar : c.a=c.r+c.b := rfl
  have dr : c.d=c.a+c.b := rfl
  have low := (c.low 0 (by omega)).mp bp
  have high := c.copy 0 (by omega)
  have third := c.copy (c.b+c.f 0) (by omega)
  have dn : c.b+c.f (c.b+c.f 0)=c.d := by omega
  rw [dn] at third
  have outer (i : ℕ) (id : i<c.d) : c.f i<c.a+c.d := by
    by_contra! bad
    have ia : i<c.a := by
      by_contra! lo
      have := ((c.lower_high_band (by omega)).mp ⟨lo,id⟩).2
      omega
    obtain ⟨v,first,last,atMin⟩ := c.min_high
    exact c.avoids i v c.d (by omega) last cap ⟨by omega,by omega⟩
  have len := @length_of_bijection 0 B B c.d (fun i => c.b+c.f i) (by
    intro i _ lt
    have sm := (front i (by omega)).mpr lt
    have eq := c.copy i (by omega)
    have bound : c.b+c.f i<c.d := by omega
    have := front (c.b+c.f i) bound
    omega) (by
    intro i j _ hi _ hj same
    exact c.inject i j (by omega) (by omega) (by omega)) (by
    intro y lo hi
    have large : c.a≤c.f y := by have := front y hi;omega
    have limit := outer y hi
    let j := c.f y-c.a
    have jb : j<c.d := by dsimp [j];omega
    have eq := c.copy j (by omega)
    have arith : c.r+c.b+j=c.f y := by dsimp [j];omega
    have im : c.b+c.f j=y := c.inject _ _ eq.1 (by omega) (eq.2.trans arith)
    have before := (front j jb).mp (by omega)
    exact ⟨j,by omega,before,im⟩)
  omega

private theorem band_intersection :
    min c.d (c.k+c.b)-max c.a c.k=c.d-(c.n-c.b) := by
  have cap := c.capD
  have kb := c.kbig
  have sz := c.size
  have ar : c.a=c.r+c.b := rfl
  have dr : c.d=c.a+c.b := rfl
  apply length_of_bijection c.f
  · intro i l u
    have bnd : i<c.n := by omega
    have one := (c.lower_high_band bnd).mp (by omega)
    have two := (c.end_band i bnd).mpr (by omega)
    omega
  · intro i j _ hi _ hj same
    exact c.inject _ _ (by omega) (by omega) same
  · intro y l u
    obtain ⟨i,il,eq⟩ := c.onto y (by omega)
    have one := (c.lower_high_band il).mpr (by omega)
    have two := (c.end_band i il).mp (by omega)
    exact ⟨i,by omega,by omega,eq⟩

private theorem early_max {B : ℕ} (front : ∀ i,i<c.d → (c.f i<c.a ↔ i<B))
    (short : c.k<c.d) :
    c.k<c.a ∧ c.k≤B ∧ c.d-B=c.k := by
  have cap := c.capD
  have kb := c.kbig
  have sz := c.size
  have bp := c.bpos
  have rp := c.rpos
  have ar : c.a=c.r+c.b := rfl
  have dr : c.d=c.a+c.b := rfl
  have intersect := c.band_intersection
  have ka : c.k<c.a := by omega
  obtain ⟨m,mn,maximum⟩ := c.onto (c.n-1) (by omega)
  have mt := (c.end_band m mn).mp (by omega)
  have ma : m<c.a := by
    by_contra! later
    have fh := (c.lower_high_band mn).mp ⟨later,by omega⟩
    omega
  obtain ⟨v,va,vd,minval⟩ := c.min_high
  have highWithin (i : ℕ) (bound : i<c.n) (val : c.a≤c.f i) : i<c.d := by
    by_contra! late
    have boundval := c.bounded i bound
    have ind1 : i≠v := by omega
    have ind2 : i≠m := by omega
    have ne1 : c.f i≠c.f v := fun h => ind1 (c.inject _ _ bound (by omega) h)
    have ne2 : c.f i≠c.f m := fun h => ind2 (c.inject _ _ bound mn h)
    exact c.avoids m v i (by omega) (by omega) bound ⟨by omega,by omega⟩
  have allLow (i : ℕ) (ik : i<c.k) : i<B := by
    have eq := c.copy i ik
    have yd := highWithin _ eq.1 (by omega)
    exact (front i (by omega)).mp (by omega)
  have len := @length_of_bijection B c.d c.a c.n c.f (by
    intro i lo hi
    have := front i hi
    exact ⟨by omega,c.bounded i (by omega)⟩) (by
    intro i j _ hi _ hj eq
    exact c.inject _ _ (by omega) (by omega) eq) (by
    intro y lo hi
    obtain ⟨i,il,eq⟩ := c.onto y hi
    have id := highWithin i il (by omega)
    have := front i id
    exact ⟨i,by omega,id,eq⟩)
  exact ⟨ka,by by_contra! h;have := allLow B h;omega,by omega⟩

private theorem low_rank {B : ℕ} (Bbound : B≤c.a)
    (front : ∀ i,i<c.d → (c.f i<c.a ↔ i<B)) {i : ℕ} (start : c.b≤ i) (stop : i<B) :
    c.f i=c.a-1-i := by
  have cap := c.capD
  have bp := c.bpos
  have ar : c.a=c.r+c.b := rfl
  have dr : c.d=c.a+c.b := rfl
  have initial := (c.low 0 (by omega)).mp bp
  have upper (j : ℕ) (bj : c.b≤j) (jb : j<B) : c.f j<c.r := by
    have := (front j (by omega)).mpr jb
    have := c.low j (by omega)
    omega
  have ilow := upper i start stop
  have len := @length_of_bijection c.b (i+1) (c.f i) c.r c.f (by
    intro j bj ji
    have jlow := upper j bj (by omega)
    refine ⟨?_,jlow⟩
    by_contra! bad
    have ne : j≠i := fun h => by subst j;omega
    exact c.avoids 0 j i (by omega) (by omega) (by omega) ⟨bad,by omega⟩) (by
    intro j l _ hj _ hl eq
    exact c.inject j l (by omega) (by omega) eq) (by
    intro y lo hi
    obtain ⟨j,jn,eq⟩ := c.onto y (by omega)
    have bj : c.b≤j := by have := c.low j jn;omega
    refine ⟨j,bj,?_,eq⟩
    by_contra! bad
    have ne : c.f i≠c.f j := fun h => by have := c.inject i j (by omega) jn h;omega
    exact c.avoids 0 i j (by omega) (by omega) jn ⟨by omega,by omega⟩)
  omega

private theorem boundary_midpoint {B : ℕ} (Bbound : B≤c.a)
    (front : ∀ i,i<c.d → (c.f i<c.a ↔ i<B)) :
    c.d=2*B ∧ B≤c.k := by
  have cap := c.capD
  have kb := c.kbig
  have sz := c.size
  have bp := c.bpos
  have rp := c.rpos
  have ar : c.a=c.r+c.b := rfl
  have dr : c.d=c.a+c.b := rfl
  by_cases long : c.d≤c.k
  · exact ⟨c.wide_boundary Bbound front long,by omega⟩
  · have ⟨ka,kB,sizes⟩ := c.early_max front (by omega)
    by_cases overlap : c.k<2*c.b
    · have := c.band_intersection
      omega
    · let j := c.k-c.b
      have bj : c.b≤j := by dsimp [j];omega
      have jbnd : j<c.k := by dsimp [j];omega
      have rank := c.low_rank Bbound front bj (by omega)
      have eq := c.copy j jbnd
      have jeq : j=c.k-c.b := rfl
      have tail := (c.end_band _ eq.1).mp (by omega)
      omega

/-- The first block reverses an entire interval. The high value at B,
which precedes the lowest b high values, forces their order. -/
private theorem first_reversed {B : ℕ} (width : c.b<B) (Bbound : B≤c.a)
    (front : ∀ i,i<c.d → (c.f i<c.a ↔ i<B)) (midpoint : c.d=2*B) :
    c.ReversedBlock B 0 := by
  have cap := c.capD
  have kb := c.kbig
  have bp := c.bpos
  have ar : c.a=c.r+c.b := rfl
  have dr : c.d=c.a+c.b := rfl
  have strict : B<c.a := by omega
  have firstHigh : c.d≤c.f B := by
    have iff1 := front B (by omega)
    have iff2 := c.lower_high_band (show B<c.n by omega)
    omega
  have descend {i j : ℕ} (ij : i<j) (jb : j<c.b) : c.f j<c.f i := by
    have si := (c.low i (by omega)).mp (show i<c.b by omega)
    have sj := (c.low j (by omega)).mp jb
    have pi := c.copy i (by omega)
    have pj := c.copy j (by omega)
    by_contra! opposite
    have ne : c.f i≠c.f j := fun h => by have := c.inject i j (by omega) (by omega) h;omega
    exact c.avoids B (c.b+c.f i) (c.b+c.f j) (by omega) (by omega) pj.1 ⟨by omega,by omega⟩
  intro i ib
  simp only [Nat.zero_mul,Nat.zero_add,Nat.add_zero]
  by_cases early : i<c.b
  · have fi := (c.low i (by omega)).mp early
    have sizes := @length_of_bijection 0 (i+1) (c.f i) c.a c.f (by
      intro j _ ji
      have fj := (c.low j (by omega)).mp (show j<c.b by omega)
      rcases (show j≤ i by omega).eq_or_lt with eq|lt
      · subst j;omega
      · have := descend lt early;omega) (by
      intro x y _ bx _ byy eq
      exact c.inject x y (by omega) (by omega) eq) (by
      intro y lo hi
      obtain ⟨x,xn,valu⟩ := c.onto y (by omega)
      have xb := (c.low x xn).mpr (by omega)
      refine ⟨x,Nat.zero_le _,?_,valu⟩
      by_contra! bad
      have := descend (show i<x by omega) xb
      omega)
    omega
  · have := c.low_rank Bbound front (by omega : c.b≤ i) ib
    omega

/-- Every remaining long head has complete equal-length descending blocks.
The block width and its divisibility are conclusions from square avoidance. -/
theorem complete_blocks :
    ∃ B, c.b<B ∧ c.d=2*B ∧ B ∣ c.k ∧
      ∀ i,i*B≤c.k → c.ReversedBlock B i := by
  obtain ⟨B,bb,ba,front⟩ := c.front_boundary
  obtain ⟨mid,bk⟩ := c.boundary_midpoint ba front
  have first := c.first_reversed bb ba front mid
  have shape : c.r+c.b=B+(B-c.b) := by
    change c.r+c.b+c.b=2*B at mid
    omega
  exact ⟨B,bb,mid,c.no_partial_block bb shape first,c.propagate bb shape first⟩

/-- The trailing low values occupy one decreasing interval as well. -/
theorem exact_block_profile : ∃ B m, c.b<B ∧ 0<m ∧
    c.k=m*B ∧ c.n=(m+1)*B+(B-c.b) ∧
    (∀ l,l≤m → c.ReversedBlock B l) ∧
    ∀ i,(m+1)*B≤ i → i<c.n → c.f i=c.n-1-i := by
  obtain ⟨B,width,mid,⟨m,mult⟩,blocks⟩ := c.complete_blocks
  have ksize : c.k=m*B := by simpa only [Nat.mul_comm] using mult
  have bp := c.bpos
  have kb := c.kbig
  have sz := c.size
  have ar : c.a=c.r+c.b := rfl
  have dr : c.d=c.a+c.b := rfl
  have mp : 0<m := by
    by_contra! zero
    have mz : m=0 := by omega
    rw [mz,Nat.zero_mul] at ksize
    omega
  have step : (m+1)*B=m*B+B := Nat.succ_mul _ _
  have nsize : c.n=(m+1)*B+(B-c.b) := by omega
  have all (l : ℕ) (lm : l≤m) : c.ReversedBlock B l :=
    blocks l (ksize ▸ Nat.mul_le_mul_right B lm)
  have positive : 0<B := by omega
  have largest := all m le_rfl 0 positive
  simp only [Nat.add_zero,Nat.sub_zero] at largest
  have lower (i : ℕ) (ib : i<(m+1)*B) : B-c.b≤c.f i := by
    let l := i/B
    let j := i%B
    have lens : l*B+j=i := by
      dsimp [l,j];rw [Nat.mul_comm,Nat.add_comm,Nat.mod_add_div]
    have bound : l<m+1 := (Nat.div_lt_iff_lt_mul positive).mpr ib
    have val := all l (by omega) j (Nat.mod_lt _ positive)
    rw [lens] at val
    omega
  have upper (i : ℕ) (start : (m+1)*B≤ i) (ib : i<c.n) : c.f i<B-c.b := by
    by_contra! high
    have fi := c.bounded i ib
    let l := (c.f i-(B-c.b))/B
    let p := (c.f i-(B-c.b))%B
    have lens : l*B+p=c.f i-(B-c.b) := by
      dsimp [l,p];rw [Nat.mul_comm,Nat.add_comm,Nat.mod_add_div]
    have bound : l<m+1 := (Nat.div_lt_iff_lt_mul positive).mpr (by omega)
    have pend : p<B := Nat.mod_lt _ positive
    have val := all l (by omega) (B-1-p) (by omega)
    have limit := Nat.mul_le_mul_right B (show l≤m by omega)
    have pos : l*B+(B-1-p)=i := c.inject _ i (by omega) ib (by omega)
    omega
  refine ⟨B,m,width,mp,ksize,nsize,all,?_⟩
  intro i start ib
  have fi := upper i start ib
  have decreasing (x y : ℕ) (lo : (m+1)*B≤x) (xy : x<y) (yn : y<c.n) : c.f y<c.f x := by
    have bound := upper y (by omega) yn
    have ne : c.f x≠c.f y := fun h => by have := c.inject x y (by omega) yn h;omega
    by_contra! rises
    exact c.avoids (m*B) x y (by omega) xy yn ⟨by omega,by omega⟩
  have sizes := @length_of_bijection i c.n 0 (c.f i+1) c.f (by
    intro j ij jn
    rcases ij.eq_or_lt with eq|lt
    · subst j;omega
    · have := decreasing i j start lt jn;omega) (by
    intro j l _ jn _ ln eq
    exact c.inject j l jn ln eq) (by
    intro y _ yl
    obtain ⟨j,jn,eq⟩ := c.onto y (by omega)
    have after : (m+1)*B≤j := by by_contra! early;have := lower j early;omega
    refine ⟨j,?_,jn,eq⟩
    by_contra! before
    have := decreasing j i after before ib
    omega)
  omega

end Routing

/-- The full late-maximum branch on an actual good seed: all blocks of
the first component, its final low interval, and the entire terminal
permutation are forced by three positive integer parameters. -/
theorem classify_maximum_late {b n : ℕ} (g : Equiv.Perm (Fin (n+1))) (t : Equiv.Perm (Fin b))
    (bp : 0<b) (short : b<n+1) (ends : g (Fin.last n)=0)
    (good : Good (frame b (directSum g t))) (late : ∀ i : Fin (n+1), i.val<b → g i≠Fin.last n) :
    ∃ s m, 0<s ∧ 0<m ∧ n+1=(m+1)*(b+s)+s ∧ t=Fin.revPerm ∧
      ∀ i,i<n+1 → atIndex g i=atIndex (EqualBlocks.head b s m) i := by
  let c := routingOfHead g t bp short ends good late
  have cn : c.n=n+1 := rfl
  have cb : c.b=b := rfl
  have cf (i : ℕ) : c.f i=atIndex g i := rfl
  have cr : c.r=(g ⟨b,short⟩).val+1 := rfl
  obtain ⟨B,m,bb,mp,mult,sz,blocks,finish⟩ := c.exact_block_profile
  let s := B-b
  have spos : 0<s := by dsimp [s];omega
  have Bs : B=b+s := by dsimp [s];omega
  have base : B-c.b=s := by rw [cb]
  have csz := c.size
  have Bp : 0<B := by omega
  have step : (m+1)*B=m*B+B := Nat.succ_mul _ _
  have length : n+1=(m+1)*(b+s)+s := by rw [←Bs,←base,←cn];exact sz
  refine ⟨s,m,spos,mp,length,?_,?_⟩
  · ext i
    let j := b-1-i.val
    have ib := i.isLt
    have jb : j<b := by dsimp [j];omega
    let x : Fin (n+1) := ⟨m*B+j,by omega⟩
    have atX := blocks m le_rfl j (by omega)
    have xval : x.val=m*B+j := rfl
    have fx : (g x).val=c.f (m*B+j) := (at_fin g x).symm
    have jval : j=b-1-i.val := rfl
    have ix : offset b (g x)=i.natAdd (n+1) := by
      apply Fin.ext
      change b+(g x).val=n+1+i.val
      omega
    have lim : (g ⟨b,short⟩).val+1+b+x.val<n+1+b := by omega
    have eq := high_equation g t bp short ends good x lim
    rw [ix,directSum_right] at eq
    change n+1+(t i).val=(g ⟨b,short⟩).val+1+b+x.val at eq
    change (t i).val=b-(i.val+1)
    omega
  · intro i lim
    by_cases small : i<(m+1)*B
    · let l := i/B
      let j := i%B
      have lj : l*B+j=i := by dsimp [l,j];rw [Nat.mul_comm,Nat.add_comm,Nat.mod_add_div]
      have lb : l<m+1 := (Nat.div_lt_iff_lt_mul Bp).mpr small
      have jb : j<B := Nat.mod_lt _ Bp
      have actual := blocks l (by omega) j jb
      rw [lj,base,cf] at actual
      have sample := EqualBlocks.within (b:=b) (s:=s) (c:=m) (j:=j) lb (by omega)
      rw [Bs] at lj actual
      rw [lj] at sample
      omega
    · have actual := finish i (by omega) (by omega)
      rw [cf,cn] at actual
      have sample := EqualBlocks.below (b:=b) (s:=s) (c:=m) (i:=i) (by rw [←Bs];omega) (by omega)
      omega

end LongHead

namespace EqualBlocks
open Middle Continuation LongHead

structure Family (b n extra : ℕ) where
  alpha : Equiv.Perm (Fin (n+1))
  sigma : Equiv.Perm (Fin b)
  ends : alpha (Fin.last n)=0
  late : ∀ i : Fin (n+1), i.val<b → alpha i≠Fin.last n
  body : Completion b (n+1) (n+1+extra) (atIndex (directSum alpha sigma))

def Parameters (b h : ℕ) := {p : ℕ×ℕ // 0<p.1 ∧ 0<p.2 ∧ h=(p.2+1)*(b+p.1)+p.1}

private def deck {b n : ℕ} (p : Parameters b (n+1)) : Equiv.Perm (Fin (n+1)) :=
  castDeck p.property.2.2.symm (head b p.val.1 p.val.2)

private theorem deck_read {b n : ℕ} (p : Parameters b (n+1)) (i : ℕ) :
    atIndex (deck p) i=atIndex (head b p.val.1 p.val.2) i :=
  read_cast _ _ _

private theorem frame_seed_cast {b m n : ℕ} (eq : m=n) (p : Equiv.Perm (Fin m)) (t : Equiv.Perm (Fin b)) :
    Good (frame b (directSum (castDeck eq p) t)) ↔ Good (frame b (directSum p t)) := by
  cases eq
  rfl

private theorem deck_valid {b n : ℕ} (bp : 0<b) (p : Parameters b (n+1)) :
    Good (frame b (directSum (deck p) (Fin.revPerm : Equiv.Perm (Fin b)))) :=
  (frame_seed_cast _ _ _).mpr (seed_good bp)

private theorem deck_properties {b n : ℕ} (bp : 0<b) (p : Parameters b (n+1)) :
    deck p (Fin.last n)=0 ∧ ∀ i : Fin (n+1),i.val<b → deck p i≠Fin.last n := by
  obtain ⟨sp,mp,size⟩ := p.property
  let s := p.val.1
  let m := p.val.2
  change n+1=(m+1)*(b+s)+s at size
  have two : (1+1)*(b+s)≤(m+1)*(b+s) := Nat.mul_le_mul_right _ (by omega)
  constructor
  · apply Fin.ext
    have one := (at_fin (deck p) (Fin.last n)).symm.trans (deck_read p n)
    have bottom := below (b:=b) (s:=s) (c:=m) (i:=n) (by omega) (by omega)
    change (deck p (Fin.last n)).val=0
    change (deck p (Fin.last n)).val=atIndex (head b s m) n at one
    omega
  · intro i small eq
    have one := (at_fin (deck p) i).symm.trans (deck_read p i.val)
    have sample := within (b:=b) (s:=s) (c:=m) (d:=0) (j:=i.val) (by omega) (by omega)
    simp only [Nat.zero_mul,Nat.zero_add,Nat.add_zero] at sample
    change (deck p i).val=atIndex (head b s m) i.val at one
    have im : (deck p i).val=n := congrArg Fin.val eq
    change 2*(b+s)≤(m+1)*(b+s) at two
    omega

private theorem deck_injective {b n : ℕ} (bp : 0<b) : Function.Injective (@deck b n) := by
  rintro ⟨⟨s,m⟩,sp,mp,sz⟩ ⟨⟨t,l⟩,tp,lp,lz⟩ eq
  have onZero := congrArg (fun p : Equiv.Perm (Fin (n+1)) => atIndex p 0) eq
  simp only [deck,read_cast] at onZero
  have a := within (b:=b) (s:=s) (c:=m) (d:=0) (j:=0) (by omega) (by omega)
  have b' := within (b:=b) (s:=t) (c:=l) (d:=0) (j:=0) (by omega) (by omega)
  simp only [Nat.zero_mul,Nat.add_zero,Nat.sub_zero] at a b'
  change atIndex (head b s m) 0=atIndex (head b t l) 0 at onZero
  have st : s=t := by omega
  subst t
  change n+1=(m+1)*(b+s)+s at sz
  change n+1=(l+1)*(b+s)+s at lz
  have ml : m+1=l+1 := Nat.eq_of_mul_eq_mul_right (by omega : 0<b+s) (by omega)
  have equal : m=l := by omega
  subst l
  rfl

private theorem deck_of_late {b n extra : ℕ} (bp : 0<b) (short : b<n+1) (x : Family b n extra) :
    ∃ p : Parameters b (n+1), deck p=x.alpha ∧ x.sigma=Fin.revPerm := by
  obtain ⟨s,m,sp,mp,sz,tv,inputs⟩ := classify_maximum_late x.alpha x.sigma bp short x.ends
    (truncate x.alpha x.sigma x.body) x.late
  let p : Parameters b (n+1) := ⟨⟨s,m⟩,sp,mp,sz⟩
  refine ⟨p,?_,tv⟩
  ext i
  have eq := (at_fin (deck p) i).symm.trans (deck_read p i.val)
  exact eq.trans ((inputs i.val i.isLt).symm.trans (at_fin _ _))

/-- Each positive equal-block parameter pair gives one actual completion
at the prescribed size, and each such completion determines the pair. -/
theorem family_count {b n : ℕ} (bp : 0<b) (short : b<n+1) (extra : ℕ) :
    Nat.card (Family b n extra)=Nat.card (Parameters b (n+1)) := by
  classical
  let code (x : Family b n extra) : Parameters b (n+1) := Classical.choose (deck_of_late bp short x)
  have spec (x : Family b n extra) : deck (code x)=x.alpha ∧ x.sigma=Fin.revPerm :=
    Classical.choose_spec (deck_of_late bp short x)
  have bij : Function.Bijective code := by
    constructor
    · rintro ⟨a,t,en,l,c⟩ ⟨a',t',en',l',c'⟩ eq
      obtain ⟨head,tail⟩ := spec ⟨a,t,en,l,c⟩
      obtain ⟨head',tail'⟩ := spec ⟨a',t',en',l',c'⟩
      have ae : a=a' := head.symm.trans ((congrArg deck eq).trans head')
      have te : t=t' := tail.trans tail'.symm
      subst a'
      subst t'
      have ce := (unique_completion short.le).allEq c c'
      subst c'
      rfl
    · intro p
      have prop := deck_properties bp p
      have one := exactly_one_at_every_length (deck p) Fin.revPerm bp short.le
        (rev_layer b) (deck_valid bp p) extra
      obtain ⟨c⟩ : Nonempty (Completion b (n+1) (n+1+extra) (atIndex (directSum (deck p) (Fin.revPerm : Equiv.Perm (Fin b))))) := by
        by_contra! empty
        let _ : IsEmpty (Completion b (n+1) (n+1+extra) (atIndex (directSum (deck p) (Fin.revPerm : Equiv.Perm (Fin b))))) := empty
        rw [Nat.card_of_isEmpty] at one
        contradiction
      let x : Family b n extra := ⟨deck p,Fin.revPerm,prop.1,prop.2,c⟩
      exact ⟨x,deck_injective bp (spec x).1⟩
  exact Nat.card_congr (Equiv.ofBijective code bij)


private theorem parameter_width {b h : ℕ} (p : Parameters b h) :
    b+p.val.1 ∈ widths b h := by
  obtain ⟨sp,mp,size⟩ := p.property
  let B := b+p.val.1
  have fact : h+b=(p.val.2+2)*B := by
    have step : (p.val.2+2)*B=(p.val.2+1)*B+B := Nat.succ_mul _ _
    change h=(p.val.2+1)*B+p.val.1 at size
    have base : B=b+p.val.1 := rfl
    omega
  have lo := Nat.mul_le_mul_right B (show 3≤p.val.2+2 by omega)
  change B ∈ widths b h
  simp only [widths,Finset.mem_filter,Finset.mem_Ioc]
  refine ⟨⟨by dsimp [B];omega,by omega⟩,by omega,?_⟩
  exact ⟨p.val.2+2,fact.trans (Nat.mul_comm _ _)⟩

/-- At any fixed extension length the second longer-head contribution
is the number of divisors B of h+b with b<B and 3B≤h+b. -/
theorem divisor_count {b n : ℕ} (bp : 0<b) (short : b<n+1) (extra : ℕ) :
    Nat.card (Family b n extra)=(widths b (n+1)).card := by
  rw [family_count bp short]
  let h := n+1
  let f (p : Parameters b h) : ↥(widths b h) := ⟨b+p.val.1,parameter_width p⟩
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨⟨s,m⟩,sp,mp,size⟩ ⟨⟨t,l⟩,tp,lp,sz⟩ eq
      have same := congrArg Subtype.val eq
      change b+s=b+t at same
      have st : s=t := by omega
      subst t
      change h=(m+1)*(b+s)+s at size
      change h=(l+1)*(b+s)+s at sz
      have equal : m+1=l+1 := Nat.eq_of_mul_eq_mul_right (by omega : 0<b+s) (by omega)
      have eq2 : m=l := by omega
      subst l
      rfl
    · rintro ⟨B,valid⟩
      obtain ⟨⟨lo,_⟩,big,⟨k,fact⟩⟩ : (b<B ∧ B≤h+b) ∧ 3*B≤h+b ∧ B ∣ h+b := by
        simpa only [widths,Finset.mem_filter,Finset.mem_Ioc] using valid
      have large : 3≤k := by
        by_contra! bad
        have u := Nat.mul_le_mul_left B (show k≤2 by omega)
        omega
      let s := B-b
      let m := k-2
      have widen : b+s=B := by dsimp [s];omega
      have quot : k=(m+1)+1 := by dsimp [m];omega
      have product : (m+1)*B+B=h+b := by
        calc
          _ = ((m+1)+1)*B := (Nat.succ_mul _ _).symm
          _ = k*B := by rw [←quot]
          _ = h+b := (Nat.mul_comm _ _).trans fact.symm
      have size : h=(m+1)*(b+s)+s := by rw [widen];dsimp [s];omega
      refine ⟨⟨⟨s,m⟩,by dsimp [s];omega,by dsimp [m];omega,size⟩,Subtype.ext widen⟩
  simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using Nat.card_congr (Equiv.ofBijective f bij)

end EqualBlocks
namespace EqualBlocks
open PowerSeries Periodic

private noncomputable abbrev x : PowerSeries ℤ := X

private noncomputable def widthSeeds (B : ℕ) : PowerSeries ℤ :=
  (∑ j ∈ Finset.range (B-1), x^(2*(j+1)))*(x^(3*B)*progression B 1)

private theorem finite_shifts (m : ℕ) :
    (1-x^2)*(∑ j ∈ Finset.range m, x^(2*(j+1)))=x^2-x^(2*(m+1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ,mul_add,ih,show 2*(m+1+1)=2*(m+1)+2 by omega,pow_add]
    ring

private theorem by_width {B : ℕ} (pos : 0<B) :
    (1-x^2)*widthSeeds B =
      (1-x^2)*(x^B+x^(2*B)-(progression B 1-1))+x^(3*B)+x^(4*B) := by
  have shift := finite_shifts (B-1)
  rw [show B-1+1=B by omega] at shift
  have geom : (1-x^B)*progression B 1=1 := by simpa using progression_identity pos (1 : ℤ)
  rw [widthSeeds,←mul_assoc,shift]
  simp only [Nat.mul_comm _ B,pow_mul]
  linear_combination (x^2*((x^B)^2+x^B+1)-((x^B)^4+(x^B)^3+(x^B)^2+x^B+1)) * (-geom)

/-- Finite coefficientwise sum over positive widths. A width B first
contributes at degree B or higher in all uses below. -/
private noncomputable def assemble (A : ℕ → PowerSeries ℤ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => ∑ j ∈ Finset.range n, coeff n (A (j+1))

private theorem assemble_add (A B : ℕ → PowerSeries ℤ) :
    assemble (fun j => A j+B j)=assemble A+assemble B := by
  ext n
  simp [assemble,Finset.sum_add_distrib]

private theorem assemble_sub (A B : ℕ → PowerSeries ℤ) :
    assemble (fun j => A j-B j)=assemble A-assemble B := by
  ext n
  simp [assemble,Finset.sum_sub_distrib]

private theorem assemble_shift (A : ℕ → PowerSeries ℤ)
    (order : ∀ B n,n<B → coeff n (A B)=0) (e : ℕ) :
    assemble (fun j => x^e*A j)=x^e*assemble A := by
  ext n
  simp only [assemble,coeff_mk,coeff_X_pow_mul']
  by_cases en : e≤n
  · simp only [en,if_true]
    symm
    apply Finset.sum_subset (Finset.range_mono (show n-e≤n by omega))
    intro j _ miss
    apply order
    simp only [Finset.mem_range] at miss
    omega
  · simp [en]

private theorem assemble_difference (A : ℕ → PowerSeries ℤ)
    (order : ∀ B n,n<B → coeff n (A B)=0) :
    assemble (fun B => (1-x^2)*A B)=(1-x^2)*assemble A := by
  simp only [sub_mul,one_mul]
  rw [assemble_sub,assemble_shift A order]

private theorem width_order (B n : ℕ) (small : n<B) : coeff n (widthSeeds B)=0 := by
  unfold widthSeeds
  rw [mul_left_comm,coeff_X_pow_mul']
  simp [show ¬3*B≤n by omega]

private noncomputable def rangePiece (B : ℕ) : PowerSeries ℤ := x^B+x^(2*B)-(progression B 1-1)

private theorem rangePiece_order (B n : ℕ) (small : n<B) : coeff n (rangePiece B)=0 := by
  by_cases zero : n=0
  · subst n
    simp [rangePiece,progression,show B≠0 by omega,show 2*B≠0 by omega]
  · have nd : ¬B ∣ n := fun h => small.not_ge (Nat.le_of_dvd (by omega) h)
    simp [rangePiece,progression,coeff_X_pow,show n≠B by omega,show n≠2*B by omega,nd,zero]

noncomputable def lambert : PowerSeries ℤ := assemble (fun B => progression B 1-1)

noncomputable def multiples (j : ℕ) : PowerSeries ℤ := assemble (fun B => x^(j*B))

private theorem sum_pieces : assemble rangePiece=multiples 1+multiples 2-lambert := by
  change assemble (fun B => x^B+x^(2*B)-(progression B 1-1))=_
  simp only [multiples,one_mul,lambert,assemble_sub,assemble_add]

noncomputable def seedSeries : PowerSeries ℤ := assemble widthSeeds

theorem seed_lambert_identity :
    (1-x^2)*seedSeries=(1-x^2)*(multiples 1+multiples 2-lambert)+multiples 3+multiples 4 := by
  rw [seedSeries,←assemble_difference widthSeeds width_order,←sum_pieces,
    ←assemble_difference rangePiece rangePiece_order,multiples,multiples,←assemble_add,←assemble_add]
  apply PowerSeries.ext
  intro n
  simp only [assemble,coeff_mk]
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg (coeff n) (by_width (Nat.succ_pos j))

theorem multiples_rational {j : ℕ} (jp : 0<j) : (1-x^j)*multiples j=x^j := by
  have evaluate : multiples j=x^j*progression j 1 := by
    apply PowerSeries.ext
    intro n
    simp only [multiples,assemble,coeff_mk,coeff_X_pow_mul',progression,one_pow,coeff_X_pow]
    by_cases yes : j∣n
    · obtain ⟨k,rfl⟩ := yes
      by_cases zero : k=0
      · subst k;simp [jp.not_ge]
      have kp : 0<k := by omega
      have pos : j≤j*k := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left j (show 1≤k by omega)
      have sub : j*k-j=j*(k-1) := by rw [Nat.mul_sub,Nat.mul_one]
      simp only [pos,if_true,sub,dvd_mul_right]
      rw [Finset.sum_eq_single (k-1)]
      · simp [show k-1+1=k by omega]
      · intro z _ ne
        have bad : j*(z+1)≠j*k := fun eq => ne (by have := Nat.eq_of_mul_eq_mul_left jp eq;omega)
        simp [Ne.symm bad]
      · intro miss
        have positive : k≤j*k := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right k (show 1≤j by omega)
        exact False.elim (miss (Finset.mem_range.mpr (by omega)))
    · have non (z : ℕ) : n≠j*(z+1) := fun eq => yes ⟨_,eq⟩
      simp only [non,if_false,Finset.sum_const_zero]
      split_ifs with cut divides
      · exfalso
        apply yes
        have diff : j ∣ n-j := divides
        simpa only [Nat.sub_add_cancel cut] using dvd_add diff (dvd_refl j)
      all_goals rfl
  rw [evaluate,mul_left_comm]
  have geom : (1-x^j)*progression j 1=1 := by simpa using progression_identity jp (1 : ℤ)
  rw [geom,mul_one]

private theorem kernel_coeff (B n : ℕ) : coeff n (widthSeeds B)=
    ∑ j ∈ Finset.range (B-1),
      if 2*(j+1)+3*B≤n ∧ B∣n-(2*(j+1)+3*B) then (1:ℤ) else 0 := by
  simp only [widthSeeds,Finset.sum_mul,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [←mul_assoc,←pow_add,coeff_X_pow_mul']
  by_cases h : 2*(j+1)+3*B≤n
  · simp [h,progression]
  · simp [h]

open Continuation Middle

private noncomputable def atParameters (b s m extra : ℕ) : ℕ :=
  let h := (m+1)*(b+s)+s
  Nat.card (Completion b h (h+extra) (atIndex (directSum (head b s m) (Fin.revPerm : Equiv.Perm (Fin b)))))

private theorem atParameters_one {b s m : ℕ} (bp : 0<b) (extra : ℕ) :
    atParameters b s m extra=1 := by
  have full := Nat.mul_le_mul_right (b+s) (show 1≤m+1 by omega)
  rw [Nat.one_mul] at full
  exact exactly_one_at_every_length _ _ bp (by omega) (rev_layer b) (seed_good bp) extra

/-- Actual permutation-completion counts. The antidiagonal chooses the
seed's deck size and the number of extra sites. Each allowed pair B,b
has the unique block count fixed by its length. -/
noncomputable def familySeries : PowerSeries ℤ := PowerSeries.mk fun N =>
  ∑ z ∈ Finset.antidiagonal N, ∑ d ∈ Finset.range z.1,
    let B := d+1
    ∑ j ∈ Finset.range (B-1),
      let b := j+1
      let start := 2*b+3*B
      if start≤z.1 ∧ B∣z.1-start then
        (atParameters b (B-b) (1+(z.1-start)/B) z.2 : ℤ)
      else 0

private theorem family_product : familySeries=seedSeries*progression 1 1 := by
  apply PowerSeries.ext
  intro N
  rw [familySeries,coeff_mk,coeff_mul]
  apply Finset.sum_congr rfl
  intro z _
  simp only [progression,coeff_mk,one_dvd,if_true,one_pow,mul_one,seedSeries,assemble]
  apply Finset.sum_congr rfl
  intro d _
  rw [kernel_coeff]
  apply Finset.sum_congr rfl
  intro j _
  simp only [atParameters_one (Nat.succ_pos j),Nat.cast_one]

/-- The last two terms in the manuscript's indecomposable series,
with the factors 1−x and 1−x² cleared. -/
theorem family_generating_function :
    (1-x)*(1-x^2)*familySeries =
      (1-x^2)*(multiples 1+multiples 2-lambert)+multiples 3+multiples 4 := by
  rw [family_product,←seed_lambert_identity]
  have geom : (1-x)*progression 1 1=1 := by simpa using progression_identity (d:=1) (by decide) (1 : ℤ)
  calc
    _ = ((1-x)*progression 1 1)*((1-x^2)*seedSeries) := by ring
    _ = _ := by rw [geom,one_mul]

end EqualBlocks

namespace PartitionByMinimum
open Middle Continuation LongHead
variable {n : ℕ}

/-- Restriction to an invariant interval, translated back to zero. -/
private def slice (p : Equiv.Perm (Fin n)) (a l : ℕ) (cap : a+l≤n)
    (invar : ∀ i : Fin n,(a≤(p i).val ∧ (p i).val<a+l) ↔ (a≤ i.val ∧ i.val<a+l)) :
    Equiv.Perm (Fin l) where
  toFun i :=
    let j : Fin n := ⟨a+i.val,by have := i.isLt;omega⟩
    ⟨(p j).val-a,by
      have hit := (invar j).mpr ⟨by change a≤a+i.val;omega,by change a+i.val<a+l;have := i.isLt;omega⟩
      omega⟩
  invFun i :=
    let j : Fin n := ⟨a+i.val,by have := i.isLt;omega⟩
    ⟨(p.symm j).val-a,by
      have cond := invar (p.symm j)
      rw [p.apply_symm_apply] at cond
      have hit := cond.mp ⟨by change a≤a+i.val;omega,by change a+i.val<a+l;have := i.isLt;omega⟩
      omega⟩
  left_inv i := by
    let j : Fin n := ⟨a+i.val,by have := i.isLt;omega⟩
    have left := ((invar j).mpr ⟨by change a≤a+i.val;omega,by change a+i.val<a+l;have := i.isLt;omega⟩).1
    let k : Fin n := ⟨a+((p j).val-a),by have := (p j).isLt;omega⟩
    have eq : k=p j := Fin.ext (by change a+((p j).val-a)=(p j).val;omega)
    apply Fin.ext
    change (p.symm k).val-a=i.val
    rw [eq,p.symm_apply_apply]
    change a+i.val-a=i.val
    omega
  right_inv i := by
    let j : Fin n := ⟨a+i.val,by have := i.isLt;omega⟩
    have cond := invar (p.symm j)
    rw [p.apply_symm_apply] at cond
    have left := (cond.mp ⟨by change a≤a+i.val;omega,by change a+i.val<a+l;have := i.isLt;omega⟩).1
    let k : Fin n := ⟨a+((p.symm j).val-a),by have := (p.symm j).isLt;omega⟩
    have eq : k=p.symm j := Fin.ext (by change a+((p.symm j).val-a)=(p.symm j).val;omega)
    apply Fin.ext
    change (p k).val-a=i.val
    rw [eq,p.apply_symm_apply]
    change a+i.val-a=i.val
    omega

private theorem slice_read (p : Equiv.Perm (Fin n)) (a l : ℕ) (cap : a+l≤n)
    (invar : ∀ i : Fin n,(a≤(p i).val ∧ (p i).val<a+l) ↔ (a≤ i.val ∧ i.val<a+l))
    (i : ℕ) (il : i<l) :
    atIndex (slice p a l cap invar) i=atIndex p (a+i)-a := by
  rw [atIndex,dif_pos il,atIndex,dif_pos (show a+i<n by omega)]
  rfl

/-- All marked long middles with their first minimum at index q. -/
structure At (b q N : ℕ) where
  u : ℕ
  r : ℕ
  g : Equiv.Perm (Fin u)
  t : Equiv.Perm (Fin b)
  length : u+r=N
  small : r<b
  inside : q<u
  zero : atIndex g q=0
  valid : Good (frame b (directSum g t))
  eligible : Eligible t r

/-- The visible first component and its next b terminal letters,
together with an extension of exactly the original total size. -/
structure Seeded (b q N : ℕ) where
  alpha : Equiv.Perm (Fin (q+1))
  sigma : Equiv.Perm (Fin b)
  ends : alpha (Fin.last q)=0
  body : Completion b (q+1) N (atIndex (directSum alpha sigma))

private def forget (z : Seeded b q N) : At b q N := by
  let e := z.body
  have hu := e.contains
  have eq := e.initial q (by omega)
  rw [at_left _ _ (by omega),at_left _ _ (by omega)] at eq
  have last := at_fin z.alpha (Fin.last q)
  rw [z.ends] at last
  exact ⟨e.u,e.r,e.g,e.t,e.len,e.marked,by omega,eq.trans last,e.valid,e.el⟩

private def recover (bp : 0<b) (qb : b≤q) (z : At b q N) : Seeded b q N := by
  let i : Fin z.u := ⟨q,z.inside⟩
  let _ : NeZero z.u := ⟨by have := z.inside;omega⟩
  have iz : z.g i=0 := Fin.ext ((at_fin z.g i).symm.trans z.zero)
  have av := ((consecutive_ending_test z.g z.t).mp z.valid).1
  have initial := minimum_is_cut av iz
  have gc : CutAt z.g (q+1) := by
    intro j
    have eq := initial j
    change (z.g j).val≤q ↔ j.val≤q at eq
    omega
  let p := directSum z.g z.t
  have cap : q+1≤z.u := z.inside
  have left : CutAt p (q+1) := sum_cut z.g z.t cap gc
  have right := (shifted_cut_and_increasing z.g z.t bp (by omega) cap gc z.valid).1
  let f := slice p 0 (q+1) (by omega) (fun j => by simpa using left j)
  let t := slice p (q+1) b (by omega) (fun j => by
    have a := left j
    have d := right j
    change (p j).val<q+1+b ↔ j.val<q+1+b at d
    omega)
  have fRead (j : ℕ) (lim : j<q+1) : atIndex f j=atIndex p j := by
    simpa using slice_read p 0 (q+1) _ _ j lim
  have tRead (j : ℕ) (lim : j<b) : atIndex t j=atIndex p (q+1+j)-(q+1) :=
    slice_read p _ b _ _ j lim
  have mins : f (Fin.last q)=0 := by
    apply Fin.ext
    exact (at_fin f (Fin.last q)).symm.trans ((fRead q (by omega)).trans
      ((at_left z.g z.t z.inside).trans z.zero))
  refine ⟨f,t,mins,⟨z.u,z.r,z.g,z.t,z.length,z.small,cap,z.valid,z.eligible,gc,?_⟩⟩
  intro j lim
  by_cases before : j<q+1
  · rw [at_left _ _ before]
    exact (fRead _ before).symm
  · rw [at_right _ _ (by omega) lim,tRead _ (by omega),show q+1+(j-(q+1))=j by omega]
    let x : Fin (z.u+b) := ⟨j,by omega⟩
    have xx : atIndex p j=(p x).val := at_fin p x
    have eq := left x
    change (p x).val<q+1 ↔ j<q+1 at eq
    change atIndex p j=q+1+(atIndex p j-(q+1))
    omega

private theorem seeded_ext {b q N : ℕ} (bound : b≤q+1) {x y : Seeded b q N}
    (alpha : x.alpha=y.alpha) (sigma : x.sigma=y.sigma) : x=y := by
  obtain ⟨a,t,_,c⟩ := x
  obtain ⟨a',t',_,c'⟩ := y
  change a=a' at alpha
  change t=t' at sigma
  subst a'
  subst t'
  have ce := (unique_completion bound).allEq c c'
  subst c'
  rfl

private theorem forget_injective (bound : b≤q+1) : Function.Injective (@forget b q N) := by
  intro x y eq
  have same (j : ℕ) (lim : j<q+1+b) :
      atIndex (directSum x.alpha x.sigma) j=atIndex (directSum y.alpha y.sigma) j :=
    (x.body.initial j lim).symm.trans ((congrArg (fun z : At b q N => atIndex (directSum z.g z.t) j) eq).trans
      (y.body.initial j lim))
  apply seeded_ext bound
  · ext i
    have st := same i.val (by have := i.isLt;omega)
    rw [at_left _ _ i.isLt,at_left _ _ i.isLt,at_fin,at_fin] at st
    exact st
  · ext i
    have st := same (q+1+i.val) (by have := i.isLt;omega)
    rw [at_right _ _ (by omega) (by have := i.isLt;omega),
      at_right _ _ (by omega) (by have := i.isLt;omega),
      show q+1+i.val-(q+1)=i.val by omega,at_fin,at_fin] at st
    omega

/-- Cutting at the first minimum and exposing b further letters is
reversible when the minimum lies past the first b positions. -/
theorem card_seeded (bp : 0<b) (qb : b≤q) (N : ℕ) : Nat.card (At b q N)=Nat.card (Seeded b q N) := by
  apply Nat.card_congr
  exact (Equiv.ofBijective forget ⟨forget_injective (by omega),fun z => ⟨recover bp qb z,by cases z;rfl⟩⟩).symm

private noncomputable def combine (b s extra : ℕ) :
    Seeded b (b+s) (b+(s+1)+extra) ≃ SimpleHead.Family b s extra ⊕ EqualBlocks.Family b (b+s) extra := by
  classical
  let right (x : Seeded b (b+s) (b+(s+1)+extra)) : Prop :=
    ∃ i : Fin b,x.alpha (i.castAdd (s+1))=Fin.last (b+s)
  let f (x : Seeded b (b+s) (b+(s+1)+extra)) :=
    if hit : right x then Sum.inl (⟨x.alpha,x.sigma,x.ends,hit,x.body⟩ : SimpleHead.Family b s extra)
    else Sum.inr (⟨x.alpha,x.sigma,x.ends,(by
      intro i ib eq
      apply hit
      exact ⟨⟨i.val,ib⟩,eq⟩),x.body⟩ : EqualBlocks.Family b (b+s) extra)
  let back (x : SimpleHead.Family b s extra ⊕ EqualBlocks.Family b (b+s) extra) :
      Seeded b (b+s) (b+(s+1)+extra) :=
    match x with
    | .inl c => ⟨c.alpha,c.sigma,c.ends,c.body⟩
    | .inr c => ⟨c.alpha,c.sigma,c.ends,c.body⟩
  refine ⟨f,back,?_,?_⟩
  · intro x
    dsimp only [f]
    split_ifs <;> rfl
  · rintro (x|y)
    · have ok : right (back (.inl x)) := x.early
      simp only [f,dif_pos ok,back]
    · have ng : ¬right (back (.inr y)) := fun ⟨i,eq⟩ => y.late _ i.isLt eq
      simp only [f,dif_neg ng,back]

private theorem finite_seeded (bound : b≤q+1) : Finite (Seeded b q N) := by
  apply Finite.of_injective (fun x : Seeded b q N => (x.alpha,x.sigma))
  intro x y eq
  exact seeded_ext bound (congrArg Prod.fst eq) (congrArg Prod.snd eq)

/-- Both kinds of longer head counted together on the original marked
permutations, for every size of the first component and its continuation. -/
theorem longer_count {b : ℕ} (bp : 0<b) (s extra : ℕ) :
    Nat.card (At b (b+s) (b+(s+1)+extra))=2^(b-1)+(EqualBlocks.widths b (b+(s+1))).card := by
  let e := combine b s extra
  let _ := finite_seeded (N:=b+(s+1)+extra) (show b≤b+s+1 by omega)
  let _ : Finite (SimpleHead.Family b s extra ⊕ EqualBlocks.Family b (b+s) extra) :=
    Finite.of_equiv _ e
  let _ : Finite (SimpleHead.Family b s extra) := Finite.of_injective Sum.inl
    (Sum.inl_injective (β:=EqualBlocks.Family b (b+s) extra))
  let _ : Finite (EqualBlocks.Family b (b+s) extra) := Finite.of_injective Sum.inr
    (Sum.inr_injective (α:=SimpleHead.Family b s extra))
  rw [card_seeded bp (by omega),Nat.card_congr e,Nat.card_sum,
    SimpleHead.family_count bp,EqualBlocks.divisor_count bp (by omega)]
  simp [Nat.add_assoc]

end PartitionByMinimum

namespace AllFamilies
open Middle PartitionByMinimum

structure Marked (b N : ℕ) where
  r : ℕ
  u : ℕ
  g : Equiv.Perm (Fin u)
  t : Equiv.Perm (Fin b)
  bound : r<b
  total : u+r=N
  good : Good (frame b (directSum g t))
  eligible : Eligible t r


private def shortPackages (b N : ℕ) := Σ r : shortTags b N,
  CountedOrders (show N-r.val.val.val≤b from r.property.le) r.val.val.val
private def periodicPackages (b N : ℕ) := Σ r : periodicTags b N,
  Periodic.MarkedPairs b (N-r.val.val.val) r.val.val.val
private def longPackages (b N : ℕ) := Σ q : longTags b N, At b q.val.val N

private theorem depCongr {α : Sort u} {β : α → Sort v} (f : (x : α) → β x)
    {x y : α} (h : x=y) : HEq (f x) (f y) := by cases h;rfl

private theorem zero_unique {u : ℕ} (g : Equiv.Perm (Fin u)) {i j : ℕ} (ib : i<u) (jb : j<u)
    (fv : Continuation.atIndex g i=0) (sv : Continuation.atIndex g j=0) : i=j := by
  let v : Fin u := ⟨i,ib⟩
  let w : Fin u := ⟨j,jb⟩
  exact congrArg Fin.val (g.injective (Fin.ext ((Continuation.at_fin g v).symm.trans
    (fv.trans (sv.symm.trans (Continuation.at_fin g w))))))

private theorem early_iff {b u : ℕ} (bu : b≤u) (g : Equiv.Perm (Fin u)) (t : Equiv.Perm (Fin b)) :
    Periodic.EarlyMinimum g t ↔ ∃ i : Fin b,Continuation.atIndex g i.val=0 := by
  apply exists_congr
  intro i
  have eq := Middle.inLeft g t (Middle.start u i) (show i.val<u by have := i.isLt;omega)
  have read := Continuation.at_fin g (⟨i.val,by have := i.isLt;omega⟩ : Fin u)
  change (directSum g t (Middle.start u i)).val=0 ↔ Continuation.atIndex g i.val=0
  rw [eq,read]
  rfl

private noncomputable def fromShort {b N : ℕ} (p : shortPackages b N) : Marked b N := by
  classical
  let r := p.1.val.val.val
  let u := N-r
  have small : u<b := p.1.property
  have rb : r<b := p.1.val.val.isLt
  have rn : r≤N := p.1.val.property
  let t := p.2.val
  have exist := (short_order_exactly_once small.le t).mpr p.2.property.1
  exact ⟨r,u,exist.exists.choose,t,rb,by dsimp [u];omega,exist.exists.choose_spec,p.2.property.2⟩

private def fromPeriodic {b N : ℕ} (p : periodicPackages b N) : Marked b N :=
  ⟨_,_,p.2.val.1,p.2.val.2,p.1.val.val.isLt,Nat.sub_add_cancel p.1.val.property,p.2.property.1,p.2.property.2.2⟩

private def fromLong {b N : ℕ} (p : longPackages b N) : Marked b N :=
  ⟨p.2.r,p.2.u,p.2.g,p.2.t,p.2.small,p.2.length,p.2.valid,p.2.eligible⟩

private theorem short_subtype_ext {b N : ℕ} {p q : shortPackages b N}
    (tag : p.1.val.val.val=q.1.val.val.val) (tail : p.2.val=q.2.val) : p=q := by
  obtain ⟨r,x⟩ := p
  obtain ⟨s,y⟩ := q
  have equal : r=s := Subtype.ext (Subtype.ext (Fin.ext tag))
  subst s
  have eq : x=y := Subtype.ext tail
  subst y
  rfl

private theorem fromShort_injective {b N : ℕ} : Function.Injective (@fromShort b N) := by
  intro p q eq
  exact short_subtype_ext (congrArg Marked.r eq) (congrArg Marked.t eq)

private theorem fromPeriodic_injective {b N : ℕ} : Function.Injective (@fromPeriodic b N) := by
  rintro ⟨r,x⟩ ⟨s,y⟩ eq
  have equal : r=s := Subtype.ext (Subtype.ext (Fin.ext (congrArg Marked.r eq)))
  subst s
  have he : HEq x.val.1 y.val.1 := depCongr Marked.g eq
  have ti : x.val.2=y.val.2 := congrArg Marked.t eq
  have same : x=y := Subtype.ext (Prod.ext (eq_of_heq he) ti)
  subst y
  rfl

private theorem fromLong_injective {b N : ℕ} : Function.Injective (@fromLong b N) := by
  rintro ⟨q,⟨u,r,g,t,_,_,inside,zero,_,_⟩⟩ ⟨v,⟨u',r',g',t',_,_,inside',zero',_,_⟩⟩ eq
  obtain rfl : u=u' := congrArg Marked.u eq
  obtain rfl : r=r' := congrArg Marked.r eq
  obtain rfl : g=g' := eq_of_heq (depCongr Marked.g eq)
  obtain rfl : t=t' := congrArg Marked.t eq
  obtain rfl : q=v := Subtype.ext (Fin.ext (zero_unique g inside inside' zero zero'))
  rfl

private def early (m : Marked b N) : Prop := ∃ i : Fin b,Continuation.atIndex m.g i.val=0

private theorem periodic_early (p : periodicPackages b N) : early (fromPeriodic p) :=
  (early_iff p.1.property _ _).mp p.2.property.2.1

private theorem long_not_early (p : longPackages b N) : ¬early (fromLong p) := by
  rintro ⟨i,zero⟩
  have bq := p.1.property
  have qi := p.2.inside
  have ib := i.isLt
  have same := zero_unique p.2.g (show i.val<p.2.u by omega) qi zero p.2.zero
  omega

private theorem short_ne_periodic (x : shortPackages b N) (y : periodicPackages b N) :
    fromShort x≠fromPeriodic y := by
  intro eq
  have lt : (fromShort x).u<b := x.1.property
  have ge : b≤(fromPeriodic y).u := y.1.property
  rw [eq] at lt
  omega

private theorem short_ne_long (x : shortPackages b N) (y : longPackages b N) :
    fromShort x≠fromLong y := by
  intro eq
  have lt : (fromShort x).u<b := x.1.property
  have ge : b≤(fromLong y).u := le_trans y.1.property y.2.inside.le
  rw [eq] at lt
  omega

private theorem periodic_ne_long (x : periodicPackages b N) (y : longPackages b N) :
    fromPeriodic x≠fromLong y := fun eq => long_not_early y (eq ▸ periodic_early x)

private noncomputable def unpack (b N : ℕ) :
    shortPackages b N ⊕ periodicPackages b N ⊕ longPackages b N → Marked b N :=
  Sum.elim fromShort (Sum.elim fromPeriodic fromLong)

private theorem unpack_injective (b N : ℕ) : Function.Injective (unpack b N) := by
  rintro (x|x|x) (y|y|y) eq
  · exact congrArg Sum.inl (fromShort_injective eq)
  · exact False.elim (short_ne_periodic x y eq)
  · exact False.elim (short_ne_long x y eq)
  · exact False.elim (short_ne_periodic y x eq.symm)
  · exact congrArg Sum.inr (congrArg Sum.inl (fromPeriodic_injective eq))
  · exact False.elim (periodic_ne_long x y eq)
  · exact False.elim (short_ne_long y x eq.symm)
  · exact False.elim (periodic_ne_long y x eq.symm)
  · exact congrArg Sum.inr (congrArg Sum.inr (fromLong_injective eq))

private theorem unpack_surjective {b : ℕ} (bp : 0<b) (N : ℕ) : Function.Surjective (unpack b N) := by
  classical
  rintro ⟨r,u,g,t,rb,len,good,eligible⟩
  have size : u=N-r := by omega
  subst u
  have rn : r≤N := by omega
  let tag : indices b N := ⟨⟨r,rb⟩,rn⟩
  by_cases short : N-r<b
  · let i : shortTags b N := ⟨tag,short⟩
    have order := ((short_middle_classification _ _ short.le).mp good).1
    let p : shortPackages b N := ⟨i,⟨t,order,eligible⟩⟩
    refine ⟨.inl p,?_⟩
    have uniq := ((short_order_exactly_once short.le t).mpr order)
    let found := (fromShort p).g
    have feq : found=g := uniq.unique (fromShort p).good good
    change Marked.mk r (N-r) found t _ _ _ _=_
    subst g
    rfl
  · have bu : b≤N-r := by omega
    by_cases hit : Periodic.EarlyMinimum g t
    · let i : periodicTags b N := ⟨tag,bu⟩
      exact ⟨.inr (.inl ⟨i,⟨⟨g,t⟩,good,hit,eligible⟩⟩),rfl⟩
    · let z := g.symm (⟨0,by omega⟩ : Fin (N-r))
      have zero : Continuation.atIndex g z.val=0 :=
        (Continuation.at_fin g z).trans (congrArg Fin.val (g.apply_symm_apply _))
      have bq : b≤z.val := by
        by_contra! small
        exact hit ((early_iff bu g t).mpr ⟨⟨z.val,small⟩,zero⟩)
      have zi := z.isLt
      let token : longTags b N := ⟨⟨z.val,by omega⟩,bq⟩
      exact ⟨.inr (.inr ⟨token,⟨N-r,r,g,t,len,rb,zi,zero,good,eligible⟩⟩),rfl⟩

private noncomputable instance (b N : ℕ) : Fintype (shortTags b N) := by
  classical
  unfold shortTags indices
  infer_instance
private noncomputable instance (b N : ℕ) : Fintype (periodicTags b N) := by
  classical
  unfold periodicTags indices
  infer_instance
private noncomputable instance (b N : ℕ) : Fintype (longTags b N) := by
  classical
  unfold longTags
  infer_instance

private theorem finite_at (bp : 0<b) (qb : b≤q) (N : ℕ) : Finite (At b q N) := by
  let _ := PartitionByMinimum.finite_seeded (N:=N) (show b≤q+1 by omega)
  apply Finite.of_surjective (@PartitionByMinimum.forget b q N)
  exact fun z => ⟨PartitionByMinimum.recover bp qb z,by cases z;rfl⟩

private theorem long_value (bp : 0<b) (q : longTags b N) :
    Nat.card (At b q.val.val N)=2^(b-1)+(EqualBlocks.widths b (q.val.val+1)).card := by
  let Q := q.val.val
  have bq : b≤Q := q.property
  have qn : Q<N := q.val.isLt
  have h := PartitionByMinimum.longer_count bp (Q-b) (N-(Q+1))
  rw [show b+(Q-b)=Q by omega,show b+(Q-b+1)=Q+1 by omega,
    show Q+1+(N-(Q+1))=N by omega] at h
  exact h

/-- The manuscript's complete inner coefficient: the two short
pattern tests, the periodic block count, and the two longer-head counts.
Here N is the middle length plus the number of extra marked letters. -/
noncomputable def coefficient (b N : ℕ) : ℕ :=
  (∑ r : shortTags b N,Nat.card (CountedOrders r.property.le r.val.val.val))+
   (∑ r : periodicTags b N,2^(b-r.val.val.val-1))+
   ∑ q : longTags b N,(2^(b-1)+(EqualBlocks.widths b (q.val.val+1)).card)

theorem coefficient_correct {b : ℕ} (bp : 0<b) (N : ℕ) : Nat.card (Marked b N)=coefficient b N := by
  classical
  let _ (r : shortTags b N) : Finite (CountedOrders r.property.le r.val.val.val) := by
    unfold CountedOrders;infer_instance
  let _ (r : periodicTags b N) : Finite (Periodic.MarkedPairs b (N-r.val.val.val) r.val.val.val) := by
    unfold Periodic.MarkedPairs;infer_instance
  let _ (q : longTags b N) : Finite (At b q.val.val N) := finite_at bp q.property N
  let _ : Finite (shortPackages b N) := by unfold shortPackages;infer_instance
  let _ : Finite (periodicPackages b N) := by unfold periodicPackages;infer_instance
  let _ : Finite (longPackages b N) := by unfold longPackages;infer_instance
  let e := (Equiv.ofBijective (unpack b N) ⟨unpack_injective _ _,unpack_surjective bp N⟩).symm
  have per : (∑ r : periodicTags b N,Nat.card (Periodic.MarkedPairs b (N-r.val.val.val) r.val.val.val))=
      ∑ r : periodicTags b N,2^(b-r.val.val.val-1) := by
    apply Finset.sum_congr rfl
    intro r _
    exact Periodic.contribution r.val.val.isLt r.property
  have long : (∑ q : longTags b N,Nat.card (At b q.val.val N))=
      ∑ q : longTags b N,(2^(b-1)+(EqualBlocks.widths b (q.val.val+1)).card) := by
    apply Finset.sum_congr rfl
    intro q _
    exact long_value bp q
  rw [Nat.card_congr e,Nat.card_sum,Nat.card_sum,shortPackages,periodicPackages,longPackages,
    Nat.card_sigma,Nat.card_sigma,Nat.card_sigma,coefficient,per,long,add_assoc]

private noncomputable instance (n : ℕ) : Fintype (halfIndices n) := by
  classical
  unfold halfIndices
  infer_instance

private def headsEquiv (n : ℕ) : (Σ b : halfIndices n,Marked b.val.val (n+1-3*b.val.val)) ≃ LongCode n where
  toFun p := by
    let b := p.1.val.val
    have pos : 0<b := p.1.property.1
    have enough : 3*b<n+1 := p.1.property.2
    have sizes : p.2.u+p.2.r=n+1-3*b := p.2.total
    have cond := (consecutive_ending_test p.2.g p.2.t).mp p.2.good
    exact ⟨b,p.2.u,p.2.r,p.2.g,p.2.t,pos,p.2.bound,by omega,by omega,
      cond.1,cond.2.1,cond.2.2,p.2.eligible⟩
  invFun p := by
    have total := p.size_eq
    have after := p.pastBoundary
    let b : halfIndices n := ⟨⟨p.b,by omega⟩,p.b_pos,by change 3*p.b<n+1;omega⟩
    refine ⟨b,⟨p.r,p.u,p.g,p.t,p.r_short,?_,?_,p.eligible⟩⟩
    · change p.u+p.r=n+1-3*p.b
      omega
    · exact (consecutive_ending_test p.g p.t).mpr ⟨p.firstAvoid,p.terminalAvoid,p.highAvoid⟩
  left_inv := by rintro ⟨⟨⟨b,bn⟩,bp,bs⟩,⟨r,u,g,t,rb,size,ok,el⟩⟩;rfl
  right_inv := by intro p;cases p;rfl

noncomputable def headCount (n : ℕ) : ℕ :=
  2^((n+1)/3)+∑ b : halfIndices n,coefficient b.val.val (n+1-3*b.val.val)

/-- Complete all-size coefficient formula for the indecomposable actual
permutations. Only the short-middle term still ranges over permutations;
it tests the two subwords of the one smaller terminal permutation. -/
theorem head_count (n : ℕ) : Nat.card (HeadDeck n)=headCount n := by
  classical
  let _ : Finite (LongCode n) := Finite.of_injective LongCode.realize (LongCode.realize_injective n)
  let _ : Finite (Σ b : halfIndices n,Marked b.val.val (n+1-3*b.val.val)) := Finite.of_equiv _ (headsEquiv n).symm
  let _ (b : halfIndices n) : Finite (Marked b.val.val (n+1-3*b.val.val)) :=
    Finite.of_injective (fun z : Marked b.val.val (n+1-3*b.val.val) =>
      (⟨b,z⟩ : Σ i : halfIndices n,Marked i.val.val (n+1-3*i.val.val)))
      (fun _ _ eq => eq_of_heq (depCongr Sigma.snd eq))
  rw [exact_decomposition,Nat.card_congr (headsEquiv n).symm,Nat.card_sigma,headCount]
  congr 1
  apply Finset.sum_congr rfl
  intro b _
  exact coefficient_correct b.property.1 _

/-- The coefficient formula for every nonempty deck size, including
all layered tails. It counts permutations of Fin (n+1) with classical
312 avoidance in the permutation and 132 avoidance in its square. -/
theorem unrestricted_count (n : ℕ) : Nat.card (GoodDeck (n+1))=
    ∑ j : Fin (n+1),headCount j.val*(if n=j.val then 1 else 2^(n-j.val-1)) := by
  rw [unrestricted_from_heads]
  simp only [head_count]

end AllFamilies
namespace ShortMiddleDP


def no231 (I : Range) (f : ℕ → ℕ) (lo hi : ℕ) : Prop :=
  ∀ i j k, lo≤ i → i<j → j<k → k<hi → I.mem i → I.mem k → ¬(f k<f i ∧ f i<f j)

def decreasing (I : Range) (f : ℕ → ℕ) (lo hi : ℕ) : Prop :=
  ∀ i j, lo≤ i → i<j → j<hi → I.mem i → I.mem j → ¬f i<f j

def valid (I : Range) (d : Bool) (f : ℕ → ℕ) (lo hi : ℕ) : Prop :=
  no231 I f lo hi ∧ (d=true → decreasing I f lo hi)

private theorem restrict_valid (I : Range) (d : Bool) (f : ℕ → ℕ) {l u L U : ℕ}
    (v : valid I d f l u) (ll : l≤L) (uu : U≤u) : valid I d f L U := by
  exact ⟨fun i j k li ij jk ku ii ik => v.1 i j k (by omega) ij jk (by omega) ii ik,
    fun mode i j li ij ju ii ij' => v.2 mode i j (by omega) ij (by omega) ii ij'⟩

/-- Removing the minimum changes precisely the interval tests that
contain its position. The left and right tests use the same values, so
translation of either child's values can be performed independently. -/
theorem split_test (I : Range) (d : Bool) (f : ℕ → ℕ) {lo root hi : ℕ}
    (lr : lo≤root) (rh : root<hi)
    (lowest : ∀ i,lo≤ i → i<hi → i≠root → f root<f i)
    (separate : ∀ i j,lo≤ i → i<root → root<j → j<hi → f i<f j) :
    valid I d f lo hi ↔
      (d=true → I.mem root → ¬(root+1<hi ∧ I.mem (root+1))) ∧
      valid I (d || decide (I.mem root)) f lo root ∧ valid I d f (root+1) hi := by
  constructor
  · intro v
    refine ⟨?_,?_,restrict_valid I d f v (by omega) le_rfl⟩
    · rintro mode ir ⟨live,ine⟩
      exact v.2 mode root (root+1) lr (by omega) live ir ine (lowest _ (by omega) live (by omega))
    · have left := restrict_valid I d f v le_rfl rh.le
      refine ⟨left.1,?_⟩
      intro flag
      by_cases ir : I.mem root
      · intro i j li ij jr ii ij' rise
        exact v.1 i j root li ij jr rh ii ir ⟨lowest i li (by omega) (by omega),rise⟩
      · have mode : d=true := by simpa [ir] using flag
        exact left.2 mode
  · rintro ⟨guard,left,right⟩
    have irule {i j : ℕ} (ij : i≤j) (ir : i≤root) (rj : root≤j)
        (ii : I.mem i) (iv : I.mem j) : I.mem root := by
      dsimp [Range.mem] at *;omega
    have impossible {i j : ℕ} (ii : I.mem i) (ij' : I.mem j) (ir : i≤root)
        (rj : root<j) (jh : j<hi) (mode : d=true) : False := by
      have mid := irule (by omega) ir rj.le ii ij'
      apply guard mode mid
      refine ⟨by omega,?_⟩
      dsimp [Range.mem] at *;omega
    constructor
    · intro i j k li ij jk kh ii ik bad
      by_cases kl : k<root
      · exact left.1 i j k li ij jk kl ii ik bad
      by_cases ri : root< i
      · exact right.1 i j k (by omega) ij jk kh ii ik bad
      by_cases keq : k=root
      · subst k
        have mid : I.mem j := by dsimp [Range.mem] at *;omega
        have flag : (d || decide (I.mem root))=true := by simp [ik]
        exact left.2 flag i j li ij jk ii mid bad.2
      by_cases ieq : i=root
      · subst i
        have := lowest k (by omega) kh (by omega)
        omega
      have := separate i k li (by omega) (by omega) kh
      omega
    · intro mode i j li ij jh ii ij' rise
      by_cases jl : j<root
      · exact left.2 (by simp [mode]) i j li ij jl ii ij' rise
      by_cases ri : root< i
      · exact right.2 mode i j (by omega) ij jh ii ij' rise
      by_cases jeq : j=root
      · subst j
        have := lowest i li (by omega) (by omega)
        omega
      exact impossible ii ij' (by omega) (by omega) jh mode

theorem valid_translate (I : Range) (d : Bool) {f g : ℕ → ℕ} {l u c : ℕ}
    (same : ∀ i,l≤ i → i<u → f i=c+g i) :
    valid I d f l u ↔ valid I d g l u := by
  have cmp (i j : ℕ) (li : l≤ i) (iu : i<u) (lj : l≤j) (ju : j<u) : f i<f j ↔ g i<g j := by
    rw [same i li iu,same j lj ju]
    omega
  constructor
  · rintro ⟨avoid,dec⟩
    refine ⟨?_,?_⟩
    · intro i j k li ij jk ku ii ik bad
      exact avoid i j k li ij jk ku ii ik
        ⟨(cmp k i (by omega) ku li (by omega)).mpr bad.1,(cmp i j li (by omega) (by omega) (by omega)).mpr bad.2⟩
    · intro flag i j li ij ju ii ij' bad
      exact dec flag i j li ij ju ii ij' ((cmp i j li (by omega) (by omega) ju).mpr bad)
  · rintro ⟨avoid,dec⟩
    refine ⟨?_,?_⟩
    · intro i j k li ij jk ku ii ik bad
      exact avoid i j k li ij jk ku ii ik
        ⟨(cmp k i (by omega) ku li (by omega)).mp bad.1,(cmp i j li (by omega) (by omega) (by omega)).mp bad.2⟩
    · intro flag i j li ij ju ii ij' bad
      exact dec flag i j li ij ju ii ij' ((cmp i j li (by omega) (by omega) ju).mp bad)

end ShortMiddleDP

namespace ShortMiddleDP
open Middle Continuation SimpleHead

private def merge (p : Equiv.Perm (Fin k)) (q : Equiv.Perm (Fin l)) :
    Equiv.Perm (Fin (k+1+l)) := directSum (make p 1) q

private theorem merge_avoids (p : Equiv.Perm (Fin k)) (q : Equiv.Perm (Fin l)) :
    Avoids312 (merge p q) ↔ Avoids312 p ∧ Avoids312 q := by
  rw [merge,avoid312_sum,head_avoids]

private theorem merge_left (p : Equiv.Perm (Fin k)) (q : Equiv.Perm (Fin l)) {i : ℕ} (ik : i<k) :
    atIndex (merge p q) i=1+atIndex p i := by
  rw [merge,at_left _ _ (by omega),EqualBlocks.make_begin _ _ ik]

private theorem merge_root (p : Equiv.Perm (Fin k)) (q : Equiv.Perm (Fin l)) :
    atIndex (merge p q) k=0 := by
  rw [merge,at_left _ _ (by omega),EqualBlocks.make_end _ _ le_rfl (by omega)]
  omega

private theorem merge_right (p : Equiv.Perm (Fin k)) (q : Equiv.Perm (Fin l)) {i : ℕ}
    (ki : k< i) (lim : i<k+1+l) : atIndex (merge p q) i=k+1+atIndex q (i-(k+1)) :=
  at_right _ _ (by omega) lim

private theorem merge_injective {p p' : Equiv.Perm (Fin k)} {q q' : Equiv.Perm (Fin l)}
    (same : merge p q=merge p' q') : p=p' ∧ q=q' := by
  constructor
  · ext i
    have eq := congrArg (fun g => atIndex g i.val) same
    rw [merge_left _ _ i.isLt,merge_left _ _ i.isLt,at_fin,at_fin] at eq
    omega
  · ext i
    have eq := congrArg (fun g => atIndex g (k+1+i.val)) same
    have lim : k+1+i.val<k+1+l := by have := i.isLt;omega
    rw [merge_right _ _ (by omega) lim,merge_right _ _ (by omega) lim,
      show k+1+i.val-(k+1)=i.val by omega,at_fin,at_fin] at eq
    omega

private theorem remove_root (p : Equiv.Perm (Fin (k+1))) (last : p (Fin.last k)=0) :
    ∃ a : Equiv.Perm (Fin k),make a 1=p := by
  let ext : {i : Fin (k+1) // i≠Fin.last k} ≃ {i : Fin (k+1) // i≠0} :=
    p.subtypeEquiv (fun i => by rw [←last];exact p.injective.ne_iff.symm)
  let a := ((finSuccAboveEquiv (Fin.last k)).trans ext).trans (finSuccAboveEquiv 0).symm
  refine ⟨a,?_⟩
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · have root := EqualBlocks.make_end a 1 (i:=k) le_rfl (by omega)
    change (make a 1 (Fin.last k)).val=(p (Fin.last k)).val
    rw [last,←at_fin]
    change atIndex (make a 1) k=0
    omega
  · have eq := (finSuccAboveEquiv 0).apply_symm_apply (ext (finSuccAboveEquiv (Fin.last k) j))
    have vals := congrArg (fun z : {i : Fin (k+1) // i≠0} => z.val.val) eq
    change (make a 1 (j.castAdd 1)).val=(p j.castSucc).val
    rw [←at_fin]
    change atIndex (make a 1) j.val=(p j.castSucc).val
    rw [EqualBlocks.make_begin _ _ j.isLt,at_fin]
    change ((finSuccAboveEquiv (0 : Fin (k+1)) (a j)).val).val=
      (p ((finSuccAboveEquiv (Fin.last k) j).val)).val at vals
    simp only [finSuccAboveEquiv_apply,Fin.zero_succAbove,Fin.succAbove_last_apply,Fin.val_succ] at vals
    omega

private theorem merge_exists {k l : ℕ} (p : Equiv.Perm (Fin (k+1+l))) (av : Avoids312 p)
    (root : atIndex p k=0) : ∃ a : Equiv.Perm (Fin k),∃ c : Equiv.Perm (Fin l),merge a c=p := by
  let _ : NeZero (k+1+l) := ⟨by omega⟩
  let z : Fin (k+1+l) := ⟨k,by omega⟩
  have last : p z=0 := Fin.ext ((at_fin p z).symm.trans root)
  have cut := minimum_is_cut av last
  have split (i : Fin (k+1+l)) : (p i).val<k+1 ↔ i.val<k+1 := by
    have eq := cut i
    change (p i).val≤k ↔ i.val≤k at eq
    omega
  obtain ⟨⟨left,right⟩,eq,_⟩ := split_at_boundary p split
  have zz := congrArg (fun s => atIndex s k) eq
  rw [at_left _ _ (by omega),root] at zz
  obtain ⟨a,qa⟩ := remove_root left (Fin.ext ((at_fin left (Fin.last k)).symm.trans zz))
  exact ⟨a,right,by rw [merge,qa,eq]⟩

private def values (p : Equiv.Perm (Fin k)) (lo i : ℕ) : ℕ := atIndex p (i-lo)


private theorem valid_merge (p : Equiv.Perm (Fin k)) (q : Equiv.Perm (Fin l))
    (I : Range) (d : Bool) (lo : ℕ) :
    valid I d (values (merge p q) lo) lo (lo+(k+1+l)) ↔
    guard I d (lo+k) (lo+(k+1+l)) ∧
    valid I (d || decide (I.mem (lo+k))) (values p lo) lo (lo+k) ∧
    valid I d (values q (lo+k+1)) (lo+k+1) (lo+(k+1+l)) := by
  let root := lo+k
  let hi := lo+(k+1+l)
  let f := values (merge p q) lo
  have left {i : ℕ} (li : lo≤ i) (lim : i<root) : f i=1+values p lo i := by
    change atIndex (merge p q) (i-lo)=1+atIndex p (i-lo)
    apply merge_left
    dsimp [root] at lim;omega
  have right {i : ℕ} (li : root+1≤ i) (lim : i<hi) : f i=(k+1)+values q (root+1) i := by
    change atIndex (merge p q) (i-lo)=k+1+atIndex q (i-(root+1))
    dsimp [root,hi] at li lim
    rw [merge_right _ _ (by omega) (by omega)]
    congr 2
    dsimp [root];omega
  have zero : f root=0 := by
    change atIndex (merge p q) ((lo+k)-lo)=0
    simpa using merge_root p q
  have bound {i : ℕ} (li : lo≤ i) (lim : i<root) : values p lo i<k := by
    have ik : i-lo<k := by dsimp [root] at lim;omega
    simp only [values,atIndex,dif_pos ik]
    exact Fin.isLt _
  have decomp := split_test I d f (lo:=lo) (root:=root) (hi:=hi) (by dsimp [root];omega)
    (by dsimp [root,hi];omega) (by
      intro i li lim ne
      rw [zero]
      by_cases pre : i<root
      · rw [left li pre];omega
      · rw [right (by omega) lim];omega) (by
      intro i j li ir rj high
      rw [left li ir,right (by omega) high]
      have := bound li ir
      omega)
  have a := valid_translate I (d || decide (I.mem root)) (f:=f) (g:=values p lo)
    (l:=lo) (u:=root) (c:=1) (fun _ => left)
  have b := valid_translate I d (f:=f) (g:=values q (root+1))
    (l:=root+1) (u:=hi) (c:=k+1) (fun _ => right)
  exact decomp.trans (and_congr_right (fun _ => and_congr a b))


/-- The active marked intervals and the permissible position of the global
minimum. Only the initial call uses a positive exclusion threshold. -/
private def accepted (I : Marks) (m : Modes) (cut lo : ℕ) (p : Equiv.Perm (Fin k)) :=
  Avoids312 p ∧ (∀ j,valid (I j) (m j) (values p lo) lo (lo+k)) ∧
    ∀ i : Fin k,(p i).val=0 → cut≤lo+i.val

private abbrev Words (I : Marks) (m : Modes) (cut lo k : ℕ) :=
  {p : Equiv.Perm (Fin k) // accepted I m cut lo p}

private theorem accepted_merge (I : Marks) (m : Modes) (cut lo : ℕ)
    (p : Equiv.Perm (Fin k)) (q : Equiv.Perm (Fin l)) :
    accepted I m cut lo (merge p q) ↔
    allowed I m cut (lo+k) (lo+(k+1+l)) ∧
    accepted I (descend I m (lo+k)) 0 lo p ∧ accepted I m 0 (lo+k+1) q := by
  let z : Fin (k+1+l) := ⟨k,by omega⟩
  have zero : ((merge p q) z).val=0 := (at_fin _ z).symm.trans (merge_root p q)
  have unique (i : Fin (k+1+l)) (v : ((merge p q) i).val=0) : i=z :=
    (merge p q).injective (Fin.ext (v.trans zero.symm))
  constructor
  · rintro ⟨av,check,lowest⟩
    obtain ⟨avl,avr⟩ := (merge_avoids p q).mp av
    have h (j : Fin 3) := (valid_merge p q (I j) (m j) lo).mp (check j)
    refine ⟨⟨lowest z zero,fun j => (h j).1⟩,⟨avl,fun j => (h j).2.1,by intros;omega⟩,
      avr,?_,by intros;omega⟩
    intro j
    simpa only [Nat.add_assoc] using (h j).2.2
  · rintro ⟨⟨bound,guarded⟩,⟨al,pl,_⟩,⟨ar,pr,_⟩⟩
    refine ⟨(merge_avoids p q).mpr ⟨al,ar⟩,?_,?_⟩
    · intro j
      refine (valid_merge p q (I j) (m j) lo).mpr ⟨guarded j,pl j,?_⟩
      simpa only [Nat.add_assoc] using pr j
    · intro i v
      rw [unique i v]
      exact bound

private theorem fiber_count (I : Marks) (m : Modes) (cut lo k l : ℕ) :
  Nat.card {p : Words I m cut lo (k+1+l) // atIndex p.val k=0} =
    if allowed I m cut (lo+k) (lo+(k+1+l)) then
      Nat.card (Words I (descend I m (lo+k)) 0 lo k) * Nat.card (Words I m 0 (lo+k+1) l) else 0 := by
  classical
  by_cases ok : allowed I m cut (lo+k) (lo+(k+1+l))
  · rw [if_pos ok,←Nat.card_prod]
    let makeBoth (t : Words I (descend I m (lo+k)) 0 lo k × Words I m 0 (lo+k+1) l) :
        {p : Words I m cut lo (k+1+l) // atIndex p.val k=0} :=
      ⟨⟨merge t.1.val t.2.val,(accepted_merge I m cut lo _ _).mpr ⟨ok,t.1.property,t.2.property⟩⟩,merge_root _ _⟩
    have bij : Function.Bijective makeBoth := by
      constructor
      · intro a b eq
        have same := congrArg (fun p : {p : Words I m cut lo (k+1+l) // atIndex p.val k=0} => p.val.val) eq
        obtain ⟨left,right⟩ := merge_injective same
        exact Prod.ext (Subtype.ext left) (Subtype.ext right)
      · rintro ⟨⟨p,h⟩,min⟩
        obtain ⟨a,b,eq⟩ := merge_exists p h.1 min
        have props := (accepted_merge I m cut lo a b).mp (eq.symm ▸ h)
        exact ⟨⟨⟨a,props.2.1⟩,⟨b,props.2.2⟩⟩,Subtype.ext (Subtype.ext eq)⟩
    exact (Nat.card_congr (Equiv.ofBijective makeBoth bij)).symm
  · rw [if_neg ok]
    have empty : IsEmpty {p : Words I m cut lo (k+1+l) // atIndex p.val k=0} := ⟨by
      rintro ⟨⟨p,h⟩,min⟩
      obtain ⟨a,b,eq⟩ := merge_exists p h.1 min
      exact ok ((accepted_merge I m cut lo a b).mp (eq.symm ▸ h)).1⟩
    exact Nat.card_of_isEmpty

private theorem state_zero (I : Marks) (m : Modes) (cut lo : ℕ) :
    Nat.card (Words I m cut lo 0)=1 := by
  let p : Words I m cut lo 0 := ⟨1,fun i => Fin.elim0 i,?_,fun i => Fin.elim0 i⟩
  · let _ : Nonempty (Words I m cut lo 0) := ⟨p⟩
    exact Nat.card_unique
  · intro j
    exact ⟨by intro i u v li iu uv lim;omega,by intro flag i u li iu lim;omega⟩

private theorem state_step (I : Marks) (m : Modes) (cut lo n : ℕ) :
    Nat.card (Words I m cut lo (n+1)) =
    ∑ i : Fin (n+1),if allowed I m cut (lo+i.val) (lo+(n+1)) then
      Nat.card (Words I (descend I m (lo+i.val)) 0 lo i.val) *
        Nat.card (Words I m 0 (lo+i.val+1) (n-i.val)) else 0 := by
  classical
  let k (p : Words I m cut lo (n+1)) : Fin (n+1) := p.val.symm 0
  rw [Nat.card_congr (Equiv.sigmaFiberEquiv k).symm,Nat.card_sigma]
  apply Finset.sum_congr rfl
  intro i _
  have eqv : {p : Words I m cut lo (n+1) // k p=i} ≃
      {p : Words I m cut lo (n+1) // atIndex p.val i.val=0} :=
    Equiv.subtypeEquivRight (fun p => by
      rw [at_fin]
      change p.val.symm 0=i ↔ (p.val i).val=0
      constructor
      · rintro rfl
        simp
      · intro zero
        exact p.val.injective (by rw [p.val.apply_symm_apply];exact (Fin.ext zero).symm))
  rw [Nat.card_congr eqv]
  have len : n+1=i.val+1+(n-i.val) := by have := i.isLt;omega
  calc
    _=Nat.card {p : Words I m cut lo (i.val+1+(n-i.val)) // atIndex p.val i.val=0} :=
      congrArg (fun t => Nat.card {p : Words I m cut lo t // atIndex p.val i.val=0}) len
    _=_ := by rw [fiber_count,←len]


private theorem interval_correct (I : Marks) (n : ℕ) (m : Modes) (cut lo : ℕ) :
    Nat.card (Words I m cut lo n)=intervalCount I n m cut lo := by
  induction n using Nat.strong_induction_on generalizing m cut lo with
  | h n ih =>
    cases n with
    | zero => rw [state_zero,intervalCount]
    | succ n =>
      rw [state_step,intervalCount]
      apply Finset.sum_congr rfl
      intro i _
      by_cases take : allowed I m cut (lo+i.val) (lo+(n+1))
      · rw [if_pos take,if_pos take,ih _ i.isLt,ih _ (show n-i.val<n+1 by omega)]
      · simp [take]

private theorem local_val (t : Equiv.Perm (Fin b)) (i : Fin b) : values t 0 i.val=(t i).val := by
  simp [values,at_fin]

private theorem prefix_test (t : Equiv.Perm (Fin b)) (l : ℕ) :
    no231 ⟨0,l⟩ (values t 0) 0 b ↔ Avoids231Prefix t l := by
  constructor
  · intro ok i j k ij jk kl bad
    apply ok i.val j.val k.val (Nat.zero_le _) ij jk k.isLt
      ⟨Nat.zero_le _,by change i.val<l;have : i.val<k.val := lt_trans ij jk;omega⟩ ⟨Nat.zero_le _,kl⟩
    simpa only [local_val,Fin.lt_def] using bad
  · intro ok i j k _ ij jk kb _ ik bad
    let fi : Fin b := ⟨i,by omega⟩
    let fj : Fin b := ⟨j,by omega⟩
    let fk : Fin b := ⟨k,kb⟩
    apply ok fi fj fk ij jk ik.2
    change values t 0 fk.val<values t 0 fi.val ∧ values t 0 fi.val<values t 0 fj.val at bad
    simpa only [local_val,Fin.lt_def] using bad

private theorem suffix_test {u b : ℕ} (t : Equiv.Perm (Fin b)) (ub : u≤b) :
    no231 ⟨b-u,b⟩ (values t 0) 0 b ↔
    ∀ i j k : Fin u,i<j → j<k →
      ¬(t (suffixSlot ub k)<t (suffixSlot ub i) ∧ t (suffixSlot ub i)<t (suffixSlot ub j)) := by
  constructor
  · intro ok i j k ij jk bad
    let a := suffixSlot ub i
    let c := suffixSlot ub j
    let e := suffixSlot ub k
    have ac : a.val<c.val := Nat.add_lt_add_left ij (b-u)
    have ce : c.val<e.val := Nat.add_lt_add_left jk (b-u)
    apply ok a.val c.val e.val (Nat.zero_le _) ac ce e.isLt
      ⟨by change b-u≤b-u+i.val;omega,a.isLt⟩ ⟨by change b-u≤b-u+k.val;omega,e.isLt⟩
    change (t e<t a ∧ t a<t c) at bad
    simpa only [local_val,Fin.lt_def] using bad
  · intro ok i j k _ ij jk kb ik _ bad
    have base : b-u≤ i := ik.1
    let a : Fin u := ⟨i-(b-u),by omega⟩
    let c : Fin u := ⟨j-(b-u),by omega⟩
    let e : Fin u := ⟨k-(b-u),by omega⟩
    have ai : (suffixSlot ub a).val=i := by change b-u+(i-(b-u))=i;omega
    have cj : (suffixSlot ub c).val=j := by change b-u+(j-(b-u))=j;omega
    have ek : (suffixSlot ub e).val=k := by change b-u+(k-(b-u))=k;omega
    apply ok a c e (by change i-(b-u)<j-(b-u);omega) (by change j-(b-u)<k-(b-u);omega)
    rw [←ai,←cj,←ek,local_val,local_val,local_val] at bad
    exact bad


private theorem counted_iff {b u r : ℕ} (ub : u≤b) (t : Equiv.Perm (Fin b)) :
  (ShortOrder ub t ∧ Eligible t r) ↔ accepted (shortMarks b u r) (fun _ => false) r 0 t := by
  constructor
  · rintro ⟨⟨av,p,q⟩,first,nomin⟩
    refine ⟨av,?_,?_⟩
    · intro j
      rw [Nat.zero_add]
      refine ⟨?_,by simp⟩
      fin_cases j
      · exact (prefix_test t (b-u)).mpr p
      · exact (suffix_test t ub).mpr q
      · exact (prefix_test t r).mpr first
    · intro i v
      by_contra h
      exact nomin i (by omega) v
  · rintro ⟨av,full,lowest⟩
    have p := (full 0).1
    have q := (full 1).1
    have first := (full 2).1
    simp only [Nat.zero_add] at p q first lowest
    refine ⟨⟨av,(prefix_test t (b-u)).mp p,(suffix_test t ub).mp q⟩,(prefix_test t r).mp first,?_⟩
    intro i ir zero
    exact ir.not_ge (lowest i zero)

/-- The short-core coefficient s(b,u,r) can be computed by an arithmetic
recurrence on subintervals with three Boolean flags and no permutations. -/
theorem short_order_count {b u : ℕ} (ub : u≤b) (r : ℕ) :
    Nat.card (CountedOrders ub r)= intervalCount (shortMarks b u r) b (fun _ => false) r 0 := by
  let e : CountedOrders ub r ≃ Words (shortMarks b u r) (fun _ => false) r 0 b :=
    Equiv.subtypeEquivRight (counted_iff ub)
  exact (Nat.card_congr e).trans (interval_correct _ _ _ _ _)

open AllFamilies


private theorem coefficient_eq (b n : ℕ) : coefficient b n=coreCoefficient b n := by
  unfold coefficient coreCoefficient
  simp only [short_order_count]


private theorem head_eq (n : ℕ) : headCount n=headNumber n := by
  unfold headCount headNumber
  simp only [coefficient_eq]


/-- For every n, the finite integer recurrence counts exactly the
permutations of Fin n avoiding classical 312 whose square avoids 132. -/
theorem count_correct (n : ℕ) : Nat.card (GoodDeck n)=count n := by
  cases n with
  | zero => exact actual_empty
  | succ n => simpa only [count,head_eq] using AllFamilies.unrestricted_count n

end ShortMiddleDP

end OMA.S_archer_geary_unrestricted_square_132

theorem OMA.solution : type_of% @OMA.S_archer_geary_unrestricted_square_132.main := OMA.S_archer_geary_unrestricted_square_132.ShortMiddleDP.count_correct
