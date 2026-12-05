import OMAStatements.S_du_preez_admissible_tableau_count

/-!
The admissible filling count from Du Preez et al., Problem 6.8.
We split a filling at the first cell of each new height run and count the
corner-removal chains between these cells using Aitken's skew determinant.
Formalization by Hrishikesh Huilgolkar with AI assistance.
-/

namespace AdmissibleTableaux

variable {C : Type} [DecidableEq C] (before : C → C → Prop) [DecidableRel before]

theorem mem_labelOrders {s : Finset C} {xs : List C} :
    xs ∈ labelOrders before s ↔ xs.Nodup ∧ xs.toFinset = s ∧
      xs.Pairwise (fun x y => ¬ before y x) := by
  simp only [labelOrders, Finset.mem_filter, List.mem_toFinset, List.mem_permutations]
  constructor
  · rintro ⟨hp, h⟩
    exact ⟨hp.nodup_iff.mpr s.nodup_toList,
      (List.toFinset_eq_of_perm _ _ hp).trans s.toList_toFinset, h⟩
  · rintro ⟨hn, he, h⟩
    exact ⟨List.perm_of_nodup_nodup_toFinset_eq hn s.nodup_toList
      (he.trans s.toList_toFinset.symm), h⟩

/-- Cells eligible for the next label when precisely the cells in `s` remain. -/
def available (s : Finset C) : Finset C :=
  s.filter fun x => ∀ y ∈ s.erase x, ¬ before y x

private theorem cons_mem {s : Finset C} {x : C} {xs : List C} :
    x :: xs ∈ labelOrders before s ↔
      x ∈ available before s ∧ xs ∈ labelOrders before (s.erase x) := by
  simp only [mem_labelOrders, List.nodup_cons, List.toFinset_cons, List.pairwise_cons,
    available, Finset.mem_filter]
  constructor
  · rintro ⟨⟨hx, hn⟩, rfl, hall, hp⟩
    have hx' : x ∉ xs.toFinset := by simpa using hx
    simp only [Finset.erase_insert hx', Finset.mem_insert_self, true_and]
    exact ⟨fun y hy => hall y (List.mem_toFinset.mp hy), hn, hp⟩
  · rintro ⟨⟨hx, hall⟩, hn, he, hp⟩
    have hnot : x ∉ xs := by
      intro h
      have h' : x ∈ s.erase x := he ▸ List.mem_toFinset.mpr h
      exact Finset.notMem_erase _ _ h'
    refine ⟨⟨hnot, hn⟩, ?_, ?_, hp⟩
    · rw [he, Finset.insert_erase hx]
    · intro y hy
      exact hall y (he ▸ List.mem_toFinset.mpr hy)

private theorem orders_split (s : Finset C) (hs : s.Nonempty) :
    labelOrders before s = (available before s).biUnion
      (fun x => (labelOrders before (s.erase x)).image (List.cons x)) := by
  ext xs
  cases xs with
  | nil =>
    simp [mem_labelOrders, hs.ne_empty.symm]
  | cons x xs =>
    simp [cons_mem]

private theorem count_step (s : Finset C) (hs : s.Nonempty) :
    (labelOrders before s).card =
      ∑ x ∈ available before s, (labelOrders before (s.erase x)).card := by
  rw [orders_split before s hs, Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro x _
    exact Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2)
  · intro x _ y _ hxy
    apply Finset.disjoint_left.mpr
    rintro z hz hz'
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨v, _, h⟩ := Finset.mem_image.mp hz'
    exact hxy (List.cons.inj h).1.symm

namespace CellOrders
open scoped BigOperators
variable {C : Type} [DecidableEq C] (pre base : C → C → Prop)
variable [DecidableRel pre] [DecidableRel base]

theorem mem_av {s : Finset C} {x : C} : x ∈ available pre s ↔ x ∈ s ∧ ∀ y ∈ s.erase x, ¬ pre y x := by
  simp only [available, Finset.mem_filter]

/-- The unfilled set is closed upwards under the comparisons. -/
def Good (s : Finset C) := ∀ x ∈ s, ∀ y, pre x y → y ∈ s

theorem orders_empty : (labelOrders pre ∅).card = 1 := by
  have he : labelOrders pre ∅ = {[]} := by
    ext xs
    cases xs <;> simp [mem_labelOrders]
  simp [he]

theorem orders_recur (s : Finset C) (hs : s.Nonempty) :
    (labelOrders pre s).card = ∑ x ∈ available pre s, (labelOrders pre (s.erase x)).card :=
  count_step pre s hs

theorem available_diff (s t : Finset C) (ht : Good base t) :
    available base (s \ t) = (available base s).filter (· ∉ t) := by
  ext x
  simp only [available, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_erase]
  constructor
  · rintro ⟨⟨hsx,htx⟩,ha⟩
    refine ⟨⟨hsx,?_⟩,htx⟩
    rintro y ⟨hne,hy⟩ hp
    exact ha y ⟨hne,hy,fun hy' => htx (ht _ hy' _ hp)⟩ hp
  · rintro ⟨⟨hsx,ha⟩,htx⟩
    exact ⟨⟨hsx,htx⟩,fun y hy => ha y ⟨hy.1,hy.2.1⟩⟩

end CellOrders
end AdmissibleTableaux

/-! The determinant for the skew-tableau factors in manuscript 13.
Hrishikesh Huilgolkar, with AI assistance. The factorial determinant for
standard skew tableaux is Aitken's classical formula. -/
namespace AdmissibleTableaux.Aitken
open Finset Matrix
variable {p : ℕ}

private theorem invFactorial_pred (z : ℤ) :
    invFactorial (z-1) = (z:ℚ)*invFactorial z := by
  cases z with
  | ofNat n =>
    cases n with
    | zero => norm_num [invFactorial]
    | succ n =>
      have h : ((n+1:ℕ):ℤ)-1 = n := by omega
      change invFactorial (((n+1:ℕ):ℤ)-1) = (((n+1:ℕ):ℤ):ℚ)*invFactorial ((n+1:ℕ):ℤ)
      rw [h]
      simp [invFactorial,Nat.factorial_succ]
      rw [if_pos (by omega)]
      field_simp
  | negSucc n =>
    simp [invFactorial]

def tableauMatrix (x y : Fin p → ℤ) : Matrix (Fin p) (Fin p) ℚ :=
  fun i j => invFactorial (x i-y j)

def raise (y : Fin p → ℤ) (r : Fin p) : Fin p → ℤ := Function.update y r (y r+1)

private theorem entry (x y : Fin p → ℤ) (r i j : Fin p) :
    tableauMatrix x (raise y r) i j =
    (if j = r then ((x i-y j:ℤ):ℚ) else 1)*tableauMatrix x y i j := by
  by_cases h : j=r
  · subst j
    simp only [tableauMatrix,raise,Function.update_self,if_true]
    rw [show x i-(y r+1)=x i-y r-1 by omega,invFactorial_pred]
  · simp [h,tableauMatrix,raise,Function.update_of_ne]

/-- Summing the neighboring determinants multiplies the current one by the
total number of remaining unit steps. -/
theorem determinant_step (x y : Fin p → ℤ) :
    (∑ r, (tableauMatrix x (raise y r)).det) =
      ((∑ i, (x i:ℚ))-(∑ i, (y i:ℚ)))*(tableauMatrix x y).det := by
  simp only [Matrix.det_apply']
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  simp_rw [entry,Finset.prod_mul_distrib]
  simp only [Finset.prod_ite_eq',Finset.mem_univ,if_true, Int.cast_sub]
  simp_rw [←mul_assoc]
  rw [←Finset.sum_mul]
  rw [←Finset.mul_sum,Finset.sum_sub_distrib,Equiv.sum_comp σ (fun i => (x i:ℚ))]
  ring


private theorem raise_sum (y : Fin p → ℤ) (r : Fin p) :
    (∑ i, raise y r i) = (∑ i, y i)+1 := by
  have h (i : Fin p) : raise y r i = y i+(if i=r then 1 else 0) := by
    by_cases hi : i=r <;> simp [raise,Function.update,hi]
  simp [h,Finset.sum_add_distrib]

private theorem bad_step {y : Fin p → ℤ} (hy : StrictAnti y) (r : Fin p)
    (h : ¬ StrictAnti (raise y r)) : ∃ i, i ≠ r ∧ raise y r i = raise y r r := by
  change ¬ ∀ ⦃i j : Fin p⦄, i < j → raise y r j < raise y r i at h
  push Not at h
  obtain ⟨i,j,hij,hh⟩ := h
  have h0 := hy hij
  by_cases hj : j=r
  · subst j
    refine ⟨i,ne_of_lt hij,?_⟩
    simp [raise,ne_of_lt hij] at hh ⊢
    omega
  · by_cases hi : i=r
    · subst i
      simp [raise,hj] at hh
      omega
    · simp [raise,hi,hj] at hh
      omega

private theorem blocked {x y : Fin p → ℤ} (hy : StrictAnti y) (r : Fin p)
    (h : ¬StrictAnti (raise y r)) : (tableauMatrix x (raise y r)).det = 0 := by
  obtain ⟨i,hir,he⟩ := bad_step hy r h
  exact Matrix.det_zero_of_column_eq hir (fun _ => by simp only [tableauMatrix,he])

private theorem diagonal (x : Fin p → ℤ) (hx : StrictAnti x) : (tableauMatrix x x).det=1 := by
  have hh : (tableauMatrix x x).IsUpperTriangular := by
    intro i j hij
    have hl : x i < x j := hx hij
    exact if_neg (show ¬0 ≤ x i-x j by omega)
  rw [Matrix.det_of_isUpperTriangular hh]
  simp [tableauMatrix,invFactorial]

private theorem unequal_zero {x y : Fin p → ℤ} (hx : StrictAnti x) (hy : StrictAnti y)
    (hs : (∑ i, x i) = ∑ i, y i) (hne : x ≠ y) : (tableauMatrix x y).det=0 := by
  rw [Matrix.det_apply']
  apply Finset.sum_eq_zero
  intro σ _
  have bad : ∃ i : Fin p, x (σ i) < y i := by
    by_contra! h
    have eqs : ∀ i, x (σ i) = y i := by
      intro i
      by_contra hi
      have hh := Finset.sum_lt_sum (s:=Finset.univ) (fun t _ => h t)
        ⟨i,mem_univ _,lt_of_le_of_ne (h i) (Ne.symm hi)⟩
      rw [Equiv.sum_comp σ,hs] at hh
      exact lt_irrefl _ hh
    have hmono : StrictMono σ := by
      intro i j hij
      have hh := hy hij
      rw [←eqs i,←eqs j] at hh
      exact hx.lt_iff_gt.mp hh
    have he := hmono.eq_id
    apply hne
    funext i
    simpa only [show σ i = i from congrFun he i] using eqs i
  obtain ⟨i,hi⟩ := bad
  have hp : (∏ j, tableauMatrix x y (σ j) j)=0 := Finset.prod_eq_zero (mem_univ i)
    (if_neg (show ¬0 ≤ x (σ i)-y i by omega))
  rw [hp,mul_zero]

/-- Number of saturated chains of upwards unit steps inside the strict chamber.
Subtracting the row index identifies these walks with skew-tableau corner chains. -/
noncomputable def chains (x : Fin p → ℤ) : ℕ → (Fin p → ℤ) → ℕ
  | 0, y => if y=x then 1 else 0
  | n+1, y => ∑ r, if StrictAnti (raise y r) then chains x n (raise y r) else 0

theorem aitken_chains (x y : Fin p → ℤ) (n : ℕ) (hx : StrictAnti x) (hy : StrictAnti y)
    (hs : (∑ i, x i)-(∑ i, y i)=n) :
    (chains x n y:ℚ) = n.factorial * (tableauMatrix x y).det := by
  classical
  induction n generalizing y with
  | zero =>
    by_cases hxy : y=x
    · subst y; simp [chains,diagonal _ hx]
    · have hh : (∑ i, x i)=∑ i,y i := by omega
      simp [chains,hxy,unequal_zero hx hy hh (Ne.symm hxy)]
  | succ n ih =>
    have he (r : Fin p) : ((if StrictAnti (raise y r) then chains x n (raise y r) else 0 : ℕ):ℚ) =
        n.factorial*(tableauMatrix x (raise y r)).det := by
      by_cases hr : StrictAnti (raise y r)
      · rw [if_pos hr]
        exact ih _ hr (by rw [raise_sum]; omega)
      · simp [hr,blocked hy r hr]
    have hr : (∑ i, (x i:ℚ))-(∑ i, (y i:ℚ))=(n:ℚ)+1 := by exact_mod_cast hs
    simp only [chains,Nat.cast_sum,he,←Finset.mul_sum,determinant_step,hr,Nat.factorial_succ]
    push_cast
    ring

end AdmissibleTableaux.Aitken

/-! Residual column heights in bottom-aligned admissible tableaux.
Hrishikesh Huilgolkar, with AI assistance. -/

namespace AdmissibleTableaux.Residual
open CellOrders
open scoped BigOperators

variable {w : ℕ}

/-- The remaining cells are the bottom `r j` cells of column `j`. -/
def cells (h r : Fin w → ℕ) : Finset (Cell h) :=
  Finset.univ.filter fun a => h a.1 - a.2.val ≤ r a.1

@[simp] theorem mem_cells {h r : Fin w → ℕ} {a : Cell h} :
    a ∈ cells h r ↔ h a.1 - a.2.val ≤ r a.1 := by
  simp [cells]

def lower (r : Fin w → ℕ) (j : Fin w) : Fin w → ℕ :=
  Function.update r j (r j - 1)

@[simp] theorem lower_self (r : Fin w → ℕ) (j : Fin w) : lower r j j = r j - 1 := by
  simp [lower]

theorem lower_other (r : Fin w → ℕ) {i j : Fin w} (hne : i ≠ j) :
    lower r j i = r i := by simp [lower, hne]

theorem lower_le (r : Fin w → ℕ) (j : Fin w) : lower r j ≤ r := by
  intro i
  by_cases hi : i = j
  · subst i; simp
  · simp [lower_other r hi]

theorem cells_mono (h : Fin w → ℕ) {r s : Fin w → ℕ} (hrs : r ≤ s) :
    cells h r ⊆ cells h s := fun a ha => mem_cells.mpr ((mem_cells.mp ha).trans (hrs a.1))

@[simp] theorem cells_full (h : Fin w → ℕ) : cells h h = Finset.univ := by
  ext a; simp

@[simp] theorem cells_zero (h : Fin w → ℕ) : cells h 0 = ∅ := by
  ext a
  have := a.2.isLt
  simp only [mem_cells, Pi.zero_apply, Finset.notMem_empty, iff_false]
  omega

/-- A started column has residual height at least that of every column to its left. -/
def valid (h r : Fin w → ℕ) : Prop :=
  ∀ i j, i < j → r j < h j → r i ≤ r j

theorem valid_of_mono (h : Fin w → ℕ) {r : Fin w → ℕ} (hr : Monotone r) :
    valid h r := fun _ _ hij _ => hr hij.le

theorem good_cells {h r : Fin w → ℕ} (hh : Antitone h) (hr : valid h r) :
    Good (tableauBefore h) (cells h r) := by
  rintro ⟨i,a⟩ ha ⟨j,b⟩ (⟨e, hv⟩ | ⟨hij, hv | hv⟩)
  · change i = j at e
    subst j
    rw [mem_cells] at ha ⊢
    change a.val < b.val at hv
    change h i - a.val ≤ r i at ha
    change h i - b.val ≤ r i
    omega
  · change a.val = b.val at hv
    rw [mem_cells] at ha ⊢
    change h i - a.val ≤ r i at ha
    change h j - b.val ≤ r j
    have hheight : h j ≤ h i := hh hij.le
    by_contra! hbad
    have hstarted : r j < h j := by omega
    have hbound := hr i j hij hstarted
    omega
  · change h i - a.val = h j - b.val at hv
    rw [mem_cells] at ha ⊢
    change h i - a.val ≤ r i at ha
    change h j - b.val ≤ r j
    by_contra! hbad
    have hstarted : r j < h j := by omega
    have hbound := hr i j hij hstarted
    omega

/-- The next label in column `j` goes in the highest remaining cell. -/
def top (h r : Fin w → ℕ) (j : Fin w) (hp : 0 < r j) (hb : r ≤ h) : Cell h :=
  ⟨j, ⟨h j - r j, Nat.sub_lt (hp.trans_le (hb j)) hp⟩⟩

theorem top_in {h r : Fin w → ℕ} {j : Fin w} (hp : 0 < r j) (hb : r ≤ h) :
    top h r j hp hb ∈ cells h r := by
  have hj := hb j
  rw [mem_cells]
  change h j - (h j - r j) ≤ r j
  omega

theorem erase_top (h r : Fin w → ℕ) (j : Fin w) (hp : 0 < r j) (hb : r ≤ h) :
    (cells h r).erase (top h r j hp hb) = cells h (lower r j) := by
  ext a
  obtain ⟨i,x⟩ := a
  by_cases hi : i = j
  · subst i
    rw [Finset.mem_erase]
    simp only [mem_cells, lower_self]
    have he : (⟨j,x⟩ : Cell h) = top h r j hp hb ↔ x.val = h j - r j := by
      simp [top, Fin.ext_iff]
    rw [ne_eq, he]
    change (x.val ≠ h j - r j ∧ h j - x.val ≤ r j) ↔ h j - x.val ≤ r j - 1
    have hx : x.val < h j := x.isLt
    have hh : r j ≤ h j := hb j
    omega
  · simp only [Finset.mem_erase, mem_cells, lower_other _ hi]
    exact and_iff_right (fun he => hi (congrArg Sigma.fst he))

/-- Eligibility compares the residual after the removal with every column on its left. -/
def eligible (r : Fin w → ℕ) (j : Fin w) : Prop :=
  0 < r j ∧ ∀ i < j, r i < r j

instance (r : Fin w → ℕ) : DecidablePred (eligible r) := fun j => by
  unfold eligible
  infer_instance

theorem top_available {h r : Fin w → ℕ} {j : Fin w} (hp : 0 < r j)
    (hh : Antitone h) (hb : r ≤ h) :
    top h r j hp hb ∈ available (tableauBefore h) (cells h r) ↔
      eligible r j := by
  rw [mem_av]
  refine ⟨?_, ?_⟩
  · intro ha
    refine ⟨hp, fun i hij => ?_⟩
    by_contra! hle
    have hji : r j ≤ h i := (hb j).trans (hh hij.le)
    let a : Cell h := ⟨i, ⟨h i - r j, by omega⟩⟩
    have hne : a ≠ top h r j hp hb := fun e => (ne_of_lt hij) (congrArg Sigma.fst e)
    have hmem : a ∈ cells h r := by
      rw [mem_cells]
      change h i - (h i - r j) ≤ r i
      omega
    apply ha.2 a (Finset.mem_erase.mpr ⟨hne, hmem⟩)
    have hbj : r j ≤ h j := hb j
    refine Or.inr ⟨hij, Or.inr ?_⟩
    change h i - (h i - r j) = h j - (h j - r j)
    omega
  · intro he
    refine ⟨top_in hp hb, ?_⟩
    rintro ⟨i,a⟩ ha (⟨e,ha'⟩ | ⟨hij, ha' | ha'⟩)
    · have hmem := mem_cells.mp (Finset.mem_erase.mp ha).2
      change h i - a.val ≤ r i at hmem
      change i = j at e
      subst i
      have hlt : a.val < h j - r j := ha'
      have hb' : r j ≤ h j := hb j
      omega
    · have hmem := mem_cells.mp (Finset.mem_erase.mp ha).2
      change h i - a.val ≤ r i at hmem
      have hstrict := he.2 i hij
      have hheight : h j ≤ h i := hh hij.le
      change a.val = h j - r j at ha'
      have hbj : r j ≤ h j := hb j
      omega
    · have hmem := mem_cells.mp (Finset.mem_erase.mp ha).2
      change h i - a.val ≤ r i at hmem
      have hstrict := he.2 i hij
      change h i - a.val = h j - (h j - r j) at ha'
      have hbj : r j ≤ h j := hb j
      omega

theorem available_is_top {h r : Fin w → ℕ} (hb : r ≤ h) {a : Cell h}
    (ha : a ∈ available (tableauBefore h) (cells h r)) :
    ∃ hp : 0 < r a.1, a = top h r a.1 hp hb := by
  obtain ⟨i,x⟩ := a
  have hav := (mem_av _).mp ha
  have hx := x.isLt
  have hcell := mem_cells.mp hav.1
  change h i - x.val ≤ r i at hcell
  have hp : 0 < r i := by omega
  have hbound := hb i
  refine ⟨hp, ?_⟩
  by_contra hne
  have hlt : h i - r i < x.val := by
    have hval : x.val ≠ h i - r i := by
      intro e
      apply hne
      simp [top, Fin.ext_iff, e]
    omega
  exact hav.2 _ (Finset.mem_erase.mpr ⟨Ne.symm hne, top_in hp hb⟩)
    (Or.inl ⟨rfl, hlt⟩)

theorem total_lower (r : Fin w → ℕ) (j : Fin w) (hp : 0 < r j) :
    (∑ i, lower r j i) + 1 = ∑ i, r i := by
  classical
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j),
    ← Finset.sum_erase_add _ r (Finset.mem_univ j)]
  have he : ∑ i ∈ Finset.univ.erase j, lower r j i = ∑ i ∈ Finset.univ.erase j, r i :=
    Finset.sum_congr rfl fun i hi => lower_other _ (Finset.mem_erase.mp hi).1
  rw [he, lower_self]
  omega

theorem eligible_mono_lower {r : Fin w → ℕ} {j : Fin w}
    (hr : Monotone r) (he : eligible r j) : Monotone (lower r j) := by
  intro a b hab
  rcases hab.eq_or_lt with hab | hab
  · simp [hab]
  by_cases hb : b = j
  · subst b
    rw [lower_self, lower_other _ (ne_of_lt hab)]
    have := he.2 a hab
    omega
  by_cases ha : a = j
  · rw [lower_other _ hb]
    exact (lower_le _ _ _).trans (hr hab.le)
  · simpa only [lower_other _ ha, lower_other _ hb] using hr hab.le

theorem eligible_of_mono_lower {r : Fin w → ℕ} {j : Fin w}
    (hp : 0 < r j) (hr : Monotone (lower r j)) : eligible r j := by
  refine ⟨hp, fun i hi => ?_⟩
  have he := hr hi.le
  rw [lower_other _ (ne_of_lt hi), lower_self] at he
  omega

theorem top_mem_target {h a b : Fin w → ℕ} {j : Fin w} (ha : a ≤ h) (hp : 0 < a j) :
    top h a j hp ha ∈ cells h b ↔ a j ≤ b j := by
  have hh : a j ≤ h j := ha j
  rw [mem_cells]
  change h j - (h j - a j) ≤ b j ↔ a j ≤ b j
  omega

theorem cells_subset_iff {h a b : Fin w → ℕ} (ha : a ≤ h) :
    cells h a ⊆ cells h b ↔ a ≤ b := by
  refine ⟨?_, cells_mono h⟩
  intro hh j
  by_cases ha' : 0 < a j
  · exact (top_mem_target ha ha').mp (hh (top_in ha' ha))
  · change a j ≤ b j
    omega

/-- The column profile of a remaining-cell set, recovered from its highest cells. -/
def profile (h : Fin w → ℕ) (s : Finset (Cell h)) (j : Fin w) : ℕ :=
  (s.filter fun a => a.1 = j).sup fun a => h j - a.2.val

theorem profile_le (h : Fin w → ℕ) (s : Finset (Cell h)) : profile h s ≤ h :=
  fun _ => Finset.sup_le fun _ _ => Nat.sub_le _ _

theorem cells_profile {h : Fin w → ℕ} {s : Finset (Cell h)} (hs : Good (tableauBefore h) s) :
    cells h (profile h s) = s := by
  ext a
  rw [mem_cells]
  have hpos : 0 < h a.1 - a.2.val := Nat.sub_pos_of_lt a.2.isLt
  change h a.1 - a.2.val ≤ (s.filter (fun c => c.1 = a.1)).sup
    (fun c => h a.1 - c.2.val) ↔ a ∈ s
  rw [Finset.le_sup_iff hpos]
  refine ⟨?_, fun ha => ⟨a, Finset.mem_filter.mpr ⟨ha, rfl⟩, le_rfl⟩⟩
  rintro ⟨⟨i,c⟩, hc, hlevel⟩
  obtain ⟨hcs, hi⟩ := Finset.mem_filter.mp hc
  obtain ⟨j,b⟩ := a
  change i = j at hi
  subst j
  change h i - b.val ≤ h i - c.val at hlevel
  have hb : b.val < h i := b.isLt
  have hc' : c.val < h i := c.isLt
  by_cases e : c.val = b.val
  · obtain rfl : c = b := Fin.ext e
    exact hcs
  · exact hs _ hcs _ (Or.inl ⟨rfl, show c.val < b.val by omega⟩)

theorem valid_of_good_cells {h r : Fin w → ℕ} (hh : Antitone h)
    (hr : Good (tableauBefore h) (cells h r)) : valid h r := by
  intro i j hij hj
  by_contra! hbad
  have hheight : h j ≤ h i := hh hij.le
  let a : Cell h := ⟨i, ⟨h i - (r j + 1), by omega⟩⟩
  let b : Cell h := ⟨j, ⟨h j - (r j + 1), by omega⟩⟩
  have ha : a ∈ cells h r := by
    rw [mem_cells]
    change h i - (h i - (r j + 1)) ≤ r i
    omega
  have hb : tableauBefore h a b := by
    refine Or.inr ⟨hij, Or.inr ?_⟩
    change h i - (h i - (r j + 1)) = h j - (h j - (r j + 1))
    omega
  have hbad' := mem_cells.mp (hr _ ha _ hb)
  change h j - (h j - (r j + 1)) ≤ r j at hbad'
  omega

theorem sum_steps {R : Type*} [AddCommMonoid R] {h a b : Fin w → ℕ}
    (hh : Antitone h) (ha : a ≤ h) (hb : valid h b) (f : Finset (Cell h) → R) :
    (∑ z ∈ available (tableauBefore h) (cells h a \ cells h b), f ((cells h a \ cells h b).erase z)) =
    ∑ j ∈ Finset.univ.filter (fun j => eligible a j ∧ b j < a j),
      f (cells h (lower a j) \ cells h b) := by
  classical
  rw [available_diff _ _ _ (good_cells hh hb)]
  have out {z : Cell h}
      (hz : z ∈ (available (tableauBefore h) (cells h a)).filter (· ∉ cells h b)) :
      ∃ hp : 0 < a z.1, z = top h a z.1 hp ha ∧ eligible a z.1 ∧ b z.1 < a z.1 := by
    obtain ⟨hz, hnot⟩ := Finset.mem_filter.mp hz
    obtain ⟨hp, he⟩ := available_is_top ha hz
    refine ⟨hp, he, (top_available hp hh ha).mp (he ▸ hz), ?_⟩
    rw [he, top_mem_target ha hp] at hnot
    omega
  refine Finset.sum_bij (fun z _ => z.1) ?_ ?_ ?_ ?_
  · intro z hz
    obtain ⟨_, _, h₁, h₂⟩ := out hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₁, h₂⟩
  · intro z hz y hy he
    obtain ⟨_, hz', _, _⟩ := out hz
    obtain ⟨_, hy', _, _⟩ := out hy
    exact hz'.trans (by simpa [he] using hy'.symm)
  · intro j hj
    obtain ⟨_, he, hgt⟩ := Finset.mem_filter.mp hj
    refine ⟨top h a j he.1 ha, Finset.mem_filter.mpr ⟨(top_available he.1 hh ha).mpr he, ?_⟩, rfl⟩
    rw [top_mem_target ha he.1]
    omega
  · intro z hz
    obtain ⟨hp, he, _, _⟩ := out hz
    have heq := congrArg ((cells h a).erase) he
    rw [erase_top h a z.1 hp ha] at heq
    rw [← Finset.erase_sdiff_comm, heq]

end AdmissibleTableaux.Residual

/-! The Aitken skew-tableau determinant counts actual orders of the cells
between two partition stages of the admissible-tableaux problem.
Hrishikesh Huilgolkar, with AI assistance. -/

namespace AdmissibleTableaux.Residual
open CellOrders Aitken
open scoped BigOperators

variable {w : ℕ}

/-- After negation and an index shift, removing a box from left-to-right
residual heights becomes an upward unit step in a strict chamber. -/
def shifted (r : Fin w → ℕ) (i : Fin w) : ℤ :=
  -(r i : ℤ) - (i.val : ℤ)

theorem shifted_strict_iff {r : Fin w → ℕ} :
    StrictAnti (shifted r) ↔ Monotone r := by
  refine ⟨?_, ?_⟩
  · intro h
    cases w with
    | zero => intro i; exact i.elim0
    | succ n =>
      apply Fin.monotone_iff_le_succ.mpr
      intro i
      have he := h (Fin.castSucc_lt_succ (i := i))
      simp only [shifted, Fin.val_castSucc, Fin.val_succ] at he
      omega
  · intro h i j hij
    have hh := h hij.le
    have hi : i.val < j.val := hij
    simp only [shifted]
    omega

theorem shifted_lower (r : Fin w → ℕ) (j : Fin w) (hp : 0 < r j) :
    shifted (lower r j) = raise (shifted r) j := by
  funext i
  by_cases he : i = j
  · subst i
    rw [raise, Function.update_self]
    simp only [shifted, lower_self]
    omega
  · rw [raise, Function.update_of_ne he]
    simp only [shifted, lower_other _ he]

theorem shifted_injective : Function.Injective (@shifted w) := by
  intro a b h
  funext i
  have hi := congrFun h i
  simp only [shifted] at hi
  omega

private theorem chain_zero_beyond {x y : Fin w → ℤ} (n : ℕ)
    {j : Fin w} (hj : x j < y j) : chains x n y = 0 := by
  classical
  induction n generalizing y with
  | zero =>
    rw [chains, if_neg]
    intro h
    rw [h] at hj
    exact lt_irrefl _ hj
  | succ n ih =>
    rw [chains]
    apply Finset.sum_eq_zero
    intro r _
    split
    · apply ih
      by_cases hr : j = r
      · subst r
        simp only [raise, Function.update_self]
        omega
      · simpa only [raise, Function.update_of_ne hr]
    · rfl

private theorem chains_step_within {a b : Fin w → ℕ} (hab : b ≤ a) (hma : Monotone a) (n : ℕ) :
    chains (shifted b) (n+1) (shifted a) =
      ∑ j ∈ Finset.univ.filter (fun j => eligible a j ∧ b j < a j),
        chains (shifted b) n (shifted (lower a j)) := by
  classical
  rw [chains, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hgt : b j < a j
  · have hp : 0 < a j := by omega
    have he : StrictAnti (raise (shifted a) j) ↔ eligible a j := by
      rw [← shifted_lower _ _ hp, shifted_strict_iff]
      exact ⟨eligible_of_mono_lower hp, eligible_mono_lower hma⟩
    simp [he, hgt, shifted_lower _ _ hp]
  · have hEq : a j = b j := by
      have hj : b j ≤ a j := hab j
      omega
    have hlt : shifted b j < raise (shifted a) j j := by
      simp [raise, shifted, hEq]
    simp [hgt, chain_zero_beyond n hlt]

private theorem total_le {a b : Fin w → ℕ} (h : a ≤ b) :
    (∑ i, a i) ≤ ∑ i, b i :=
  Finset.sum_le_sum fun i _ => h i

private theorem eq_of_total_eq {a b : Fin w → ℕ} (h : a ≤ b)
    (he : (∑ i, a i) = ∑ i, b i) : a = b := by
  funext j
  refine (h j).antisymm ?_
  by_contra! hh
  have hlt := Finset.sum_lt_sum (s := Finset.univ) (fun i _ => h i) ⟨j, Finset.mem_univ _, hh⟩
  exact (ne_of_lt hlt) he

/-- Paths in a strict chamber enumerate exactly the legal placements between
the two given residual partitions of the prescribed shape. -/
theorem orders_eq_chains {h a b : Fin w → ℕ} (hh : Antitone h)
    (ha : a ≤ h) (hab : b ≤ a) (hma : Monotone a) (hmb : Monotone b) :
    (labelOrders (tableauBefore h) (cells h a \ cells h b)).card =
      chains (shifted b) ((∑ i, a i) - ∑ i, b i) (shifted a) := by
  classical
  generalize hn : (∑ i, a i) - (∑ i, b i) = n
  induction n generalizing a with
  | zero =>
    have he : a = b := (eq_of_total_eq hab (by have := total_le hab; omega)).symm
    subst a
    simp [chains, orders_empty]
  | succ n ih =>
    have hne : (cells h a \ cells h b).Nonempty := by
      apply Finset.sdiff_nonempty.mpr
      rw [cells_subset_iff ha]
      intro hab'
      obtain rfl : a = b := le_antisymm hab' hab
      omega
    rw [orders_recur _ _ hne, sum_steps hh ha (valid_of_mono h hmb)
      (fun s => (labelOrders (tableauBefore h) s).card),
      chains_step_within hab hma n]
    apply Finset.sum_congr rfl
    intro j hj
    obtain ⟨_, he, hj'⟩ := Finset.mem_filter.mp hj
    have hl := lower_le a j
    have hlb : b ≤ lower a j := by
      intro k
      by_cases hk : k = j
      · subst k
        change b j ≤ lower a j j
        rw [lower_self]
        omega
      · simpa [lower_other _ hk] using hab k
    have hn' : (∑ i, lower a j i) - (∑ i, b i) = n := by
      have := total_lower a j he.1
      omega
    exact ih (hl.trans ha) hlb (eligible_mono_lower hma he) hn'

theorem skewMatrix_det (a b : Fin w → ℕ) :
    (skewMatrix a b).det = (tableauMatrix (shifted b) (shifted a)).det := by
  have he : skewMatrix a b =
      Matrix.reindex Fin.revPerm Fin.revPerm (tableauMatrix (shifted b) (shifted a)).transpose := by
    ext i j
    simp only [skewMatrix, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.transpose_apply, Fin.revPerm_symm, Fin.revPerm_apply, tableauMatrix, shifted]
    congr 1
    have hi := i.isLt
    have hj := j.isLt
    simp only [Fin.val_rev]
    omega
  rw [he, Matrix.det_reindex_self, Matrix.det_transpose]

theorem orders_eq_aitken {h a b : Fin w → ℕ} (hh : Antitone h)
    (ha : a ≤ h) (hab : b ≤ a) (hma : Monotone a) (hmb : Monotone b) :
    ((labelOrders (tableauBefore h) (cells h a \ cells h b)).card : ℚ) = skewWeight a b := by
  have hs :
      (∑ i, shifted b i) - (∑ i, shifted a i) = (((∑ i, a i) - ∑ i, b i : ℕ) : ℤ) := by
    have hle := total_le hab
    simp [shifted, Finset.sum_sub_distrib, Nat.cast_sub hle]
    ring
  rw [orders_eq_chains hh ha hab hma hmb, aitken_chains _ _ _
    (shifted_strict_iff.mpr hmb) (shifted_strict_iff.mpr hma) hs, skewWeight, skewMatrix_det]

end AdmissibleTableaux.Residual

/-! The geometry of appending one equal-height column group.
Hrishikesh Huilgolkar, with AI assistance. -/

namespace AdmissibleTableaux.Residual
open CellOrders

variable {k m : ℕ}

def pivot (H : ℕ) (h : Fin k → ℕ) (hH : 0 < H) : Cell (group (m := m) H h) :=
  ⟨Fin.natAdd k (0 : Fin (m + 1)), ⟨0, by simpa [group] using hH⟩⟩

def newCells (H : ℕ) (h : Fin k → ℕ) : Finset (Cell (group (m := m) H h)) :=
  Finset.univ.filter fun x => k ≤ x.1.val

private theorem append_order {a : Fin k → ℕ} {b : Fin (m + 1) → ℕ} (R : ℕ → ℕ → Prop)
    (ha : ∀ ⦃i j⦄, i ≤ j → R (a i) (a j))
    (hb : ∀ ⦃i j⦄, i ≤ j → R (b i) (b j))
    (hc : ∀ i j, R (a i) (b j)) :
    ∀ ⦃i j⦄, i ≤ j → R (Fin.append a b i) (Fin.append a b j) := by
  intro i j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> intro hij
  · simpa only [Fin.append_left] using ha (show i ≤ j from hij)
  · simpa only [Fin.append_left, Fin.append_right] using hc i j
  · have h₁ : k + i.val ≤ j.val := hij
    exact False.elim (by have := j.isLt; omega)
  · have h₁ : k + i.val ≤ k + j.val := hij
    have h₂ : i ≤ j := show i.val ≤ j.val by omega
    simpa only [Fin.append_right] using hb h₂

theorem group_antitone {H : ℕ} {h : Fin k → ℕ} (hh : Antitone h) (hH : ∀ i, H ≤ h i) :
    Antitone (group (m := m) H h) :=
  append_order (· ≥ ·) hh (by intros; exact le_rfl) (fun i _ => hH i)

theorem group_mono {H : ℕ} {a : Fin k → ℕ} (ha : Monotone a) (hH : ∀ i, a i ≤ H) :
    Monotone (group (m := m) H a) :=
  append_order (· ≤ ·) ha (by intros; exact le_rfl) (fun i _ => hH i)

theorem group_le_group {H : ℕ} {a h : Fin k → ℕ} (ha : a ≤ h) :
    group (m := m) H a ≤ group H h := by
  intro i
  change group H a i ≤ group H h i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simpa only [group, Fin.append_left] using ha i
  · simp [group]

private theorem cons_between {H : ℕ} (i : Fin (m + 1)) :
    H - 1 ≤ Fin.cons (α := fun _ => ℕ) (H - 1) (fun _ : Fin m => H) i ∧
      Fin.cons (α := fun _ => ℕ) (H - 1) (fun _ : Fin m => H) i ≤ H := by
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

theorem enter_mono {H : ℕ} {a : Fin k → ℕ} (ha : Monotone a) (hH : ∀ i, a i < H) :
    Monotone (enter (m := m) H a) := by
  apply append_order (· ≤ ·) ha
  · intro i j hij
    revert hij
    refine Fin.cases ?_ (fun i => ?_) i
    · intro _
      simpa using (cons_between (H := H) j).1
    · refine Fin.cases ?_ (fun j => ?_) j
      · intro hij
        have he : i.val + 1 ≤ 0 := hij
        omega
      · simp
  · intro i j
    exact (show a i ≤ H - 1 from by have := hH i; omega).trans (cons_between j).1

theorem enter_le_group {H : ℕ} {h a : Fin k → ℕ} (ha : a ≤ h) :
    enter (m := m) H a ≤ group H h := by
  intro i
  change enter H a i ≤ group H h i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simpa only [enter, group, Fin.append_left] using ha i
  · simpa only [enter, group, Fin.append_right] using (cons_between (H := H) i).2

theorem pivot_forces_new {H : ℕ} {h : Fin k → ℕ} (hp : 0 < H)
    (u : Finset (Cell (group (m := m) H h))) (hu : Good (tableauBefore (group H h)) u)
    (hx : pivot H h hp ∈ u) : newCells H h ⊆ u := by
  rintro ⟨j,b⟩ hb
  have hj := (Finset.mem_filter.mp hb).2
  change k ≤ j.val at hj
  have hheight : group (m := m) H h j = H := by
    revert hj
    refine Fin.addCases ?_ (fun i _ => ?_) j
    · intro i hi
      have hh : k ≤ i.val := hi
      exact False.elim (Nat.not_le_of_lt i.isLt hh)
    · simp [group]
  let z : Cell (group (m := m) H h) := ⟨j, ⟨0, by rw [hheight]; exact hp⟩⟩
  have hz : z ∈ u := by
    by_cases he : j.val = k
    · have hj0 : j = Fin.natAdd k (0 : Fin (m + 1)) := Fin.ext (by simpa using he)
      subst j
      exact hx
    · apply hu _ hx
      exact Or.inr ⟨show k + (0 : ℕ) < j.val by omega, Or.inl rfl⟩
  by_cases he : b.val = 0
  · have hEq : (⟨j, b⟩ : Cell (group (m := m) H h)) = z := by
      simp [z, Fin.ext_iff, he]
    rwa [hEq]
  · exact hu _ hz _ (Or.inl ⟨rfl, Nat.pos_of_ne_zero he⟩)

/-- Before the new group starts, the residual is unchanged on all its columns. -/
theorem erase_pivot {H : ℕ} {h a : Fin k → ℕ} (hp : 0 < H) (ha : a ≤ h) :
    (cells (group (m := m) H h) (group H a)).erase (pivot H h hp) =
      cells (group H h) (enter H a) := by
  have hb : group (m := m) H a ≤ group H h := group_le_group ha
  let j := Fin.natAdd k (0 : Fin (m + 1))
  have hj : 0 < group H a j := by simpa [j, group] using hp
  have he : top (group H h) (group H a) j hj hb = pivot H h hp := by
    simp [top, pivot, j, group]
  rw [← he, erase_top]
  congr 1
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · have hne : i.castAdd (m + 1) ≠ j := by
      intro h
      have hh : i.val = k + 0 := congrArg Fin.val h
      have hi := i.isLt
      omega
    simp [lower_other _ hne, group, enter]
  · refine Fin.cases ?_ (fun i => ?_) i
    · simp [j, group, enter]
    · have hne : Fin.natAdd k i.succ ≠ j := by
        intro h
        have hh : k + (i.val + 1) = k + 0 := congrArg Fin.val h
        omega
      simp [lower_other _ hne, group, enter]

theorem pivot_available_iff {H : ℕ} {h a : Fin k → ℕ} (hp : 0 < H)
    (hshape : Antitone (group (m := m) H h)) (ha : a ≤ h) :
    pivot (m := m) H h hp ∈ available (tableauBefore (group H h)) (cells (group H h) (group H a)) ↔
      ∀ i, a i < H := by
  have hb : group (m := m) H a ≤ group H h := group_le_group ha
  let j := Fin.natAdd k (0 : Fin (m + 1))
  have hj : 0 < group H a j := by simpa [j, group] using hp
  have he : top (group H h) (group H a) j hj hb = pivot H h hp := by
    simp [top, pivot, j, group]
  rw [← he, top_available hj hshape hb]
  refine ⟨fun hs i => ?_, fun hs => ⟨hj, ?_⟩⟩
  · have hi : i.castAdd (m + 1) < j := show i.val < k + 0 by omega
    simpa [group, j] using hs.2 _ hi
  · intro i
    refine Fin.addCases (fun i _ => ?_) (fun i hi => ?_) i
    · simpa [group, j] using hs i
    · have hi' : k + i.val < k + 0 := hi
      exact False.elim (by omega)

def oldEmbed (H : ℕ) (h : Fin k → ℕ) : Cell h ↪ Cell (group (m := m) H h) where
  toFun x := ⟨x.1.castAdd (m + 1), x.2.cast (by simp [group])⟩
  inj' := by
    rintro ⟨i,a⟩ ⟨j,b⟩ he
    have h : i = j := Fin.ext (congrArg (fun c : Cell (group (m := m) H h) => c.1.val) he)
    subst j
    have h : a = b := Fin.ext
      (congrArg (fun c : Cell (group (m := m) H h) => c.2.val) he)
    subst b
    rfl

theorem oldEmbed_before_iff (H : ℕ) (h : Fin k → ℕ) (a b : Cell h) :
    tableauBefore (group H h) (oldEmbed (m := m) H h a) (oldEmbed H h b) ↔ tableauBefore h a b := by
  rcases a with ⟨i,a⟩
  rcases b with ⟨j,b⟩
  change ((i.castAdd (m + 1) = j.castAdd (m + 1) ∧ a.val < b.val) ∨
      (i.castAdd (m + 1) < j.castAdd (m + 1) ∧
        (a.val = b.val ∨ group H h (i.castAdd (m + 1)) - a.val =
          group H h (j.castAdd (m + 1)) - b.val))) ↔
      (i = j ∧ a.val < b.val) ∨ (i < j ∧ (a.val = b.val ∨ h i - a.val = h j - b.val))
  simp only [Fin.castAdd_inj, Fin.lt_def, Fin.val_castAdd, group, Fin.append_left]

theorem oldEmbed_sdiff {H : ℕ} {h a : Fin k → ℕ} :
    (Finset.univ \ cells h a).map (oldEmbed (m := m) H h) =
      Finset.univ \ cells (group H h) (group H a) := by
  ext z
  rcases z with ⟨j,z⟩
  revert z
  refine Fin.addCases (fun i z => ?_) (fun i z => ?_) j
  · let z' : Cell h := ⟨i, z.cast (by simp [group])⟩
    change oldEmbed H h z' ∈ _ ↔ oldEmbed H h z' ∈ _
    rw [Finset.mem_map']
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, mem_cells]
    change (¬ h i - z.val ≤ a i) ↔
      ¬ group H h (i.castAdd (m + 1)) - z.val ≤ group H a (i.castAdd (m + 1))
    simp [group]
  · constructor
    · intro hz
      obtain ⟨x, _, hx⟩ := Finset.mem_map.mp hz
      have he : x.1.val = k + i.val := congrArg (fun c : Cell (group (m := m) H h) => c.1.val) hx
      have := x.1.isLt
      omega
    · intro hz
      exfalso
      apply (Finset.mem_sdiff.mp hz).2
      rw [mem_cells]
      change group H h (Fin.natAdd k i) - z.val ≤ group H a (Fin.natAdd k i)
      simp [group]

end AdmissibleTableaux.Residual

/-! Split a deletion order at a designated cell.
Hrishikesh Huilgolkar, with AI assistance. -/

namespace AdmissibleTableaux.CellOrders
open scoped BigOperators

variable {C : Type} [DecidableEq C]
variable (pre : C → C → Prop) [DecidableRel pre]

/-- Residual sets immediately before the pivot. Every cell in `new` is still unfilled. -/
noncomputable def pivotResiduals (s t new : Finset C) (x : C) : Finset (Finset C) := by
  classical
  exact s.powerset.filter fun u => t ⊆ u ∧ Good pre u ∧ x ∈ available pre u ∧ new ⊆ u

@[simp] theorem mem_pivotResiduals {s t new u : Finset C} {x : C} :
    u ∈ pivotResiduals pre s t new x ↔
      u ⊆ s ∧ t ⊆ u ∧ Good pre u ∧ x ∈ available pre u ∧ new ⊆ u := by
  classical
  simp [pivotResiduals]

private theorem split_at_pivot {s t : Finset C} {x : C} {as bs : List C}
    (hs : Good pre s) (ht : Good pre t) (hts : t ⊆ s)
    (hl : as ++ x :: bs ∈ labelOrders pre (s \ t)) :
    let u := s \ as.toFinset
    u ⊆ s ∧ t ⊆ u ∧ Good pre u ∧ x ∈ available pre u ∧
      as ∈ labelOrders pre (s \ u) ∧ bs ∈ labelOrders pre (u.erase x \ t) := by
  dsimp
  obtain ⟨hn, he, hp⟩ := (mem_labelOrders pre).mp hl
  rw [List.toFinset_append] at he
  obtain ⟨hna, hnb, hdis⟩ := List.nodup_append'.mp hn
  obtain ⟨hpa, hpb, hcross⟩ := List.pairwise_append.mp hp
  have hleft : as.toFinset ⊆ s \ t := by
    intro y hy
    rw [← he]
    exact Finset.mem_union_left _ hy
  have hright (y : C) :
      y ∈ (x :: bs).toFinset ↔ y ∈ (s \ as.toFinset) \ t := by
    constructor
    · intro hy
      have hs' : y ∈ s \ t := he ▸ Finset.mem_union_right _ hy
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hs').1, ?_⟩,
        (Finset.mem_sdiff.mp hs').2⟩
      intro hy'
      exact List.disjoint_left.mp hdis (List.mem_toFinset.mp hy') (List.mem_toFinset.mp hy)
    · intro hy
      have hy' := Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hy).1
      have hs' : y ∈ s \ t := Finset.mem_sdiff.mpr ⟨hy'.1, (Finset.mem_sdiff.mp hy).2⟩
      rw [← he, Finset.mem_union] at hs'
      exact hs'.resolve_left hy'.2
  have hts' : t ⊆ s \ as.toFinset := by
    intro y hy
    exact Finset.mem_sdiff.mpr ⟨hts hy, fun h => (Finset.mem_sdiff.mp (hleft h)).2 hy⟩
  have hx : x ∈ (s \ as.toFinset) \ t :=
    (hright x).mp (List.mem_toFinset.mpr List.mem_cons_self)
  refine ⟨Finset.sdiff_subset, hts', ?_, (mem_av pre).mpr ⟨(Finset.mem_sdiff.mp hx).1, ?_⟩,
    (mem_labelOrders pre).mpr ⟨hna, ?_, hpa⟩, (mem_labelOrders pre).mpr ⟨hnb.of_cons, ?_, hpb.of_cons⟩⟩
  · intro y hy z hyz
    have hz := hs y (Finset.mem_sdiff.mp hy).1 z hyz
    refine Finset.mem_sdiff.mpr ⟨hz, fun hza => ?_⟩
    have hyt : y ∉ t := fun h => (Finset.mem_sdiff.mp (hleft hza)).2 (ht y h z hyz)
    have hyr := (hright y).mpr (Finset.mem_sdiff.mpr ⟨hy, hyt⟩)
    exact hcross z (List.mem_toFinset.mp hza) y (List.mem_toFinset.mp hyr) hyz
  · intro y hy hyx
    have hy' := Finset.mem_erase.mp hy
    have hyt : y ∉ t := fun h => (Finset.mem_sdiff.mp hx).2 (ht y h x hyx)
    have hyr := List.mem_toFinset.mp ((hright y).mpr (Finset.mem_sdiff.mpr ⟨hy'.2, hyt⟩))
    exact (List.pairwise_cons.mp hpb).1 y ((List.mem_cons.mp hyr).resolve_left hy'.1) hyx
  · ext y
    simp only [Finset.mem_sdiff]
    exact ⟨fun hy => ⟨(Finset.mem_sdiff.mp (hleft hy)).1, fun h => h.2 hy⟩,
      fun ⟨hy, hn⟩ => by_contra fun h => hn ⟨hy, h⟩⟩
  · have hh : (x :: bs).toFinset = (s \ as.toFinset) \ t := Finset.ext hright
    rw [List.toFinset_cons] at hh
    have hnxb : x ∉ bs.toFinset := by simpa using (List.nodup_cons.mp hnb).1
    simpa only [Finset.erase_insert hnxb, Finset.erase_sdiff_comm] using
      congrArg (fun v : Finset C => v.erase x) hh

private theorem join_at_pivot {s t u : Finset C} {x : C} {as bs : List C}
    (hus : u ⊆ s) (htu : t ⊆ u) (hu : Good pre u) (ht : Good pre t)
    (hx : x ∈ available pre u) (hxt : x ∉ t)
    (ha : as ∈ labelOrders pre (s \ u)) (hb : bs ∈ labelOrders pre (u.erase x \ t)) :
    as ++ x :: bs ∈ labelOrders pre (s \ t) := by
  obtain ⟨hna, hea, hpa⟩ := (mem_labelOrders pre).mp ha
  obtain ⟨hnb, heb, hpb⟩ := (mem_labelOrders pre).mp hb
  have hx' : x ∈ available pre (u \ t) := by
    rw [available_diff pre u t ht]
    exact Finset.mem_filter.mpr ⟨hx, hxt⟩
  have hxc := (mem_av pre).mp hx'
  have hbr : (x :: bs).toFinset = u \ t := by
    rw [List.toFinset_cons, heb, Finset.erase_sdiff_comm, Finset.insert_erase hxc.1]
  have hsep {a : C} (ham : a ∈ as) : a ∉ u :=
    (Finset.mem_sdiff.mp (hea ▸ List.mem_toFinset.mpr ham)).2
  have hrear {b : C} (hbm : b ∈ x :: bs) : b ∈ u :=
    (Finset.mem_sdiff.mp (hbr ▸ List.mem_toFinset.mpr hbm)).1
  refine (mem_labelOrders pre).mpr ⟨List.nodup_append'.mpr ⟨hna, ?_, ?_⟩, ?_,
    List.pairwise_append.mpr ⟨hpa, ?_, fun a ham b hbm hab => hsep ham (hu b (hrear hbm) a hab)⟩⟩
  · exact List.nodup_cons.mpr ⟨fun h => Finset.notMem_erase x u
      (Finset.mem_sdiff.mp (heb ▸ List.mem_toFinset.mpr h)).1, hnb⟩
  · exact List.disjoint_left.mpr (fun _ ham hbm => hsep ham (hrear hbm))
  · rw [List.toFinset_append, hea, hbr]
    ext y
    simp only [Finset.mem_union, Finset.mem_sdiff]
    by_cases hy : y ∈ u
    · simp [hy, hus hy]
    · have hyt : y ∉ t := fun h => hy (htu h)
      simp [hy, hyt]
  · refine List.pairwise_cons.mpr ⟨fun b hbm => hxc.2 b ?_, hpb⟩
    rw [← Finset.erase_sdiff_comm, ← heb]
    exact List.mem_toFinset.mpr hbm

omit [DecidableEq C] in
private theorem pivot_append_inj {x : C} {as bs cs ds : List C}
    (ha : x ∉ as) (hc : x ∉ cs) (he : as ++ x :: bs = cs ++ x :: ds) :
    as = cs ∧ bs = ds := by
  induction as generalizing cs with
  | nil =>
    cases cs with
    | nil => simpa using he
    | cons c cs =>
      have h := (List.cons.inj he).1
      exact (hc (List.mem_cons.mpr (Or.inl h))).elim
  | cons a as ih =>
    cases cs with
    | nil =>
      have h := (List.cons.inj he).1
      exact (ha (List.mem_cons.mpr (Or.inl h.symm))).elim
    | cons c cs =>
      obtain ⟨hac, he'⟩ := List.cons.inj he
      obtain ⟨hc', hb'⟩ := ih (fun h => ha (List.mem_cons_of_mem _ h))
        (fun h => hc (List.mem_cons_of_mem _ h)) he'
      exact ⟨by rw [hac, hc'], hb'⟩

private theorem pivot_not_prefix {s u : Finset C} {x : C} {as : List C}
    (hx : x ∈ available pre u) (ha : as ∈ labelOrders pre (s \ u)) : x ∉ as := by
  intro h
  have hm : x ∈ s \ u := ((mem_labelOrders pre).mp ha).2.1 ▸ List.mem_toFinset.mpr h
  exact (Finset.mem_sdiff.mp hm).2 ((mem_av pre).mp hx).1

/-- The pivot determines a unique residual set. Within that fiber, the prefix
and suffix orders can be chosen independently. -/
theorem orders_pivot_split (s t new : Finset C) (x : C)
    (hs : Good pre s) (ht : Good pre t) (hts : t ⊆ s) (hx : x ∈ s \ t)
    (hnew : ∀ u : Finset C, Good pre u → x ∈ u → new ⊆ u) :
    (labelOrders pre (s \ t)).card =
      ∑ u ∈ pivotResiduals pre s t new x,
        (labelOrders pre (s \ u)).card * (labelOrders pre (u.erase x \ t)).card := by
  classical
  let pieces (u : Finset C) := (labelOrders pre (s \ u)) ×ˢ (labelOrders pre (u.erase x \ t))
  let join (p : List C × List C) := p.1 ++ x :: p.2
  have hj : labelOrders pre (s \ t) = (pivotResiduals pre s t new x).biUnion
      (fun u => (pieces u).image join) := by
    ext xs
    constructor
    · intro hxs
      have hm : x ∈ xs := List.mem_toFinset.mp (((mem_labelOrders pre).mp hxs).2.1.symm ▸ hx)
      obtain ⟨as, bs, rfl⟩ := List.append_of_mem hm
      obtain ⟨hus, htu, hu, hav, ha, hb⟩ := split_at_pivot pre hs ht hts hxs
      exact Finset.mem_biUnion.mpr ⟨_, (mem_pivotResiduals pre).mpr
        ⟨hus, htu, hu, hav, hnew _ hu ((mem_av pre).mp hav).1⟩,
        Finset.mem_image.mpr ⟨(as, bs), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩⟩
    · intro hxs
      obtain ⟨u, hu, hxs⟩ := Finset.mem_biUnion.mp hxs
      obtain ⟨hus, htu, hu', hav, _⟩ := (mem_pivotResiduals pre).mp hu
      obtain ⟨⟨as, bs⟩, hp, rfl⟩ := Finset.mem_image.mp hxs
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp hp
      exact join_at_pivot pre hus htu hu' ht hav (Finset.mem_sdiff.mp hx).2 ha hb
  rw [hj, Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro u hu
    have hav := ((mem_pivotResiduals pre).mp hu).2.2.2.1
    rw [Finset.card_image_of_injOn, Finset.card_product]
    intro p hp q hq he
    obtain ⟨ha, hb⟩ := pivot_append_inj
      (pivot_not_prefix pre hav (Finset.mem_product.mp hp).1)
      (pivot_not_prefix pre hav (Finset.mem_product.mp hq).1) he
    exact Prod.ext ha hb
  · intro u hu v hv huv
    refine Finset.disjoint_left.mpr ?_
    intro xs hxu hxv
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hxu
    obtain ⟨q, hq, he⟩ := Finset.mem_image.mp hxv
    have hu' := (mem_pivotResiduals pre).mp hu
    have hv' := (mem_pivotResiduals pre).mp hv
    have hp' := (Finset.mem_product.mp hp).1
    have hq' := (Finset.mem_product.mp hq).1
    have hprefix := (pivot_append_inj
      (pivot_not_prefix pre hv'.2.2.2.1 hq') (pivot_not_prefix pre hu'.2.2.2.1 hp') he).1
    have hsets : s \ u = s \ v := by
      rw [← ((mem_labelOrders pre).mp hp').2.1, ← ((mem_labelOrders pre).mp hq').2.1, hprefix]
    apply huv
    ext y
    have hdiff := Finset.ext_iff.mp hsets y
    simp only [Finset.mem_sdiff] at hdiff
    constructor
    · intro hy
      by_contra hn
      exact ((hdiff.mpr ⟨hu'.1 hy, hn⟩).2) hy
    · intro hy
      by_contra hn
      exact ((hdiff.mp ⟨hv'.1 hy, hn⟩).2) hy

/-- Reindex the cells of an order by an embedding that preserves the comparisons
on the cell set in question. -/
theorem orders_equiv {D : Type} [DecidableEq D] (rel : D → D → Prop) [DecidableRel rel]
    (f : C ↪ D) (s : Finset C)
    (hf : ∀ a ∈ s, ∀ b ∈ s, rel (f a) (f b) ↔ pre a b) :
    (labelOrders rel (s.map f)).card = (labelOrders pre s).card := by
  have hmap (as : List C) : (as.map f).toFinset = as.toFinset.map f := by
    ext a
    simp only [List.mem_toFinset, List.mem_map, Finset.mem_map]
  have hlift (bs : List D) (h : ∀ b ∈ bs, b ∈ s.map f) : ∃ as : List C, as.map f = bs := by
    induction bs with
    | nil => exact ⟨[], rfl⟩
    | cons b bs ih =>
      obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp (h b List.mem_cons_self)
      obtain ⟨as, rfl⟩ := ih (fun c hc => h c (List.mem_cons_of_mem _ hc))
      exact ⟨a :: as, rfl⟩
  have hpair {as : List C} (h : as.toFinset = s) :
      (as.map f).Pairwise (fun a b => ¬ rel b a) ↔ as.Pairwise (fun a b => ¬ pre b a) := by
    rw [List.pairwise_map]
    have hm {a : C} (ha : a ∈ as) : a ∈ s := h ▸ List.mem_toFinset.mpr ha
    constructor
    · intro hp
      exact hp.imp_of_mem fun {a b} ha hb hl hr => hl ((hf b (hm hb) a (hm ha)).mpr hr)
    · intro hp
      exact hp.imp_of_mem fun {a b} ha hb hl hr => hl ((hf b (hm hb) a (hm ha)).mp hr)
  have he : labelOrders rel (s.map f) = (labelOrders pre s).image (List.map f) := by
    ext bs
    constructor
    · intro hb
      obtain ⟨hn, he, hp⟩ := (mem_labelOrders rel).mp hb
      obtain ⟨as, rfl⟩ := hlift bs (fun b hm => he ▸ List.mem_toFinset.mpr hm)
      have hs := Finset.map_injective f ((hmap as).symm.trans he)
      exact Finset.mem_image.mpr ⟨as, (mem_labelOrders pre).mpr
        ⟨(List.nodup_map_iff f.injective).mp hn, hs, (hpair hs).mp hp⟩, rfl⟩
    · intro hb
      obtain ⟨as, ha, rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨hn, hs, hp⟩ := (mem_labelOrders pre).mp ha
      exact (mem_labelOrders rel).mpr
        ⟨(List.nodup_map_iff f.injective).mpr hn, hs ▸ hmap as, (hpair hs).mpr hp⟩
  rw [he, Finset.card_image_of_injective _ (List.map_injective_iff.mpr f.injective)]


end AdmissibleTableaux.CellOrders

/-! The split at the first cell of the last equal-height column group.
Hrishikesh Huilgolkar, with AI assistance. -/

namespace AdmissibleTableaux.Residual
open CellOrders
open scoped BigOperators

variable {k m : ℕ}

@[simp] theorem mem_groupChoices {H : ℕ} {b : Fin (k + (m + 1)) → ℕ} {q : Fin k → Fin H} :
    q ∈ groupChoices H b ↔ Monotone q ∧ ∀ i, left b i ≤ (q i).val := by
  classical
  simp [groupChoices]

private theorem group_new_subset (H : ℕ) (h a : Fin k → ℕ) :
    newCells (m := m) H h ⊆ cells (group H h) (group H a) := by
  rintro ⟨j,x⟩ hx
  rw [mem_cells]
  change group H h j - x.val ≤ group H a j
  revert x hx
  refine Fin.addCases ?_ ?_ j
  · intro i x hi
    have hlt := i.isLt
    have hi' : k ≤ i.val := (Finset.mem_filter.mp hi).2
    omega
  · intro i x _
    simp [group]

private theorem profile_at_new {H : ℕ} {h : Fin k → ℕ} {s : Finset (Cell (group (m := m) H h))}
    (hp : 0 < H) (hs : Good (tableauBefore (group H h)) s) (hnew : newCells H h ⊆ s) :
    profile (group H h) s = group H (left (profile (group H h) s)) := by
  funext j
  refine Fin.addCases ?_ ?_ j
  · intro i
    simp [group, left]
  · intro i
    let c : Cell (group (m := m) H h) :=
      ⟨Fin.natAdd k i, ⟨0, by simpa [group] using hp⟩⟩
    have hc : c ∈ newCells H h := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      change k ≤ k + i.val
      omega
    have hlow := mem_cells.mp ((cells_profile hs).symm ▸ hnew hc)
    change group H h (Fin.natAdd k i) - 0 ≤ profile (group H h) s (Fin.natAdd k i) at hlow
    have hhigh : profile (group H h) s (Fin.natAdd k i) ≤ group H h (Fin.natAdd k i) :=
      profile_le _ _ _
    simp [group] at hlow hhigh ⊢
    exact le_antisymm hhigh hlow

private theorem target_le_enter {H : ℕ} {a : Fin k → ℕ} {b : Fin (k + (m + 1)) → ℕ}
    (hb : ∀ j, b j < H) (hba : left b ≤ a) : b ≤ enter H a := by
  intro i
  change b i ≤ enter H a i
  refine Fin.addCases ?_ ?_ i
  · intro i
    simpa [left, enter] using hba i
  · intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa [enter] using (show b (Fin.natAdd k (0 : Fin (m + 1))) ≤ H - 1 by
        have := hb (Fin.natAdd k (0 : Fin (m + 1))); omega)
    · have hh := hb (Fin.natAdd k i.succ)
      simp [enter]
      omega

private theorem target_le_shape {H : ℕ} {h : Fin k → ℕ} {b : Fin (k + (m + 1)) → ℕ}
    (hH : ∀ i, H < h i) (hb : ∀ j, b j < H) : b ≤ group H h := by
  intro i
  change b i ≤ group H h i
  refine Fin.addCases ?_ ?_ i
  · intro i
    simpa [group] using ((hb (i.castAdd (m + 1))).trans (hH i)).le
  · intro i
    simpa [group] using (hb (Fin.natAdd k i)).le

/-- Pivot residuals are exactly partitions of the old prefix subject to the
new height bound and to retaining the prescribed final cells. -/
private theorem candidate_residual {H : ℕ} {h : Fin k → ℕ} {b : Fin (k + (m + 1)) → ℕ}
    (hp : 0 < H) (hs : Antitone (group (m := m) H h)) (hH : ∀ i, H < h i)
    (hb : ∀ j, b j < H) {q : Fin k → Fin H} (hq : q ∈ groupChoices H b) :
    (cells (group H h) (group H (fun i => (q i).val))) ∈
      pivotResiduals (tableauBefore (group H h)) Finset.univ (cells (group H h) b)
        (newCells H h) (pivot H h hp) := by
  obtain ⟨hmon,hle⟩ := mem_groupChoices.mp hq
  have hmono : Monotone (fun i => (q i).val) := fun _ _ hi => hmon hi
  have hqbound (i : Fin k) : (q i).val < H := (q i).isLt
  have hqh : (fun i => (q i).val) ≤ h := fun i => ((hqbound i).trans (hH i)).le
  refine (mem_pivotResiduals _).mpr ⟨Finset.subset_univ _, ?_,
    good_cells hs (valid_of_mono _ (group_mono hmono fun i => (hqbound i).le)),
    (pivot_available_iff hp hs hqh).mpr hqbound, group_new_subset H h _⟩
  apply cells_mono
  intro i
  change b i ≤ group H (fun j => (q j).val) i
  refine Fin.addCases ?_ ?_ i
  · intro i
    simpa [group, left] using hle i
  · intro i
    simpa [group] using (hb (Fin.natAdd k i)).le

private theorem residual_candidate {H : ℕ} {h : Fin k → ℕ} {b : Fin (k + (m + 1)) → ℕ}
    (hp : 0 < H) (hs : Antitone (group (m := m) H h)) (hH : ∀ i, H < h i)
    {u : Finset (Cell (group (m := m) H h))}
    (hu : u ∈ pivotResiduals (tableauBefore (group H h)) Finset.univ
      (cells (group H h) b) (newCells H h) (pivot H h hp))
    (hb : ∀ j, b j < H) :
    ∃ q ∈ groupChoices H b, cells (group H h) (group H (fun i => (q i).val)) = u := by
  obtain ⟨_,ht,hu,hpiv,hnew⟩ := (mem_pivotResiduals _).mp hu
  let a := left (profile (group H h) u)
  have he : cells (group H h) (group H a) = u := by
    rw [← profile_at_new hp hu hnew, cells_profile hu]
  have hah : a ≤ h := by
    intro i
    have hh : profile (group H h) u (i.castAdd (m+1)) ≤ group H h (i.castAdd (m+1)) :=
      profile_le _ _ _
    simpa [a, left, group] using hh
  have hal : ∀ i, a i < H := (pivot_available_iff hp hs hah).mp (he.symm ▸ hpiv)
  have hval : valid (group H h) (group H a) := valid_of_good_cells hs (he.symm ▸ hu)
  let q : Fin k → Fin H := fun i => ⟨a i, hal i⟩
  refine ⟨q, mem_groupChoices.mpr ⟨?_, ?_⟩, he⟩
  · intro i j hij
    rcases hij.eq_or_lt with rfl | hj
    · exact le_rfl
    have hlt : i.castAdd (m + 1) < j.castAdd (m + 1) := hj
    have hj' : group H a (j.castAdd (m + 1)) < group H h (j.castAdd (m + 1)) := by
      simpa [group] using (hal j).trans (hH j)
    simpa [group, q] using hval _ _ hlt hj'
  · intro i
    have ht' := (cells_subset_iff (target_le_shape hH hb)).mp (he.symm ▸ ht)
    simpa [group, left, q] using ht' (i.castAdd (m+1))

/-- Split the actual order count at its forced entry to the last group,
then evaluate the remaining skew interval by Aitken's determinant. -/
theorem group_split {H : ℕ} {h : Fin k → ℕ} {b : Fin (k + (m + 1)) → ℕ}
    (hp : 0 < H) (hh : Antitone h) (hH : ∀ i, H < h i)
    (hbm : Monotone b) (hb : ∀ j, b j < H) :
    ((labelOrders (tableauBefore (group H h)) (Finset.univ \ cells (group H h) b)).card : ℚ) =
      ∑ q ∈ groupChoices H b,
        ((labelOrders (tableauBefore h) (Finset.univ \ cells h (fun i => (q i).val))).card : ℚ) *
          skewWeight (enter H (fun i => (q i).val)) b := by
  classical
  let g := group (m := m) H h
  have hga : Antitone g := group_antitone hh fun i => (hH i).le
  have hx : pivot H h hp ∈ (Finset.univ \ cells g b) := by
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [mem_cells]
    change ¬ group H h (Fin.natAdd k (0 : Fin (m + 1))) - 0 ≤ b (Fin.natAdd k (0 : Fin (m + 1)))
    simpa [group] using (Nat.not_le_of_lt (hb (Fin.natAdd k (0 : Fin (m + 1)))))
  rw [orders_pivot_split (tableauBefore g) Finset.univ (cells g b) (newCells H h) (pivot H h hp)
    (by simp [Good]) (good_cells hga (valid_of_mono g hbm)) (Finset.subset_univ _) hx
    (fun u hu hxu => pivot_forces_new hp u hu hxu), Nat.cast_sum]
  push_cast
  symm
  refine Finset.sum_bij (fun q _ => cells g (group H (fun i => (q i).val))) ?_ ?_ ?_ ?_
  · intro q hq
    exact candidate_residual hp hga hH hb hq
  · intro q hq r hr he
    have hqle : (fun i => (q i).val) ≤ h := fun i => ((q i).isLt.trans (hH i)).le
    have hrle : (fun i => (r i).val) ≤ h := fun i => ((r i).isLt.trans (hH i)).le
    have heq : group (m := m) H (fun i => (q i).val) = group H (fun i => (r i).val) := by
      exact le_antisymm ((cells_subset_iff (group_le_group hqle)).mp he.le)
        ((cells_subset_iff (group_le_group hrle)).mp he.ge)
    funext i
    apply Fin.ext
    simpa [group] using congrFun heq (i.castAdd (m + 1))
  · intro u hu
    obtain ⟨q, hq, he⟩ := residual_candidate hp hga hH hu hb
    exact ⟨q, hq, he⟩
  · intro q hq
    let a : Fin k → ℕ := fun i => (q i).val
    obtain ⟨hqm,hqb⟩ := mem_groupChoices.mp hq
    have hqa : a ≤ h := fun i => ((q i).isLt.trans (hH i)).le
    have he : (labelOrders (tableauBefore g) (Finset.univ \ cells g (group H a))).card =
        (labelOrders (tableauBefore h) (Finset.univ \ cells h a)).card := by
      rw [← oldEmbed_sdiff]
      exact orders_equiv _ _ _ _ fun a _ b _ => oldEmbed_before_iff H h a b
    rw [he, erase_pivot hp hqa]
    rw [orders_eq_aitken hga (enter_le_group hqa) (target_le_enter hb hqb)
      (enter_mono (fun _ _ hi => hqm hi) (fun i => (q i).isLt)) hbm]

end AdmissibleTableaux.Residual

/-! The sum of products of Aitken determinants for the admissible tableaux
of a Young diagram, grouped by equal column heights. Hrishikesh Huilgolkar,
with AI assistance. The counting question is Problem 6.8 of Du Preez et al. -/

namespace AdmissibleTableaux.Residual
open scoped BigOperators

namespace HeightGroups

theorem profile_properties {k : ℕ} (g : HeightGroups k) (hg : g.proper) :
    0 < g.lastHeight ∧ Antitone g.heights ∧ ∀ i, g.lastHeight ≤ g.heights i := by
  induction g with
  | rectangle H m => exact ⟨hg, fun _ _ _ => le_rfl, fun _ => le_rfl⟩
  | @append k old H m ih =>
    obtain ⟨ho,hp,hl⟩ := hg
    obtain ⟨_,ha,hmin⟩ := ih ho
    refine ⟨hp,group_antitone ha (fun i => hl.le.trans (hmin i)),?_⟩
    intro i
    change H ≤ group H old.heights i
    exact Fin.addCases (fun i => by simpa [group] using hl.le.trans (hmin i))
      (fun i => by simp [group]) i

theorem partial_fillings {k : ℕ} (g : HeightGroups k) (hg : g.proper)
    (b : Fin k → ℕ) (hbm : Monotone b) (hb : ∀ i, b i < g.lastHeight) :
    ((labelOrders (tableauBefore g.heights) (Finset.univ \ cells g.heights b)).card : ℚ) =
      g.stagedCount b := by
  classical
  induction g with
  | rectangle H m =>
    let h : Fin (m+1) → ℕ := fun _ => H
    have hmono : Monotone h := fun _ _ _ => le_rfl
    have hanti : Antitone h := fun _ _ _ => le_rfl
    have hle : b ≤ h := fun i => (hb i).le
    change ((labelOrders (tableauBefore h) (Finset.univ \ cells h b)).card : ℚ) =
      skewWeight h b
    have eq := orders_eq_aitken (h := h) (a := h) hanti le_rfl hle hmono hbm
    rw [cells_full h] at eq
    exact eq
  | @append k old H m ih =>
    obtain ⟨ho,hp,hl⟩ := hg
    obtain ⟨_,ha,hmin⟩ := old.profile_properties ho
    rw [stagedCount]
    change ((labelOrders (tableauBefore (group H old.heights))
      (Finset.univ \ cells (group H old.heights) b)).card : ℚ) = _
    rw [group_split hp ha (fun i => hl.trans_le (hmin i)) hbm hb]
    apply Finset.sum_congr rfl
    intro q hq
    have hqm : Monotone (fun i => (q i).val) := by
      have hq' := (mem_groupChoices.mp hq).1
      exact fun i j hij => hq' hij
    rw [ih ho (fun i => (q i).val) hqm (fun i => (q i).isLt.trans hl)]

/-- The number of admissible tableaux of each positive grouped shape.
The target counts actual labellings satisfying ordinary and gravity order. -/
theorem admissible_tableau_staged_formula {k : ℕ} (g : HeightGroups k) (hg : g.proper) :
    ((labelOrders (tableauBefore g.heights) Finset.univ).card : ℚ) = g.stagedCount 0 := by
  simpa using g.partial_fillings hg 0 monotone_const (fun _ => (g.profile_properties hg).1)

/-- The empty diagram has exactly one admissible tableau. -/
theorem empty_shape (h : Fin 0 → ℕ) :
    (labelOrders (tableauBefore h) Finset.univ).card = 1 := by
  have he : (Finset.univ : Finset (Cell h)) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x
    exact x.1.elim0
  rw [he,CellOrders.orders_empty]

end HeightGroups
end AdmissibleTableaux.Residual

/-! Coverage of every nonempty Young shape by the consecutive height groups
used in the staged determinant formula. Hrishikesh Huilgolkar, with AI assistance. -/

namespace AdmissibleTableaux.Residual.HeightGroups

private theorem lastHeight_eq_at_last {k : ℕ} (g : HeightGroups k) (i : Fin k)
    (hi : i.val + 1 = k) : g.lastHeight = g.heights i := by
  cases g with
  | rectangle H m => rfl
  | @append k old H m =>
    have he : i = Fin.natAdd k (Fin.last m) := by
      apply Fin.ext
      change i.val = k + m
      omega
    rw [he]
    simp only [lastHeight, heights, group, Fin.append_right]

/-- Increase the multiplicity of the rightmost group by one column. -/
private def growLast {k : ℕ} : HeightGroups k → HeightGroups (k + 1)
  | .rectangle H m => .rectangle H (m + 1)
  | .append old H m => .append old H (m + 1)

private theorem growLast_proper {k : ℕ} (g : HeightGroups k) (hg : g.proper) :
    g.growLast.proper := by
  cases g <;> exact hg

private theorem snoc_const (H n : ℕ) :
    Fin.snoc (fun _ : Fin n => H) H = fun _ => H := by
  funext i
  cases i using Fin.lastCases <;> simp

private theorem heights_growLast {k : ℕ} (g : HeightGroups k) :
    g.growLast.heights = Fin.snoc g.heights g.lastHeight := by
  cases g with
  | rectangle H m => exact (snoc_const H (m + 1)).symm
  | @append k old H m =>
    change Fin.append old.heights (fun _ : Fin (m + 1 + 1) => H) =
      Fin.snoc (Fin.append old.heights (fun _ : Fin (m + 1) => H)) H
    rw [← Fin.append_snoc, snoc_const]

private theorem heights_append_singleton {k H : ℕ} (g : HeightGroups k) :
    (g.append H 0).heights = Fin.snoc g.heights H := by
  exact Fin.append_right_eq_snoc g.heights (fun _ : Fin 1 => H)

/-- Every positive antitone height profile comes from strictly decreasing groups
of equal column height. A new column either extends the last group or starts a
singleton group. -/
theorem exists_of_antitone {w : ℕ} (h : Fin (w + 1) → ℕ) (hm : Antitone h)
    (hp : ∀ i, 0 < h i) : ∃ g : HeightGroups (w + 1), g.proper ∧ g.heights = h := by
  induction w with
  | zero =>
    refine ⟨.rectangle (h 0) 0, hp 0, ?_⟩
    funext i
    have hi : i = 0 := by
      apply Fin.ext
      have hlt := i.isLt
      change i.val = 0
      omega
    subst i
    rfl
  | succ w ih =>
    have hi : Antitone (Fin.init h) := by
      intro i j hij
      exact hm (show i.castSucc ≤ j.castSucc from hij)
    obtain ⟨g, hg, he⟩ := ih (Fin.init h) hi (fun i => hp i.castSucc)
    have hl : g.lastHeight = h (Fin.last w).castSucc := by
      rw [lastHeight_eq_at_last g (Fin.last w) rfl, he]
      rfl
    have hn : h (Fin.last (w + 1)) ≤ g.lastHeight := by
      rw [hl]
      exact hm (Fin.le_last _)
    rcases eq_or_lt_of_le hn with hsame | hlt
    · refine ⟨g.growLast, g.growLast_proper hg, ?_⟩
      rw [heights_growLast, he, ← hsame, Fin.snoc_init_self]
    · let H := h (Fin.last (w + 1))
      refine ⟨g.append H 0, ⟨hg, hp _, hlt⟩, ?_⟩
      rw [heights_append_singleton, he]
      exact Fin.snoc_init_self h

/-- The staged sum of products of Aitken determinants counts actual admissible
tableaux for every nonempty Young diagram in column-height coordinates. -/
theorem admissible_tableau_staged_formula_of_antitone {w : ℕ}
    (h : Fin (w + 1) → ℕ) (hm : Antitone h) (hp : ∀ i, 0 < h i) :
    ∃ g : HeightGroups (w + 1), g.proper ∧ g.heights = h ∧
      ((labelOrders (tableauBefore h) Finset.univ).card : ℚ) = g.stagedCount 0 := by
  obtain ⟨g, hg, he⟩ := exists_of_antitone h hm hp
  refine ⟨g, hg, he, ?_⟩
  rw [← he]
  exact g.admissible_tableau_staged_formula hg

end AdmissibleTableaux.Residual.HeightGroups

theorem OMA.solution : type_of% @OMA.S_du_preez_admissible_tableau_count.main := by
  exact ⟨fun _ g hg => g.admissible_tableau_staged_formula hg,
    fun _ h hm hp =>
      AdmissibleTableaux.Residual.HeightGroups.admissible_tableau_staged_formula_of_antitone h hm hp,
    AdmissibleTableaux.Residual.HeightGroups.empty_shape⟩
