import OMAStatements.S_elizalde_asymptotic_1_23_4_avoidance
import Mathlib

/-!
# Generating series for permutations avoiding 1–23–4
Hrishikesh Huilgolkar, with AI assistance. David Callan identified the walk
rule for actual permutations, and Sergi Elizalde asked for their precise
asymptotic behavior. The final theorem gives a multiplicative equivalent in
terms of two finite classical Touchard polynomials. R. B. Paris gives their
standard asymptotic expansion in Theorem 1 of arXiv:1606.07883.
-/

/-!
# Dyadic sums for the powered Catalan production rule

Hrishikesh Huilgolkar. Source question: https://mathoverflow.net/q/445425 .
The dyadic sum of the specified binary sequence counts actual permutations
avoiding 1-23-4 at every size. A deletion and insertion argument proves
Martin Rubey's refinement by the exact set of marked run minima. David
Callan's previously published enumeration also gives a triangular array
whose row sums have the same values (https://arxiv.org/abs/1008.2375).
-/

namespace PoweredCatalanDyadic

open Finset

/-- The value of a remaining binary word when the current height is h. -/
def value (w h : ℕ) : ℕ :=
  if hw : w = 0 then 1
  else if w % 2 = 0 then value (w / 2) (h + 1)
  else ∑ i ∈ range (h + 1), (i + 1) * value (w / 2) i
termination_by w
decreasing_by all_goals omega

@[simp] theorem value_zero (h : ℕ) : value 0 h = 1 := by
  rw [value]
  simp

theorem value_even (w h : ℕ) : value (2*w) h = value w (h+1) := by
  by_cases hw : w = 0
  · simp [hw]
  · rw [value]
    simp [hw]

theorem value_odd (w h : ℕ) :
    value (2*w+1) h = ∑ i ∈ range (h+1), (i+1)*value w i := by
  rw [value]
  simp [show (2*w+1)/2 = w by omega, show (2*w+1)%2 = 1 by omega]

theorem value_shift (k w h : ℕ) : value (2^k*w) h = value w (h+k) := by
  induction k generalizing h with
  | zero => simp
  | succ k ih =>
    rw [show 2^(k+1)*w = 2*(2^k*w) by ring, value_even, ih]
    congr 1
    omega

/-- Number whose original definition uses the two-adic valuation of its argument. -/
def binary (n : ℕ) : ℕ := value n 0

@[simp] theorem binary_zero : binary 0 = 1 := value_zero 0

theorem binary_recurrence (k w : ℕ) :
    binary (2^k*(2*w+1)) = ∑ i ∈ range (k+1), (i+1)*binary (2^i*w) := by
  simp [binary, value_shift, value_odd]

/-- A rise to h+1 has weight one; a move to i ≤ h has i+1 choices. -/
def walks : ℕ → ℕ → ℕ
  | 0, _ => 1
  | n+1, h => walks n (h+1) + ∑ i ∈ range (h+1), (i+1)*walks n i

private theorem split (f : ℕ → ℕ) (m : ℕ) :
    ∑ k ∈ range (2*m), f k =
      (∑ k ∈ range m, f (2*k)) + ∑ k ∈ range m, f (2*k+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2*(m+1) = (2*m+1)+1 by omega, sum_range_succ, sum_range_succ, ih]
    rw [sum_range_succ, sum_range_succ (f := fun k => f (2*k+1))]
    omega

theorem dyadic_all_heights (n h : ℕ) :
    ∑ w ∈ range (2^n), value w h = walks n h := by
  induction n generalizing h with
  | zero => simp [walks]
  | succ n ih =>
    rw [show 2^(n+1) = 2*(2^n) by ring, split]
    simp_rw [value_even, value_odd]
    rw [sum_comm (s := range (2^n)) (t := range (h+1))]
    simp_rw [← mul_sum, ih]
    rfl

theorem dyadic_powered_catalan (n : ℕ) :
    ∑ w ∈ range (2^n), binary w = walks n 0 := dyadic_all_heights n 0

/-- The same conclusion for any presentation of the original sequence. -/
theorem source_recurrence_implies_dyadic_sum (b : ℕ → ℕ) (b0 : b 0 = 1)
    (step : ∀ k t, b (2^k*(2*t+1)) = ∑ i ∈ range (k+1), (i+1)*b (2^i*t))
    (n h : ℕ) :
    ∑ w ∈ range (2^n), b (2^h*w) = walks n h := by
  induction n generalizing h with
  | zero => simp [walks, b0]
  | succ n ih =>
    rw [show 2^(n+1) = 2*(2^n) by ring, split]
    simp_rw [show ∀ t, 2^h*(2*t) = 2^(h+1)*t by intro t; ring, step]
    rw [sum_comm (s := range (2^n)) (t := range (h+1))]
    simp_rw [← mul_sum, ih]
    rfl

/-- Constructive production histories. A down-step to i selects a color in Fin (i+1). -/
def History : ℕ → ℕ → Type
  | 0, _ => Unit
  | n+1, h =>
    History n (h+1) ⊕ (Σ i : Fin (h+1), Fin (i.val+1) × History n i.val)

instance historyFintype (n h : ℕ) : Fintype (History n h) := by
  induction n generalizing h with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ n ih =>
    letI (k : ℕ) := ih k
    unfold History
    infer_instance

theorem history_card (n h : ℕ) : Fintype.card (History n h) = walks n h := by
  induction n generalizing h with
  | zero => change Fintype.card Unit = 1; simp
  | succ n ih =>
    rw [show Fintype.card (History (n+1) h) =
        Fintype.card (History n (h+1) ⊕ (Σ i : Fin (h+1), Fin (i.val+1) × History n i.val)) from
      Fintype.card_congr (Equiv.refl _)]
    simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin, ih]
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => (i+1)*walks n i) (h+1)]
    rfl

/-- At initial height zero, dyadic block sums are cardinalities of powered Catalan histories. -/
theorem source_dyadic_count (n : ℕ) :
    (∑ w ∈ range (2^n), binary w) = Fintype.card (History n 0) := by
  rw [history_card, dyadic_powered_catalan]

/-- The entry in row h, column j of the zero-indexed production matrix. -/
def weight (h j : ℕ) : ℕ :=
  (if j = h+1 then 1 else 0) + (if j ≤ h then j+1 else 0)

/-- Forward counts; index j here is Callan's column j+1, and n is his row n+1. -/
def row : ℕ → ℕ → ℕ
  | 0,j => if j=0 then 1 else 0
  | n+1,j => ∑ h ∈ range (n+1), row n h * weight h j

private theorem cut (f : ℕ → ℕ) (h N : ℕ) (hb : h < N) :
    (∑ j ∈ range N, if j ≤ h then f j else 0) = ∑ j ∈ range (h+1), f j := by
  rw [← sum_filter]
  congr 1
  ext j
  simp
  omega

private theorem step_weight (v : ℕ → ℕ) (h N : ℕ) (hh : h+1 < N) :
    ∑ j ∈ range N, weight h j * v j =
      v (h+1) + ∑ j ∈ range (h+1), (j+1)*v j := by
  simp only [weight, add_mul, ite_mul, one_mul, zero_mul, sum_add_distrib]
  rw [sum_ite_eq', if_pos (mem_range.mpr hh), cut _ _ _ (by omega)]
  rw [sum_add_distrib]

theorem forward_backward (n m : ℕ) :
    ∑ h ∈ range (n+1), row n h * walks m h = walks (n+m) 0 := by
  induction n generalizing m with
  | zero => simp [row]
  | succ n ih =>
    calc
      _ = ∑ j ∈ range (n+2), ∑ h ∈ range (n+1),
          row n h * (weight h j * walks m j) := by
            simp only [row, sum_mul, mul_assoc]
      _ = ∑ h ∈ range (n+1), ∑ j ∈ range (n+2),
          row n h * (weight h j * walks m j) := sum_comm
      _ = ∑ h ∈ range (n+1), row n h * walks (m+1) h := by
        apply sum_congr rfl
        intro h hh
        rw [← mul_sum, step_weight]
        · rfl
        · have := mem_range.mp hh; omega
      _ = _ := by rw [ih]; congr 1; omega

/-- The explicit last-step recurrence from the question, with zero-based row/column labels. -/
theorem row_recurrence (n j : ℕ) :
    row (n+1) j =
      (if 0 < j ∧ j ≤ n+1 then row n (j-1) else 0) +
        (j+1) * ∑ h ∈ range (n+1), if j ≤ h then row n h else 0 := by
  simp only [row, weight, mul_add, mul_ite, mul_one, mul_zero, sum_add_distrib]
  congr 1
  · cases j with
    | zero => simp
    | succ j =>
      simp
  · rw [mul_sum]
    apply sum_congr rfl
    intro h _
    split_ifs <;> simp [add_mul, mul_comm]

/-- The binary sum is exactly the row sum of the recurrence stated in MO 445425. -/
theorem dyadic_eq_callan_row (n : ℕ) :
    (∑ k ∈ range (2^n), binary k) = ∑ j ∈ range (n+1), row n j := by
  rw [dyadic_powered_catalan]
  simpa [walks] using (forward_backward n 0).symm

/-- Both sides of the original conjecture specified solely by their independent source
recurrences. The right-hand table starts in row 1, column 1 (indices 0,0 below). -/
theorem question_445425 (b : ℕ → ℕ) (u : ℕ → ℕ → ℕ)
    (b0 : b 0 = 1)
    (bs : ∀ k t, b (2^k*(2*t+1)) = ∑ i ∈ range (k+1), (i+1)*b (2^i*t))
    (u0 : ∀ j, u 0 j = if j=0 then 1 else 0)
    (us : ∀ n j, u (n+1) j =
      (if 0 < j ∧ j ≤ n+1 then u n (j-1) else 0) +
        (j+1) * ∑ h ∈ range (n+1), if j ≤ h then u n h else 0)
    (n : ℕ) :
    (∑ k ∈ range (2^n), b k) = ∑ j ∈ range (n+1), u n j := by
  have agree (m j : ℕ) : u m j = row m j := by
    induction m generalizing j with
    | zero => exact u0 j
    | succ m ih => rw [us, row_recurrence]; simp_rw [ih]
  simp_rw [agree]
  calc
    _ = walks n 0 := by simpa using source_recurrence_implies_dyadic_sum b b0 bs n 0
    _ = _ := by simpa [walks] using (forward_backward n 0).symm



/-- An equivalent local test for a permutation, independent of the recurrences. -/
theorem avoids_iff_extremal_ascents {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Avoids π ↔ ∀ j k : Fin n, k.val = j.val+1 → π j < π k →
      (∀ i : Fin n, i < j → π j ≤ π i) ∨ (∀ l : Fin n, k < l → π l ≤ π k) := by
  constructor
  · intro h j k hjk hπ
    by_cases left : ∀ i : Fin n, i < j → π j ≤ π i
    · exact Or.inl left
    · push Not at left
      obtain ⟨i,hij,hi⟩ := left
      right
      intro l hkl
      by_contra! hl
      exact h ⟨i,j,k,l,hij,hjk,hkl,hi,hπ,hl⟩
  · intro h ⟨i,j,k,l,hij,hjk,hkl,hi,hπ,hl⟩
    rcases h j k hjk hπ with left | right
    · exact (not_lt_of_ge (left i hij)) hi
    · exact (not_lt_of_ge (right l hkl)) hl



/-- This named proposition is the external Callan enumeration, so its status is visible
in the hypotheses of the permutation-count corollary. -/
def CallanEnumeration : Prop :=
  ∀ n : ℕ, avoidanceCount (n+1) = ∑ j ∈ range (n+1), row n j

theorem permutation_form_of_question (callan : CallanEnumeration) (n : ℕ) :
    (∑ k ∈ range (2^n), binary k) = avoidanceCount (n+1) :=
  (dyadic_eq_callan_row n).trans (callan n).symm

/-- Marks are indexed by positions. Their values give Rubey's subset of labels. -/
def RunStart {n : ℕ} (π : Equiv.Perm (Fin n)) (j : Fin n) : Prop :=
  ∀ i : Fin n, i.val+1=j.val → π j < π i

def Marked {n : ℕ} (π : Equiv.Perm (Fin n)) (j : Fin n) : Prop :=
  RunStart π j ∧ ∃ l : Fin n, j < l ∧ π j < π l

def RightMaximum {n : ℕ} (π : Equiv.Perm (Fin n)) (j : Fin n) : Prop :=
  ∀ l : Fin n, j < l → π l ≤ π j

theorem unmarked_start {n : ℕ} {π : Equiv.Perm (Fin n)} {j : Fin n}
    (hstart : RunStart π j) (h : ¬ Marked π j) : RightMaximum π j := by
  intro l hl
  exact le_of_not_gt (fun hgt => h ⟨hstart,l,hl,hgt⟩)

theorem starts_or_preceded_by_ascent {n : ℕ} (π : Equiv.Perm (Fin n)) (j : Fin n) :
    RunStart π j ∨ ∃ i : Fin n, i.val+1=j.val ∧ π i < π j := by
  by_cases hs : RunStart π j
  · exact Or.inl hs
  · unfold RunStart at hs
    push Not at hs
    obtain ⟨i,hij,hle⟩ := hs
    exact Or.inr ⟨i,hij,lt_of_le_of_ne hle fun he => by
      have := congrArg Fin.val (π.injective he)
      omega⟩

theorem unmarked_ascent_ends_at_maximum {n : ℕ} {π : Equiv.Perm (Fin n)}
    (ha : Avoids π) {j k : Fin n} (hjk : k.val=j.val+1) (hπ : π j < π k)
    (hu : ¬ Marked π j) : RightMaximum π k := by
  rcases starts_or_preceded_by_ascent π j with hs | ⟨i,hij,hi⟩
  · exact False.elim (hu ⟨hs,k,show j.val < k.val by omega,hπ⟩)
  · rcases (avoids_iff_extremal_ascents π).mp ha j k hjk hπ with he | he
    · exact False.elim (not_lt_of_ge (he i (show i.val < j.val by omega)) hi)
    · exact he

theorem adjacent_unmarked_end_at_maximum {n : ℕ} {π : Equiv.Perm (Fin n)}
    (ha : Avoids π) {j k : Fin n} (hjk : k.val=j.val+1)
    (hj : ¬ Marked π j) (hk : ¬ Marked π k) : RightMaximum π k := by
  rcases lt_trichotomy (π j) (π k) with h | h | h
  · exact unmarked_ascent_ends_at_maximum ha hjk h hj
  · have := congrArg Fin.val (π.injective h)
    omega
  · apply unmarked_start _ hk
    intro i hi
    have hpos : i=j := Fin.ext (by omega)
    rwa [hpos]

theorem unmarked_first_is_largest {n : ℕ} (π : Equiv.Perm (Fin (n+1)))
    (h : ¬ Marked π 0) : π 0=Fin.last n := by
  have hm := unmarked_start (π:=π) (j:=0) (by intro i hi; simp at hi) h
  let p := π.symm (Fin.last n)
  have hp : π p = Fin.last n := π.apply_symm_apply _
  by_cases hz : p=0
  · rwa [hz] at hp
  · exact le_antisymm (Fin.le_last _) (hp ▸ hm p (Fin.pos_iff_ne_zero.mpr hz))

theorem empty_marked_iff_decreasing {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (∀ j, ¬ Marked π j) ↔ StrictAnti π := by
  constructor
  · intro hu
    have hr (d : ℕ) : ∀ j : Fin n, j.val=d → RightMaximum π j := by
      induction d using Nat.strong_induction_on with
      | h d ih =>
        intro j hd
        apply unmarked_start _ (hu j)
        intro i hij
        have hlt : i<j := by change i.val < j.val; omega
        exact lt_of_le_of_ne (ih i.val (by omega) i rfl j hlt)
          (fun he => hlt.ne (π.injective he).symm)
    intro j k hjk
    exact lt_of_le_of_ne (hr j.val j rfl k hjk) (fun he => hjk.ne (π.injective he).symm)
  · rintro h j ⟨_,l,hjl,hπ⟩
    exact (not_lt_of_ge (h hjl).le) hπ

/-- Prepending the largest card keeps the old relative order. -/
def frontMax {n : ℕ} (π : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n+1)) where
  toFun := Fin.cases (Fin.last n) (fun j => (π j).castSucc)
  invFun := Fin.lastCases 0 (fun j => (π.symm j).succ)
  left_inv j := by
    cases j using Fin.cases <;> simp
  right_inv j := by
    cases j using Fin.lastCases <;> simp

@[simp] theorem frontMax_zero {n : ℕ} (π : Equiv.Perm (Fin n)) :
    frontMax π 0 = Fin.last n := rfl

@[simp] theorem frontMax_succ {n : ℕ} (π : Equiv.Perm (Fin n)) (j : Fin n) :
    frontMax π j.succ = (π j).castSucc := rfl

theorem frontMax_runStart {n : ℕ} (π : Equiv.Perm (Fin n)) (j : Fin n) :
    RunStart (frontMax π) j.succ ↔ RunStart π j := by
  constructor
  · intro h i hi
    exact h i.succ (by simp; omega)
  · intro h i
    refine Fin.cases (fun _ => Fin.castSucc_lt_last _) (fun k hk => ?_) i
    exact h k (by simp at hk; omega)

theorem frontMax_marked {n : ℕ} (π : Equiv.Perm (Fin n)) (j : Fin n) :
    Marked (frontMax π) j.succ ↔ Marked π j := by
  unfold Marked
  rw [frontMax_runStart]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨l,hl,hπ⟩
    obtain ⟨k,rfl⟩ := Fin.exists_succ_eq_of_ne_zero (x:=l)
      (fun hz => (Fin.not_lt_zero _ (hz ▸ hl)))
    exact ⟨k,Fin.succ_lt_succ_iff.mp hl,hπ⟩
  · rintro ⟨k,hk,hπ⟩
    exact ⟨k.succ,Fin.succ_lt_succ_iff.mpr hk,hπ⟩

theorem frontMax_avoids {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Avoids (frontMax π) ↔ Avoids π := by
  constructor
  · rintro h ⟨i,j,k,l,hij,hjk,hkl,hi,hj,hk⟩
    exact h ⟨i.succ,j.succ,k.succ,l.succ,Fin.succ_lt_succ_iff.mpr hij,
      by simp; omega,Fin.succ_lt_succ_iff.mpr hkl,hi,hj,hk⟩
  · rintro h ⟨i,j,k,l,hij,hjk,hkl,hi,hj,hk⟩
    have hpos : i≠0 := by
      rintro rfl
      exact not_lt_of_ge (Fin.le_last _) hi
    obtain ⟨i,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hpos
    obtain ⟨j,rfl⟩ := Fin.exists_succ_eq_of_ne_zero (x:=j)
      (fun hz => Fin.not_lt_zero _ (hz ▸ hij))
    have hposk : k≠0 := by intro hk0; subst k; simp at hjk
    obtain ⟨k,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hposk
    obtain ⟨l,rfl⟩ := Fin.exists_succ_eq_of_ne_zero (x:=l)
      (fun hz => Fin.not_lt_zero _ (hz ▸ hkl))
    exact h ⟨i,j,k,l,Fin.succ_lt_succ_iff.mp hij,by simp at hjk; omega,
      Fin.succ_lt_succ_iff.mp hkl,hi,hj,hk⟩

theorem empty_marked_iff_reverse {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (∀ j, ¬ Marked π j) ↔ π=Fin.revPerm := by
  rw [empty_marked_iff_decreasing]
  constructor
  · intro h
    have hid := (Fin.rev_strictAnti.comp h).eq_id
    apply Equiv.ext
    intro i
    have hi := congrFun hid i
    change (π i).rev=i at hi
    simpa using congrArg Fin.rev hi
  · rintro rfl
    exact Fin.rev_strictAnti

theorem frontMax_injective (n : ℕ) : Function.Injective (@frontMax n) := by
  intro π σ he
  apply Equiv.ext
  intro i
  exact Fin.ext (congrArg (fun g : Equiv.Perm (Fin (n+1)) => (g i.succ).val) he)

theorem exists_unique_frontMax {n : ℕ} (ρ : Equiv.Perm (Fin (n+1))) (hρ : ρ 0=Fin.last n) :
    ∃! π : Equiv.Perm (Fin n), frontMax π=ρ := by
  have small (j : Fin n) : (ρ j.succ).val < n := by
    have hne : ρ j.succ ≠ Fin.last n :=
      fun he => j.succ_ne_zero (ρ.injective (he.trans hρ.symm))
    have hlt := lt_of_le_of_ne (Fin.le_last _) hne
    exact hlt
  let lower (j : Fin n) : Fin n := ⟨(ρ j.succ).val,small j⟩
  have hinj : Function.Injective lower := by
    intro i j he
    have hh : ρ i.succ=ρ j.succ := Fin.ext (congrArg (fun v : Fin n => v.val) he)
    exact Fin.succ_injective _ (ρ.injective hh)
  let π := Equiv.ofBijective lower (Finite.injective_iff_bijective.mp hinj)
  have hex : frontMax π=ρ := by
    apply Equiv.ext
    intro j
    cases j using Fin.cases with
    | zero => exact hρ.symm
    | succ j => exact Fin.ext rfl
  exact ⟨π,hex,fun σ hσ => frontMax_injective n (hσ.trans hex.symm)⟩

noncomputable def markedValues {n : ℕ} (π : Equiv.Perm (Fin n)) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun v => Marked π (π.symm v)

@[simp] theorem mem_markedValues {n : ℕ} (π : Equiv.Perm (Fin n)) (v : Fin n) :
    v ∈ markedValues π ↔ Marked π (π.symm v) := by classical simp [markedValues]

theorem markedValues_frontMax {n : ℕ} (π : Equiv.Perm (Fin n)) :
    markedValues (frontMax π) = (markedValues π).map Fin.castSuccEmb := by
  ext v
  cases v using Fin.lastCases with
  | last =>
    rw [mem_markedValues]
    have hi : (frontMax π).symm (Fin.last n)=0 := (frontMax π).injective (by simp)
    rw [hi]
    have hnot : ¬ Marked (frontMax π) 0 := by
      rintro ⟨_,l,_,hl⟩
      exact not_lt_of_ge (Fin.le_last _) hl
    simp [hnot,Finset.mem_map]
  | cast j =>
    have hi : (frontMax π).symm j.castSucc=(π.symm j).succ :=
      (frontMax π).injective (by simp)
    simp [Finset.mem_map,hi,frontMax_marked]

theorem empty_marked_count (n : ℕ) :
    Nat.card {π : Equiv.Perm (Fin n) // Avoids π ∧ markedValues π=∅}=1 := by
  have eqq (π : Equiv.Perm (Fin n)) : markedValues π=∅ ↔ π=Fin.revPerm := by
    rw [← empty_marked_iff_reverse,Finset.eq_empty_iff_forall_notMem]
    constructor
    · intro h j hj
      apply h (π j)
      simpa using hj
    · intro h v hv
      exact h _ ((mem_markedValues π v).mp hv)
  let ρ : Equiv.Perm (Fin n) := Fin.revPerm
  have hgood : Avoids ρ := by
    rintro ⟨i,j,_,_,hij,_,_,hi,_,_⟩
    exact (not_lt_of_ge (Fin.rev_strictAnti hij).le) hi
  let e : {π : Equiv.Perm (Fin n) // Avoids π ∧ markedValues π=∅} ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => ⟨ρ,hgood,(eqq ρ).mpr rfl⟩
      left_inv := fun π => Subtype.ext ((eqq π.val).mp π.property.2).symm
      right_inv := fun _ => rfl }
  simpa using Nat.card_congr e

abbrev MarkClass {n : ℕ} (S : Finset (Fin n)) :=
  {π : Equiv.Perm (Fin n) // Avoids π ∧ markedValues π=S}

abbrev LeadingLargest {n : ℕ} (S : Finset (Fin n)) :=
  {ρ : Equiv.Perm (Fin (n+1)) // Avoids ρ ∧ markedValues ρ=S.map Fin.castSuccEmb ∧
    ρ 0=Fin.last n}

/-- The first term in the deletion recurrence preserves the exact set of marked
labels. Both sides count actual permutations. -/
noncomputable def frontMaxEquiv {n : ℕ} (S : Finset (Fin n)) :
    MarkClass S ≃ LeadingLargest S := by
  let f : MarkClass S → LeadingLargest S := fun π =>
    ⟨frontMax π.val,(frontMax_avoids π.val).mpr π.property.1,
      by rw [markedValues_frontMax,π.property.2],rfl⟩
  apply Equiv.ofBijective f
  constructor
  · intro x y he
    exact Subtype.ext (frontMax_injective n (congrArg Subtype.val he))
  · intro ρ
    obtain ⟨π,hπ,_⟩ := exists_unique_frontMax ρ.val ρ.property.2.2
    have ha : Avoids π := (frontMax_avoids π).mp (hπ ▸ ρ.property.1)
    have hm : (markedValues π).map Fin.castSuccEmb = S.map Fin.castSuccEmb := by
      rw [←markedValues_frontMax,hπ,ρ.property.2.1]
    refine ⟨⟨π,ha,?_⟩,Subtype.ext hπ⟩
    exact Finset.map_injective Fin.castSuccEmb hm

theorem leading_largest_count {n : ℕ} (S : Finset (Fin n)) :
    Nat.card (LeadingLargest S)=Nat.card (MarkClass S) := (Nat.card_congr (frontMaxEquiv S)).symm

/-- Insert the specified value at the specified place and relabel the other
positions and values in increasing order. -/
def insertCard {n : ℕ} (p v : Fin (n+1)) (π : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (n+1)) where
  toFun := p.insertNth v (fun i => v.succAbove (π i))
  invFun := v.insertNth p (fun i => p.succAbove (π.symm i))
  left_inv i := by
    by_cases hi : i=p
    · subst i
      simp
    · obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hi
      simp
  right_inv i := by
    by_cases hi : i=v
    · subst i
      simp
    · obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hi
      simp

@[simp] theorem insertCard_at {n : ℕ} (p v : Fin (n+1)) (π : Equiv.Perm (Fin n)) :
    insertCard p v π p=v := by simp [insertCard]

@[simp] theorem insertCard_other {n : ℕ} (p v : Fin (n+1)) (π : Equiv.Perm (Fin n)) (j : Fin n) :
    insertCard p v π (p.succAbove j)=v.succAbove (π j) := by simp [insertCard]

theorem insertCard_order {n : ℕ} (p v : Fin (n+1)) (π : Equiv.Perm (Fin n)) (i j : Fin n) :
    insertCard p v π (p.succAbove i) < insertCard p v π (p.succAbove j) ↔ π i < π j := by
  simp [Fin.succAbove_lt_succAbove_iff]

theorem insertCard_injective {n : ℕ} (p v : Fin (n+1)) :
    Function.Injective (insertCard p v) := by
  intro π σ he
  apply Equiv.ext
  intro j
  have hh := congrArg (fun g : Equiv.Perm (Fin (n+1)) => g (p.succAbove j)) he
  simpa using hh

theorem exists_unique_delete {n : ℕ} (p : Fin (n+1)) (ρ : Equiv.Perm (Fin (n+1))) :
    ∃! π : Equiv.Perm (Fin n), insertCard p (ρ p) π=ρ := by
  classical
  let v := ρ p
  have other (j : Fin n) : ρ (p.succAbove j) ≠ v :=
    fun he => Fin.succAbove_ne p j (ρ.injective he)
  let lower (j : Fin n) := (Fin.exists_succAbove_eq (other j)).choose
  have lift (j : Fin n) : v.succAbove (lower j)=ρ (p.succAbove j) :=
    (Fin.exists_succAbove_eq (other j)).choose_spec
  have hinj : Function.Injective lower := by
    intro i j he
    have hs := congrArg v.succAbove he
    rw [lift,lift] at hs
    exact p.succAbove_right_injective (ρ.injective hs)
  let π := Equiv.ofBijective lower (Finite.injective_iff_bijective.mp hinj)
  have hex : insertCard p v π=ρ := by
    apply Equiv.ext
    intro i
    by_cases hi : i=p
    · subst i
      exact insertCard_at p v π
    · obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hi
      rw [insertCard_other]
      exact lift j
  exact ⟨π,hex,fun σ hσ => insertCard_injective p v (hσ.trans hex.symm)⟩

/-- Witnesses record the old four chosen positions as well as the adjacency
between the two middle positions. -/
def Witness {n : ℕ} (π : Equiv.Perm (Fin n)) (i j k l : Fin n) : Prop :=
  i<j ∧ k.val=j.val+1 ∧ k<l ∧ π i<π j ∧ π j<π k ∧ π k<π l

theorem adjacent_before_skipping {n : ℕ} {p : Fin (n+1)} {j k : Fin n}
    (h : (p.succAbove k).val=(p.succAbove j).val+1) : k.val=j.val+1 := by
  have hjk : j<k := Fin.succAbove_lt_succAbove_iff.mp (show
    (p.succAbove j).val < (p.succAbove k).val by omega)
  change j.val<k.val at hjk
  by_cases hj : j.castSucc < p <;> by_cases hk : k.castSucc < p <;>
    simp only [Fin.succAbove,hj,hk,if_true,if_false,Fin.val_castSucc,Fin.val_succ] at h
  all_goals simp only [Fin.lt_def,Fin.val_castSucc] at hj hk
  all_goals omega

theorem projected_witness {n : ℕ} {p v : Fin (n+1)} {π : Equiv.Perm (Fin n)}
    {i j k l : Fin n} (hw : Witness (insertCard p v π) (p.succAbove i) (p.succAbove j)
        (p.succAbove k) (p.succAbove l)) : Witness π i j k l := by
  obtain ⟨hij,hjk,hkl,hi,hj,hk⟩ := hw
  exact ⟨Fin.succAbove_lt_succAbove_iff.mp hij,adjacent_before_skipping hjk,
    Fin.succAbove_lt_succAbove_iff.mp hkl,(insertCard_order p v π i j).mp hi,
    (insertCard_order p v π j k).mp hj,(insertCard_order p v π k l).mp hk⟩

theorem insertion_witness_meets_card {n : ℕ} {π : Equiv.Perm (Fin n)} (ha : Avoids π)
    (p v : Fin (n+1)) {i j k l : Fin (n+1)} (hw : Witness (insertCard p v π) i j k l) :
    i=p ∨ j=p ∨ k=p ∨ l=p := by
  by_contra! hs
  obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq hs.1
  obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hs.2.1
  obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hs.2.2.1
  obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq hs.2.2.2
  exact ha ⟨i,j,k,l,projected_witness hw⟩

theorem avoids_insertCard_iff {n : ℕ} {π : Equiv.Perm (Fin n)} (ha : Avoids π)
    (p v : Fin (n+1)) :
    Avoids (insertCard p v π) ↔
      ∀ i j k l, (i=p ∨ j=p ∨ k=p ∨ l=p) → ¬ Witness (insertCard p v π) i j k l := by
  constructor
  · intro h i j k l _ hw
    exact h ⟨i,j,k,l,hw⟩
  · rintro h ⟨i,j,k,l,hw⟩
    exact h i j k l (insertion_witness_meets_card ha p v hw) hw

/-- Sufficient conditions for the marked-card insertion in the first case of
the recurrence. A larger card is still present later. A predecessor, when
present, descends to the new card. If the new card starts an ascent, that
ascent cannot be the middle of a forbidden quartet. -/
theorem avoids_marked_insertion {n : ℕ} (π : Equiv.Perm (Fin n)) (ha : Avoids π)
    (p v : Fin (n+1))
    (high : ∀ j, v < v.succAbove (π j) → ¬ Marked π j)
    (later : ∃ z, p < z ∧ v < insertCard p v π z)
    (before : ∀ j : Fin (n+1), j.val+1=p.val → v < insertCard p v π j)
    (after : p=0 ∨ ∀ k : Fin (n+1), k.val=p.val+1 →
      v < insertCard p v π k → RightMaximum (insertCard p v π) k) :
    Avoids (insertCard p v π) := by
  rintro ⟨i,j,k,l,hij,hjk,hkl,hi,hj,hk⟩
  have hjk' : j<k := by change j.val<k.val; omega
  have hw : Witness (insertCard p v π) i j k l := ⟨hij,hjk,hkl,hi,hj,hk⟩
  rcases insertion_witness_meets_card ha p v hw with rfl | rfl | rfl | rfl
  · obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hij.ne.symm
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq (lt_trans hij hjk').ne.symm
    obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq (lt_trans (lt_trans hij hjk') hkl).ne.symm
    have hu := high j (by simpa using hi)
    have hm := unmarked_ascent_ends_at_maximum ha (adjacent_before_skipping hjk)
      ((insertCard_order _ _ _ _ _).mp hj) hu
    exact (not_lt_of_ge (hm l (Fin.succAbove_lt_succAbove_iff.mp hkl)))
      ((insertCard_order _ _ _ _ _).mp hk)
  · rcases after with h0 | ht
    · exact Fin.not_lt_zero i (h0 ▸ hij)
    · exact not_lt_of_ge (ht k hjk (by simpa using hj) l hkl) hk
  · exact not_lt_of_ge (before j hjk.symm).le (by simpa using hj)
  · obtain ⟨z,hz,hvz⟩ := later
    have hw' : Witness (insertCard l v π) i j k z :=
      ⟨hij,hjk,lt_trans hkl hz,hi,hj,lt_trans hk (by simpa using hvz)⟩
    rcases insertion_witness_meets_card ha l v hw' with h | h | h | h
    · exact (lt_trans (lt_trans hij hjk') hkl).ne h
    · exact (lt_trans hjk' hkl).ne h
    · exact hkl.ne h
    · exact hz.ne' h

theorem old_larger_later {n : ℕ} (π : Equiv.Perm (Fin n)) (p v : Fin (n+1))
    (later : ∃ z, p < z ∧ v < insertCard p v π z) (j : Fin n) :
    (∃ l, p.succAbove j < l ∧ insertCard p v π (p.succAbove j) < insertCard p v π l) ↔
      ∃ l, j<l ∧ π j<π l := by
  constructor
  · rintro ⟨l,hl,hv⟩
    have aux (t : Fin (n+1)) (ht : t≠p) (hjt : p.succAbove j<t)
        (hπ : insertCard p v π (p.succAbove j) < insertCard p v π t) :
        ∃ t, j<t ∧ π j<π t := by
      obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq ht
      exact ⟨k,Fin.succAbove_lt_succAbove_iff.mp hjt,(insertCard_order p v π j k).mp hπ⟩
    by_cases hp : l=p
    · subst l
      obtain ⟨z,hz,hvz⟩ := later
      exact aux z hz.ne' (lt_trans hl hz) (lt_trans hv (by simpa using hvz))
    · exact aux l hp hl hv
  · rintro ⟨l,hl,hv⟩
    exact ⟨p.succAbove l,Fin.succAbove_lt_succAbove_iff.mpr hl,(insertCard_order p v π j l).mpr hv⟩

theorem adjacency_across_gap {n : ℕ} (p : Fin (n+1)) {i j : Fin n}
    (hij : i.val+1=j.val) :
    (p.succAbove i).val+1=(p.succAbove j).val ∨
      ((p.succAbove i).val+1=p.val ∧ p.val+1=(p.succAbove j).val) := by
  by_cases hi : i.castSucc<p <;> by_cases hj : j.castSucc<p <;>
    simp only [Fin.succAbove,hi,hj,if_true,if_false,Fin.val_castSucc,Fin.val_succ]
  all_goals simp only [Fin.lt_def,Fin.val_castSucc] at hi hj
  all_goals omega

theorem runStart_off_gap {n : ℕ} (π : Equiv.Perm (Fin n)) (p v : Fin (n+1))
    (j : Fin n) (hgap : p.val+1≠(p.succAbove j).val) :
    RunStart (insertCard p v π) (p.succAbove j) ↔ RunStart π j := by
  constructor
  · intro h i hij
    rcases adjacency_across_gap p hij with hh | hh
    · exact (insertCard_order p v π j i).mp (h _ hh)
    · exact False.elim (hgap hh.2)
  · intro h k hkj
    have hne : k≠p := fun he => hgap (he ▸ hkj)
    obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq hne
    exact (insertCard_order p v π j i).mpr (h i (adjacent_before_skipping hkj.symm).symm)

theorem marked_off_gap {n : ℕ} (π : Equiv.Perm (Fin n)) (p v : Fin (n+1))
    (later : ∃ z, p < z ∧ v < insertCard p v π z) (j : Fin n)
    (hgap : p.val+1≠(p.succAbove j).val) :
    Marked (insertCard p v π) (p.succAbove j) ↔ Marked π j :=
  and_congr (runStart_off_gap π p v j hgap) (old_larger_later π p v later j)

theorem across_deleted_position {n : ℕ} (p : Fin (n+1)) {i j : Fin n}
    (hi : (p.succAbove i).val+1=p.val) (hj : p.val+1=(p.succAbove j).val) :
    i.val+1=j.val := by
  by_cases hl : i.castSucc<p <;> by_cases hr : j.castSucc<p <;>
    simp only [Fin.succAbove,hl,hr,if_true,if_false,Fin.val_castSucc,Fin.val_succ] at hi hj
  all_goals simp only [Fin.lt_def,Fin.val_castSucc] at hl hr
  all_goals omega

theorem high_successor_is_maximum {n : ℕ} (π : Equiv.Perm (Fin n)) (ha : Avoids π)
    (p v : Fin (n+1)) (hp : p≠0)
    (high : ∀ j, v < v.succAbove (π j) → ¬ Marked π j)
    (before : ∀ j : Fin (n+1), j.val+1=p.val → v < insertCard p v π j)
    (j : Fin n) (gap : p.val+1=(p.succAbove j).val) (big : v < v.succAbove (π j)) :
    RightMaximum π j := by
  have hpos : 0<p.val := Fin.pos_iff_ne_zero.mpr hp
  let q : Fin (n+1) := ⟨p.val-1,by have := p.isLt; omega⟩
  have hq : q.val+1=p.val := by dsimp [q]; omega
  have hne : q≠p := by intro h; have := congrArg Fin.val h; omega
  obtain ⟨i,hi⟩ := Fin.exists_succAbove_eq hne
  have hb : (p.succAbove i).val+1=p.val := hi ▸ hq
  have hu := high i (by simpa using before (p.succAbove i) hb)
  exact adjacent_unmarked_end_at_maximum ha (across_deleted_position p hb gap).symm hu (high j big)

/-- Inserting a new marked value after a higher value preserves the marks of
all existing labels if the higher labels were all unmarked. At the front
the old first value must be below the inserted value. -/
theorem marked_existing_after_insertion {n : ℕ} (π : Equiv.Perm (Fin n)) (ha : Avoids π)
    (p v : Fin (n+1))
    (high : ∀ j, v < v.succAbove (π j) → ¬ Marked π j)
    (later : ∃ z, p < z ∧ v < insertCard p v π z)
    (before : ∀ j : Fin (n+1), j.val+1=p.val → v < insertCard p v π j)
    (front : p=0 → ∀ j : Fin n, (p.succAbove j).val=1 → v.succAbove (π j)<v)
    (j : Fin n) : Marked (insertCard p v π) (p.succAbove j) ↔ Marked π j := by
  by_cases gap : p.val+1=(p.succAbove j).val
  · rcases lt_or_gt_of_ne (Fin.succAbove_ne v (π j)) with low | big
    · have new_start : RunStart (insertCard p v π) (p.succAbove j) := by
        intro x hx
        have he : x=p := Fin.ext (by omega)
        simpa [he] using low
      have old_start : RunStart π j := by
        intro i hi
        rcases adjacency_across_gap p hi with direct | via
        · have he : p.succAbove i=p := Fin.ext (by omega)
          exact False.elim (Fin.succAbove_ne p i he)
        · exact (insertCard_order p v π j i).mp (lt_trans (by simpa using low)
            (before _ via.1))
      exact and_congr (iff_of_true new_start old_start) (old_larger_later π p v later j)
    · have hp : p≠0 := by
        intro h
        exact big.not_gt (front h j (by simpa [h] using gap.symm))
      have hm := high_successor_is_maximum π ha p v hp high before j gap big
      constructor
      · rintro ⟨_,hn⟩
        obtain ⟨l,hl,hπ⟩ := (old_larger_later π p v later j).mp hn
        exact False.elim ((not_lt_of_ge (hm l hl)) hπ)
      · exact fun h => False.elim ((high j big) h)
  · exact marked_off_gap π p v later j gap

theorem inserted_is_marked {n : ℕ} (π : Equiv.Perm (Fin n)) (p v : Fin (n+1))
    (later : ∃ z, p < z ∧ v < insertCard p v π z)
    (before : ∀ j : Fin (n+1), j.val+1=p.val → v < insertCard p v π j) :
    Marked (insertCard p v π) p := by
  constructor
  · intro j hj
    simpa using before j hj
  · simpa using later

theorem ordinary_gap_insertion {n : ℕ} (π : Equiv.Perm (Fin n)) (ha : Avoids π)
    (p v : Fin (n+1))
    (high : ∀ j, v < v.succAbove (π j) → ¬ Marked π j)
    (later : ∃ z, p < z ∧ v < insertCard p v π z)
    (before : ∀ j : Fin (n+1), j.val+1=p.val → v < insertCard p v π j)
    (front : p=0 → ∀ j : Fin n, (p.succAbove j).val=1 → v.succAbove (π j)<v) :
    Avoids (insertCard p v π) ∧
      markedValues (insertCard p v π)=insert v ((markedValues π).map v.succAboveEmb) := by
  constructor
  · apply avoids_marked_insertion π ha p v high later before
    by_cases hp : p=0
    · exact Or.inl hp
    · right
      intro k hk hv
      have hne : k≠p := by intro h; have := congrArg Fin.val h; omega
      obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hne
      have hm := high_successor_is_maximum π ha p v hp high before j hk.symm (by simpa using hv)
      intro l hl
      by_contra! hb
      obtain ⟨u,hu,hπ⟩ := (old_larger_later π p v later j).mp ⟨l,hl,hb⟩
      exact (not_lt_of_ge (hm u hu)) hπ
  · ext y
    by_cases hy : y=v
    · subst y
      have hinv : (insertCard p v π).symm v=p := (insertCard p v π).injective (by simp)
      simp [hinv,inserted_is_marked π p v later before]
    · obtain ⟨u,rfl⟩ := Fin.exists_succAbove_eq hy
      have hinv : (insertCard p v π).symm (v.succAbove u)=p.succAbove (π.symm u) :=
        (insertCard p v π).injective (by simp)
      simp [hinv,hy,Finset.mem_map,marked_existing_after_insertion π ha p v high later before front]

/-- Start of the word or the gap immediately following a high card other
than the last high card in positional order. -/
def gaps {n : ℕ} (H : Finset (Fin n)) (hn : H.Nonempty) : Finset (Fin (n+1)) :=
  insert 0 ((H.erase (H.max' hn)).map (Fin.succEmb n))

theorem gap_count {n : ℕ} (H : Finset (Fin n)) (hn : H.Nonempty) : (gaps H hn).card=H.card := by
  have hz : (0 : Fin (n+1)) ∉ (H.erase (H.max' hn)).map (Fin.succEmb n) := by
    simp [Finset.mem_map]
  rw [gaps,Finset.card_insert_of_notMem hz,Finset.card_map,
    Finset.card_erase_of_mem (H.max'_mem hn)]
  have := Finset.card_pos.mpr hn
  omega

def highSites {n : ℕ} (π : Equiv.Perm (Fin n)) (v : Fin (n+1)) : Finset (Fin n) :=
  Finset.univ.filter fun j => v < v.succAbove (π j)

theorem gap_cases {n : ℕ} {H : Finset (Fin n)} {hn : H.Nonempty} {p : Fin (n+1)}
    (hp : p∈gaps H hn) : p=0 ∨ ∃ i∈H, p=i.succ ∧ ∃ j∈H, i<j := by
  rw [gaps,Finset.mem_insert,Finset.mem_map] at hp
  rcases hp with h | ⟨i,hi,rfl⟩
  · exact Or.inl h
  · have hh := Finset.mem_erase.mp hi
    exact Or.inr ⟨i,hh.2,rfl,H.max' hn,H.max'_mem hn,lt_of_le_of_ne (H.le_max' i hh.2) hh.1⟩

theorem insertCard_decodes {n : ℕ} {p q v : Fin (n+1)} {π σ : Equiv.Perm (Fin n)}
    (he : insertCard p v π=insertCard q v σ) : p=q ∧ π=σ := by
  have hval : insertCard p v π p = insertCard p v π q := by
    calc
      _ = v := insertCard_at p v π
      _ = insertCard q v σ q := (insertCard_at q v σ).symm
      _ = _ := by rw [he]
  have hp := (insertCard p v π).injective hval
  subst q
  exact ⟨rfl,insertCard_injective p v he⟩

theorem insertion_from_gap {n : ℕ} (π : Equiv.Perm (Fin n)) (ha : Avoids π)
    (v : Fin (n+1)) (hn : (highSites π v).Nonempty)
    (high : ∀ j, v < v.succAbove (π j) → ¬ Marked π j)
    (first_low : ∀ j : Fin n, j.val=0 → v.succAbove (π j)<v)
    (p : Fin (n+1)) (hp : p∈gaps (highSites π v) hn) :
    Avoids (insertCard p v π) ∧
      markedValues (insertCard p v π)=insert v ((markedValues π).map v.succAboveEmb) := by
  apply ordinary_gap_insertion π ha p v high
  · rcases gap_cases hp with rfl | ⟨i,_,rfl,j,hj,hij⟩
    · obtain ⟨j,hj⟩ := hn
      refine ⟨(0 : Fin (n+1)).succAbove j,by simp,?_⟩
      rw [insertCard_other]
      exact (Finset.mem_filter.mp hj).2
    · refine ⟨i.succ.succAbove j,?_,?_⟩
      · rw [Fin.succAbove_of_le_castSucc _ _ (by change i.val+1 ≤ j.val; exact hij)]
        exact Fin.succ_lt_succ_iff.mpr hij
      · simpa [highSites] using hj
  · rcases gap_cases hp with rfl | ⟨i,hi,rfl,_⟩
    · intro j hj
      simp at hj
    · intro j hj
      have hj' : j=i.castSucc := Fin.ext (by simp at hj ⊢; omega)
      have hplace : i.succ.succAbove i=i.castSucc := Fin.succAbove_of_castSucc_lt _ _ Fin.castSucc_lt_succ
      rw [hj',← hplace,insertCard_other]
      exact (Finset.mem_filter.mp hi).2
  · intro hz j hj
    subst p
    exact first_low j (by simpa using hj)

theorem highSite_iff {n : ℕ} (π : Equiv.Perm (Fin n)) (v : Fin (n+1)) (j : Fin n) :
    j∈highSites π v ↔ v.val≤(π j).val := by
  simp only [highSites,Finset.mem_filter,Finset.mem_univ,true_and]
  by_cases h : (π j).castSucc<v
  · rw [Fin.succAbove_of_castSucc_lt _ _ h]
    change (π j).val<v.val at h
    change v.val<(π j).val ↔ _
    omega
  · rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt h)]
    change ¬ (π j).val<v.val at h
    change v.val<(π j).val+1 ↔ _
    omega

theorem count_high_sites {n : ℕ} (π : Equiv.Perm (Fin n)) (v : Fin (n+1)) :
    (highSites π v).card=n-v.val := by
  let up (k : Fin (n-v.val)) : Fin n := ⟨v.val+k.val,by have := k.isLt; omega⟩
  let e : {i : Fin n // i∈highSites π v} ≃ Fin (n-v.val) :=
    { toFun := fun i => ⟨(π i.val).val-v.val,by
        have hh := (highSite_iff π v i.val).mp i.property
        have := (π i.val).isLt
        omega⟩
      invFun := fun k => ⟨π.symm (up k),by rw [highSite_iff,π.apply_symm_apply]; exact Nat.le_add_right _ _⟩
      left_inv := fun i => by
        apply Subtype.ext
        apply π.injective
        rw [π.apply_symm_apply]
        apply Fin.ext
        change v.val+((π i.val).val-v.val)=(π i.val).val
        have := (highSite_iff π v i.val).mp i.property
        omega
      right_inv := fun k => by
        apply Fin.ext
        change (π (π.symm (up k))).val-v.val=k.val
        rw [π.apply_symm_apply]
        dsimp [up]
        omega }
  simpa using Fintype.card_congr e

/-- For each avoider starting below the new mark there are exactly n−v
different permitted choices in the first construction. -/
theorem first_family_choices {n : ℕ} (π : Equiv.Perm (Fin n)) (ha : Avoids π)
    (v : Fin (n+1)) (hn : (highSites π v).Nonempty)
    (high : ∀ j, v < v.succAbove (π j) → ¬ Marked π j)
    (first_low : ∀ j : Fin n, j.val=0 → v.succAbove (π j)<v) :
    n-v.val ≤ Nat.card (MarkClass (insert v ((markedValues π).map v.succAboveEmb))) := by
  let G := gaps (highSites π v) hn
  let f (p : G) : MarkClass (insert v ((markedValues π).map v.succAboveEmb)) :=
    ⟨insertCard p.val v π,insertion_from_gap π ha v hn high first_low p.val p.property⟩
  have hf : Function.Injective f := by
    intro x y he
    exact Subtype.ext (insertCard_decodes (congrArg Subtype.val he)).1
  have hc : Nat.card G=n-v.val := by
    rw [Nat.card_eq_fintype_card,Fintype.card_coe, gap_count, count_high_sites]
  exact hc ▸ Nat.card_le_card_of_injective f hf

theorem prepend_avoids_of_high_ascents {n : ℕ} (π : Equiv.Perm (Fin n)) (ha : Avoids π)
    (v : Fin (n+1))
    (hhigh : ∀ j k : Fin n, v < v.succAbove (π j) → k.val=j.val+1 → π j<π k → RightMaximum π k) :
    Avoids (insertCard 0 v π) := by
  rintro ⟨i,j,k,l,hij,hjk,hkl,hi,hj,hk⟩
  have hjk' : j<k := by change j.val<k.val; omega
  have hw : Witness (insertCard 0 v π) i j k l := ⟨hij,hjk,hkl,hi,hj,hk⟩
  have hj0 : j≠0 := fun h => Fin.not_lt_zero _ (h ▸ hij)
  have hk0 : k≠0 := fun h => Fin.not_lt_zero _ (h ▸ hjk')
  have hl0 : l≠0 := fun h => Fin.not_lt_zero _ (h ▸ hkl)
  rcases insertion_witness_meets_card ha 0 v hw with rfl | h | h | h
  · obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hj0
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hk0
    obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq hl0
    have hm := hhigh j k (by simpa only [insertCard_at,insertCard_other] using hi)
      (adjacent_before_skipping hjk) ((insertCard_order 0 v π j k).mp hj)
    exact (not_lt_of_ge (hm l (Fin.succAbove_lt_succAbove_iff.mp hkl))) ((insertCard_order _ _ _ _ _).mp hk)
  · exact hj0 h
  · exact hk0 h
  · exact hl0 h

theorem prepend_high_avoids {n : ℕ} (π : Equiv.Perm (Fin n)) (ha : Avoids π)
    (v : Fin (n+1)) (high : ∀ j, v < v.succAbove (π j) → ¬ Marked π j) :
    Avoids (insertCard 0 v π) :=
  prepend_avoids_of_high_ascents π ha v
    (fun j _ hj hjk hπ => unmarked_ascent_ends_at_maximum ha hjk hπ (high j hj))

theorem prepend_larger_later {n : ℕ} (π : Equiv.Perm (Fin n)) (v : Fin (n+1)) (j : Fin n) :
    (∃ l, j.succ < l ∧ insertCard 0 v π j.succ < insertCard 0 v π l) ↔
      ∃ l, j<l ∧ π j<π l := by
  constructor
  · rintro ⟨l,hl,hπ⟩
    have hne : l≠0 := fun h => Fin.not_lt_zero _ (h ▸ hl)
    obtain ⟨k,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hne
    exact ⟨k,Fin.succ_lt_succ_iff.mp hl,(insertCard_order 0 v π j k).mp (by simpa using hπ)⟩
  · rintro ⟨k,hk,hπ⟩
    exact ⟨k.succ,Fin.succ_lt_succ_iff.mpr hk,by simpa using (insertCard_order 0 v π j k).mpr hπ⟩

theorem marked_after_prepending_high {n : ℕ} (π : Equiv.Perm (Fin n))
    (v : Fin (n+1)) (high : ∀ j, v < v.succAbove (π j) → ¬ Marked π j)
    (j : Fin n) :
    Marked (insertCard 0 v π) j.succ ↔ Marked π j := by
  by_cases first : j.val=0
  · have old_start : RunStart π j := by intro i hi; omega
    constructor
    · rintro ⟨_,hw⟩
      exact ⟨old_start,(prepend_larger_later π v j).mp hw⟩
    · intro h
      have hlow : v.succAbove (π j)<v := by
        apply lt_of_le_of_ne (le_of_not_gt (fun hgt => high j hgt h)) (Fin.succAbove_ne _ _)
      refine ⟨?_,(prepend_larger_later π v j).mpr h.2⟩
      intro i hi
      have hi0 : i=0 := by
        apply Fin.ext
        change i.val=0
        change i.val+1=j.val+1 at hi
        omega
      rw [hi0,insertCard_at]
      rw [show insertCard 0 v π j.succ=v.succAbove (π j) by simpa using insertCard_other (0:Fin (n+1)) v π j]
      exact hlow
  · have hg : (0:Fin (n+1)).val+1≠((0:Fin (n+1)).succAbove j).val := by simp [first]
    have hstart := runStart_off_gap π 0 v j hg
    exact and_congr (by simpa using hstart) (prepend_larger_later π v j)

@[simp] theorem prepend_at_succ {n : ℕ} (π : Equiv.Perm (Fin n)) (v : Fin (n+1)) (j : Fin n) :
    insertCard 0 v π j.succ = v.succAbove (π j) := by
  simpa using insertCard_other (0:Fin (n+1)) v π j

theorem prepend_rightMaximum {n : ℕ} (π : Equiv.Perm (Fin n)) (v : Fin (n+1)) (j : Fin n)
    (hm : RightMaximum π j) : RightMaximum (insertCard 0 v π) j.succ := by
  intro l hl
  by_contra! hh
  obtain ⟨k,hk,hv⟩ := (prepend_larger_later π v j).mp ⟨l,hl,hh⟩
  exact (not_lt_of_ge (hm k hk)) hv

theorem threshold_above_gap {n : ℕ} (v : Fin (n+1)) (j : Fin n) :
    v < v.succAbove j ↔ v.val≤j.val := by
  by_cases hj : j.castSucc < v
  · rw [Fin.succAbove_of_castSucc_lt _ _ hj]
    change j.val < v.val at hj
    change v.val < j.val ↔ v.val ≤ j.val
    omega
  · rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt hj)]
    change ¬ j.val < v.val at hj
    change v.val < j.val+1 ↔ v.val ≤ j.val
    omega

theorem threshold_preserved {n : ℕ} (v : Fin (n+2)) (x : Fin (n+1))
    (hx : v.val≤x.val) (t : Fin n) :
    v.val≤(x.succAbove t).val ↔ v.val≤t.val := by
  by_cases h : t.castSucc < x
  · rw [Fin.succAbove_of_castSucc_lt _ _ h]
    rfl
  · rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt h)]
    change ¬ t.val<x.val at h
    change v.val≤t.val+1 ↔ v.val≤t.val
    omega

/-- In the exceptional case the input begins with its largest card. It is
uniquely of the form frontMax τ. Replace that largest first value by the
chosen high value x, preserve the relative order of the suffix, and prepend v. -/
def highPrefix {n : ℕ} (v : Fin (n+2)) (x : Fin (n+1)) (τ : Equiv.Perm (Fin n)) :=
  insertCard 0 v (insertCard 0 x τ)

theorem highPrefix_avoids {n : ℕ} (τ : Equiv.Perm (Fin n)) (ha : Avoids τ)
    (v : Fin (n+2)) (x : Fin (n+1)) (hx : v.val≤x.val)
    (high : ∀ i : Fin n, v.val≤(τ i).val → ¬ Marked τ i) :
    Avoids (highPrefix v x τ) := by
  have highx (i : Fin n) (hi : x < x.succAbove (τ i)) : ¬ Marked τ i :=
    high i (le_trans hx ((threshold_above_gap x _).mp hi))
  apply prepend_avoids_of_high_ascents _ (prepend_high_avoids τ ha x highx) v
  intro j k hj hjk hπ
  have hjk' : j<k := by change j.val<k.val; omega
  obtain ⟨k,rfl⟩ := Fin.exists_succ_eq_of_ne_zero (x:=k)
    (fun hz => Fin.not_lt_zero _ (hz ▸ hjk'))
  apply prepend_rightMaximum
  by_cases h0 : j=0
  · subst j
    have hfirst : k.val=0 := by change k.val+1=0+1 at hjk; omega
    apply unmarked_start (by intro i hi; omega)
    exact highx k (by simpa using hπ)
  · obtain ⟨i,rfl⟩ := Fin.exists_succ_eq_of_ne_zero h0
    have hu : ¬ Marked τ i := by
      apply high i
      apply (threshold_preserved v x hx (τ i)).mp
      exact (threshold_above_gap v _).mp (by simpa using hj)
    apply unmarked_ascent_ends_at_maximum ha _ _ hu
    · change k.val+1=(i.val+1)+1 at hjk
      omega
    · simpa [Fin.succAbove_lt_succAbove_iff] using hπ

theorem highPrefix_marked {n : ℕ} (τ : Equiv.Perm (Fin n))
    (v : Fin (n+2)) (x : Fin (n+1)) (hx : v.val≤x.val)
    (high : ∀ i : Fin n, v.val≤(τ i).val → ¬ Marked τ i) :
    Marked (highPrefix v x τ) 0 ∧ ¬ Marked (highPrefix v x τ) (0 : Fin (n+1)).succ ∧
    ∀ i : Fin n, Marked (highPrefix v x τ) i.succ.succ ↔ Marked τ i := by
  have hval : v<v.succAbove x := (threshold_above_gap v x).mpr hx
  constructor
  · refine ⟨(by intro i hi; simp at hi),(0:Fin (n+1)).succ,Fin.succ_pos _,?_⟩
    change insertCard 0 v (insertCard 0 x τ) 0 <
      insertCard 0 v (insertCard 0 x τ) (0 : Fin (n+1)).succ
    rw [insertCard_at,prepend_at_succ,insertCard_at]
    exact hval
  constructor
  · rintro ⟨hs,_⟩
    have h := hs 0 rfl
    simp [highPrefix] at h
    exact hval.not_gt h
  · intro i
    have highx (j : Fin n) (hj : x < x.succAbove (τ j)) : ¬ Marked τ j :=
      high j (le_trans hx ((threshold_above_gap x _).mp hj))
    have hg : (0:Fin (n+2)).val+1≠((0:Fin (n+2)).succAbove i.succ).val := by simp
    have hrun := runStart_off_gap (insertCard 0 x τ) 0 v i.succ hg
    exact (and_congr (by simpa [highPrefix] using hrun) (prepend_larger_later (insertCard 0 x τ) v i.succ)).trans
      (marked_after_prepending_high τ x highx i)

theorem highPrefix_decodes {n : ℕ} {v : Fin (n+2)} {x y : Fin (n+1)}
    {τ σ : Equiv.Perm (Fin n)} (h : highPrefix v x τ=highPrefix v y σ) :
    x=y ∧ τ=σ := by
  have hinner := insertCard_injective 0 v h
  have hxy := congrArg (fun π : Equiv.Perm (Fin (n+1)) => π 0) hinner
  simp only [insertCard_at] at hxy
  subst y
  exact ⟨rfl,insertCard_injective 0 x hinner⟩

theorem highPrefix_markedValues {n : ℕ} (τ : Equiv.Perm (Fin n))
    (v : Fin (n+2)) (x : Fin (n+1)) (hx : v.val≤x.val)
    (high : ∀ i : Fin n, v.val≤(τ i).val → ¬ Marked τ i) :
    markedValues (highPrefix v x τ) =
      insert v ((markedValues τ).map (x.succAboveEmb.trans v.succAboveEmb)) := by
  have hm := highPrefix_marked τ v x hx high
  let ρ := highPrefix v x τ
  have first : ρ 0=v := insertCard_at _ _ _
  have initial : v∈markedValues ρ := by
    have h0 : ρ.symm v=0 := ρ.injective ((ρ.apply_symm_apply v).trans first.symm)
    rw [mem_markedValues,h0]
    exact hm.1
  have later (i : Fin n) : ρ i.succ.succ = v.succAbove (x.succAbove (τ i)) := by
    change insertCard 0 v (insertCard 0 x τ) i.succ.succ=_
    rw [prepend_at_succ,prepend_at_succ]
  ext w
  rw [Finset.mem_insert,Finset.mem_map]
  constructor
  · intro hw
    obtain ⟨j,rfl⟩ := ρ.surjective w
    have hj : Marked ρ j := by simpa [ρ] using (mem_markedValues ρ (ρ j)).mp hw
    cases j using Fin.cases with
    | zero => exact Or.inl first
    | succ j =>
      cases j using Fin.cases with
      | zero => exact (hm.2.1 hj).elim
      | succ i =>
        refine Or.inr ⟨τ i,(mem_markedValues τ _).mpr ?_,(later i).symm⟩
        simpa using (hm.2.2 i).mp hj
  · rintro (rfl | ⟨u,hu,rfl⟩)
    · exact initial
    · let i := τ.symm u
      have hu' : τ i=u := τ.apply_symm_apply u
      have hv : (x.succAboveEmb.trans v.succAboveEmb) u=ρ i.succ.succ := by
        rw [later,hu']
        rfl
      rw [hv,mem_markedValues]
      simpa [ρ] using (hm.2.2 i).mpr ((mem_markedValues τ u).mp hu)

theorem highPrefix_target {n : ℕ} (τ : Equiv.Perm (Fin n))
    (v : Fin (n+2)) (x : Fin (n+1)) (hx : v.val≤x.val)
    (high : ∀ i : Fin n, v.val≤(τ i).val → ¬ Marked τ i) :
    markedValues (highPrefix v x τ)=insert v ((markedValues (frontMax τ)).map v.succAboveEmb) := by
  rw [highPrefix_markedValues τ v x hx high,markedValues_frontMax,Finset.map_map]
  congr 1
  have agree (u : Fin n) (hu : u∈markedValues τ) :
      (x.succAboveEmb.trans v.succAboveEmb) u =
        (Fin.castSuccEmb.trans v.succAboveEmb) u := by
    have hmark := (mem_markedValues τ u).mp hu
    have hlow : u.val < v.val := by
      by_contra! h
      exact high (τ.symm u) (by simpa using h) hmark
    change v.succAbove (x.succAbove u)=v.succAbove u.castSucc
    rw [Fin.succAbove_of_castSucc_lt _ _ (show u.val<x.val by omega)]
  ext w
  constructor
  · intro h
    obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp h
    exact Finset.mem_map.mpr ⟨u,hu,(agree u hu).symm⟩
  · intro h
    obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp h
    exact Finset.mem_map.mpr ⟨u,hu,agree u hu⟩

/-- Each old permutation with the largest card first gives the same number
of distinct extensions as each old permutation starting below the new mark. -/
theorem second_family_choices {n : ℕ} (τ : Equiv.Perm (Fin n)) (ha : Avoids τ)
    (v : Fin (n+2)) (high : ∀ i : Fin n, v.val≤(τ i).val → ¬ Marked τ i) :
    n+1-v.val ≤ Nat.card (MarkClass (insert v ((markedValues (frontMax τ)).map v.succAboveEmb))) := by
  let H := highSites (Equiv.refl (Fin (n+1))) v
  have high_rank (x : H) : v.val≤x.val.val :=
    (highSite_iff (Equiv.refl _) v x.val).mp x.property
  let f (x : H) : MarkClass (insert v ((markedValues (frontMax τ)).map v.succAboveEmb)) :=
    ⟨highPrefix v x.val τ,highPrefix_avoids τ ha v x.val (high_rank x) high,
      highPrefix_target τ v x.val (high_rank x) high⟩
  have hinj : Function.Injective f := by
    intro x y h
    exact Subtype.ext (highPrefix_decodes (congrArg Subtype.val h)).1
  have hc : Nat.card H=n+1-v.val := by
    rw [Nat.card_eq_fintype_card,Fintype.card_coe,count_high_sites]
  exact hc ▸ Nat.card_le_card_of_injective f hinj

theorem remove_initial_preserves_avoidance {n : ℕ} (π : Equiv.Perm (Fin n))
    (v : Fin (n+1)) (ha : Avoids (insertCard 0 v π)) : Avoids π := by
  rintro ⟨i,j,k,l,hij,hjk,hkl,hi,hj,hk⟩
  apply ha
  refine ⟨i.succ,j.succ,k.succ,l.succ,Fin.succ_lt_succ_iff.mpr hij,?_,
    Fin.succ_lt_succ_iff.mpr hkl,?_,?_,?_⟩
  · change k.val+1=j.val+1+1
    omega
  · simpa only [prepend_at_succ,Fin.succAbove_lt_succAbove_iff] using hi
  · simpa only [prepend_at_succ,Fin.succAbove_lt_succAbove_iff] using hj
  · simpa only [prepend_at_succ,Fin.succAbove_lt_succAbove_iff] using hk

theorem highPrefix_inverse {n : ℕ} (τ : Equiv.Perm (Fin n))
    (v : Fin (n+2)) (x : Fin (n+1)) (hx : v.val≤x.val)
    (ha : Avoids (highPrefix v x τ))
    (high : ∀ j, v < highPrefix v x τ j → ¬ Marked (highPrefix v x τ) j) :
    Avoids τ ∧ ∀ i : Fin n, v.val≤(τ i).val → ¬ Marked τ i := by
  constructor
  · exact remove_initial_preserves_avoidance τ x
      (remove_initial_preserves_avoidance (insertCard 0 x τ) v ha)
  · intro i hlarge hm
    let ρ := highPrefix v x τ
    have second : v < ρ (0 : Fin (n+1)).succ := by
      change v < insertCard 0 v (insertCard 0 x τ) (0 : Fin (n+1)).succ
      rw [prepend_at_succ,insertCard_at]
      exact (threshold_above_gap v x).mpr hx
    have ith : v < ρ i.succ.succ := by
      change v < insertCard 0 v (insertCard 0 x τ) i.succ.succ
      rw [prepend_at_succ,prepend_at_succ]
      exact (threshold_above_gap v _).mpr ((threshold_preserved v x hx _).mpr hlarge)
    have witness := (prepend_larger_later τ x i).mpr hm.2
    have later := (prepend_larger_later (insertCard 0 x τ) v i.succ).mpr witness
    by_cases first : i.val=0
    · have hm' : RightMaximum ρ i.succ.succ :=
        adjacent_unmarked_end_at_maximum ha (by change i.val+1+1=1+1; omega)
          (high _ second) (high _ ith)
      obtain ⟨l,hl,hπ⟩ := later
      exact (not_lt_of_ge (hm' _ hl)) hπ
    · have gap1 : (0:Fin (n+1)).val+1 ≠ ((0:Fin (n+1)).succAbove i).val := by simp [first]
      have middle : RunStart (insertCard 0 x τ) i.succ := by
        simpa using (runStart_off_gap τ 0 x i gap1).mpr hm.1
      have gap2 : (0:Fin (n+2)).val+1 ≠ ((0:Fin (n+2)).succAbove i.succ).val := by simp
      have hstart : RunStart ρ i.succ.succ := by
        simpa [ρ,highPrefix] using (runStart_off_gap (insertCard 0 x τ) 0 v i.succ gap2).mpr middle
      exact high _ ith ⟨hstart,later⟩

/-- Removing the marked value only joins its former neighbors. If the right
neighbor is high, a prior smaller value forces it to be a right maximum. -/
theorem deletion_safe_successor {n : ℕ} (ρ : Equiv.Perm (Fin n))
    (ha : Avoids ρ) (p : Fin n) (earlier : ∃ i<p, ρ i<ρ p) :
    ∀ j : Fin n, p.val+1=j.val → ρ p<ρ j → RightMaximum ρ j := by
  intro j hj hπ
  obtain ⟨i,hi,hl⟩ := earlier
  rcases (avoids_iff_extremal_ascents ρ).mp ha p j hj.symm hπ with left | right
  · exact ((not_lt_of_ge (left i hi)) hl).elim
  · exact right

theorem deletion_avoids {n : ℕ} (π : Equiv.Perm (Fin n)) (p v : Fin (n+1))
    (ha : Avoids (insertCard p v π)) (hm : Marked (insertCard p v π) p)
    (safe : ∀ j : Fin (n+1), p.val+1=j.val → v < insertCard p v π j →
      RightMaximum (insertCard p v π) j) : Avoids π := by
  rintro ⟨i,j,k,l,hij,hjk,hkl,hi,hj,hk⟩
  have hj' := (insertCard_order p v π j k).mpr hj
  have hk' := (insertCard_order p v π k l).mpr hk
  have hkl' : p.succAbove k < p.succAbove l := Fin.succAbove_lt_succAbove_iff.mpr hkl
  rcases adjacency_across_gap p hjk.symm with straight | split
  · apply ha
    exact ⟨_,_,_,_,Fin.succAbove_lt_succAbove_iff.mpr hij,straight.symm,hkl',
      (insertCard_order p v π i j).mpr hi,hj',hk'⟩
  · have hpre : v < insertCard p v π (p.succAbove j) := by simpa using hm.1 _ split.1
    exact (not_lt_of_ge (safe _ split.2 (lt_trans hpre hj') _ hkl')) hk'

theorem deletion_marks {n : ℕ} (π : Equiv.Perm (Fin n)) (p v : Fin (n+1))
    (hm : Marked (insertCard p v π) p)
    (safe : ∀ j : Fin (n+1), p.val+1=j.val → v < insertCard p v π j →
      RightMaximum (insertCard p v π) j) (j : Fin n) :
    Marked (insertCard p v π) (p.succAbove j) ↔ Marked π j := by
  have later : ∃ z, p<z ∧ v < insertCard p v π z := by simpa using hm.2
  by_cases gap : p.val+1=(p.succAbove j).val
  · rcases lt_or_gt_of_ne (Fin.succAbove_ne v (π j)) with low | high
    · have hs : RunStart (insertCard p v π) (p.succAbove j) := by
        intro i hi
        have he : i=p := Fin.ext (by omega)
        simpa [he] using low
      have ho : RunStart π j := by
        intro i hi
        rcases adjacency_across_gap p hi with hd | hpieces
        · exact ((Fin.succAbove_ne p i) (Fin.ext (by omega))).elim
        · apply (insertCard_order p v π j i).mp
          apply lt_trans (b:=v) (by simpa using low)
          simpa using hm.1 _ hpieces.1
      exact and_congr (iff_of_true hs ho) (old_larger_later π p v later j)
    · have hmaximum := safe _ gap (by simpa using high)
      have hnone : ¬ ∃ l, p.succAbove j < l ∧
          insertCard p v π (p.succAbove j) < insertCard p v π l := by
        rintro ⟨l,hl,hπ⟩
        exact (not_lt_of_ge (hmaximum l hl)) hπ
      constructor
      · exact fun h => (hnone h.2).elim
      · exact fun h => (hnone ((old_larger_later π p v later j).mpr h.2)).elim
  · exact marked_off_gap π p v later j gap

theorem marked_gap_index {n : ℕ} (π : Equiv.Perm (Fin n)) (p v : Fin (n+1))
    (hm : Marked (insertCard p v π) p) :
    ∃ hn : (highSites π v).Nonempty, p∈gaps (highSites π v) hn := by
  obtain ⟨z,hz,hπ⟩ := hm.2
  obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hz.ne'
  have hj : j∈highSites π v := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa using hπ⟩
  let H := highSites π v
  have hn : H.Nonempty := ⟨j,hj⟩
  refine ⟨hn,?_⟩
  by_cases hp : p=0
  · rw [hp]
    exact Finset.mem_insert_self _ _
  · obtain ⟨i,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hp
    have he : i.succ.succAbove i=i.castSucc := Fin.succAbove_of_castSucc_lt _ _ Fin.castSucc_lt_succ
    have hi : i∈H := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      have hbefore := hm.1 i.castSucc rfl
      rw [← he,insertCard_other,insertCard_at] at hbefore
      exact hbefore
    have hlt : i<j := Fin.succAbove_lt_succAbove_iff.mp
      (show i.succ.succAbove i < i.succ.succAbove j by rw [he]; exact lt_trans Fin.castSucc_lt_succ hz)
    have hne : i≠H.max' hn := (lt_of_lt_of_le hlt (H.le_max' j hj)).ne
    exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨i,Finset.mem_erase.mpr ⟨hne,hi⟩,rfl⟩)

/-- The first letter or the first letter after a removed initial mark is low
in the ordinary insertion case. This condition distinguishes its output
from the exceptional high-prefix construction. -/
def OrdinaryFront {n : ℕ} (ρ : Equiv.Perm (Fin (n+1))) (p v : Fin (n+1)) : Prop :=
  ρ 0<v ∨ p=0 ∧ ∀ j : Fin (n+1), j.val=1 → ρ j<v

theorem ordinary_deletion_safe {n : ℕ} (ρ : Equiv.Perm (Fin (n+1))) (p v : Fin (n+1))
    (hp : ρ p=v) (ha : Avoids ρ) (hf : OrdinaryFront ρ p v) :
    ∀ j : Fin (n+1), p.val+1=j.val → v < ρ j → RightMaximum ρ j := by
  intro j hj hbig
  rcases hf with low | ⟨rfl,first⟩
  · have hn : p≠0 := by intro he; rw [he] at hp; exact low.ne hp
    apply deletion_safe_successor ρ ha p ⟨0,Fin.pos_iff_ne_zero.mpr hn,by simpa [hp] using low⟩
    · exact hj
    · rwa [hp]
  · exact (hbig.not_gt (first j (by simpa using hj.symm))).elim

theorem markedValues_after_deletion {n : ℕ} (π : Equiv.Perm (Fin n)) (p v : Fin (n+1))
    (hm : Marked (insertCard p v π) p)
    (safe : ∀ j : Fin (n+1), p.val+1=j.val → v < insertCard p v π j →
      RightMaximum (insertCard p v π) j) :
    markedValues (insertCard p v π)=insert v ((markedValues π).map v.succAboveEmb) := by
  ext y
  by_cases hy : y=v
  · subst y
    have hinv : (insertCard p v π).symm v=p := (insertCard p v π).injective (by simp)
    simp [hinv,hm]
  · obtain ⟨u,rfl⟩ := Fin.exists_succAbove_eq hy
    have hinv : (insertCard p v π).symm (v.succAbove u)=p.succAbove (π.symm u) :=
      (insertCard p v π).injective (by simp)
    simp [hinv,hy,Finset.mem_map,deletion_marks π p v hm safe]

theorem ordinary_inverse {n : ℕ} (π : Equiv.Perm (Fin n)) (p v : Fin (n+1))
    (ha : Avoids (insertCard p v π)) (hm : Marked (insertCard p v π) p)
    (hf : OrdinaryFront (insertCard p v π) p v)
    (hh : ∀ j, v < insertCard p v π j → ¬ Marked (insertCard p v π) j) :
    Avoids π ∧
    (∀ j, v < v.succAbove (π j) → ¬ Marked π j) ∧
    (∀ j : Fin n, j.val=0 → v.succAbove (π j)<v) ∧
    (∃ hn : (highSites π v).Nonempty, p∈gaps (highSites π v) hn) ∧
      markedValues (insertCard p v π)=insert v ((markedValues π).map v.succAboveEmb) := by
  have safe := ordinary_deletion_safe (insertCard p v π) p v (insertCard_at _ _ _) ha hf
  refine ⟨deletion_avoids π p v ha hm safe,?_,?_,marked_gap_index π p v hm,
    markedValues_after_deletion π p v hm safe⟩
  · intro j hj hmark
    exact hh _ (by simpa using hj) ((deletion_marks π p v hm safe j).mpr hmark)
  · intro j hj
    rcases hf with low | ⟨rfl,first⟩
    · have hp : p≠0 := by intro he; subst p; simp at low
      have hpos := Fin.pos_iff_ne_zero.mpr hp
      have he : p.succAbove j=0 := by
        rw [Fin.succAbove_of_castSucc_lt _ _ (show j.val<p.val by omega)]
        exact Fin.ext hj
      rw [← he,insertCard_other] at low
      exact low
    · have hpos : ((0:Fin (n+1)).succAbove j).val=1 := by simp [hj]
      simpa using first _ hpos

theorem ordinary_front_of_insertion {n : ℕ} (π : Equiv.Perm (Fin n)) (p v : Fin (n+1))
    (low : ∀ j : Fin n, j.val=0 → v.succAbove (π j)<v) :
    OrdinaryFront (insertCard p v π) p v := by
  by_cases hp : p=0
  · subst p
    refine Or.inr ⟨rfl,?_⟩
    intro j hj
    have hn : j≠0 := by intro he; simp [he] at hj
    obtain ⟨i,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hn
    rw [prepend_at_succ]
    apply low
    change i.val+1=1 at hj
    omega
  · left
    have hn : 0<n := by
      have hpos := Fin.pos_iff_ne_zero.mpr hp
      have := p.isLt
      omega
    let zeroSite : Fin n := ⟨0,hn⟩
    have hpos : p.succAbove zeroSite=0 := by
      rw [Fin.succAbove_of_castSucc_lt _ _ (show 0<p.val from Fin.pos_iff_ne_zero.mpr hp)]
      rfl
    rw [← hpos,insertCard_other]
    exact low zeroSite rfl

theorem ordinary_highPrefix_disjoint {n : ℕ} (π : Equiv.Perm (Fin (n+1)))
    (p v : Fin (n+2)) (x : Fin (n+1)) (τ : Equiv.Perm (Fin n))
    (low : ∀ j : Fin (n+1), j.val=0 → v.succAbove (π j)<v)
    (hx : v.val≤x.val) : insertCard p v π ≠ highPrefix v x τ := by
  intro he
  rcases ordinary_front_of_insertion π p v low with first | ⟨_,second⟩
  · rw [he] at first
    simp [highPrefix] at first
  · have h := second (0 : Fin (n+1)).succ rfl
    rw [he] at h
    change insertCard 0 v (insertCard 0 x τ) (0 : Fin (n+1)).succ < v at h
    rw [prepend_at_succ,insertCard_at] at h
    exact ((threshold_above_gap v x).mpr hx).not_gt h

theorem insertion_or_initial_largest {n : ℕ} (π : Equiv.Perm (Fin (n+1))) (v : Fin (n+2))
    (high : ∀ j, v < v.succAbove (π j) → ¬ Marked π j) :
    (∀ j : Fin (n+1), j.val=0 → v.succAbove (π j)<v) ∨ π 0=Fin.last n := by
  rcases lt_or_gt_of_ne (Fin.succAbove_ne v (π 0)) with low | big
  · left
    intro j hj
    have he : j=0 := Fin.ext hj
    rwa [he]
  · exact Or.inr (unmarked_first_is_largest π (high 0 big))

/-- Every output whose first card is below the maximum belongs to one of
the two insertion families. The decoding uses only the position of v and,
when that position is first, the value of the next card. -/
theorem classify_marked_output {n : ℕ} (ρ : Equiv.Perm (Fin (n+2))) (v : Fin (n+2))
    (hne : ρ 0≠Fin.last (n+1)) (high : ∀ j, v < ρ j → ¬ Marked ρ j) :
    (∃ p π, insertCard p v π=ρ ∧ OrdinaryFront ρ p v) ∨
    (∃ x τ, v.val≤x.val ∧ highPrefix v x τ=ρ) := by
  rcases lt_trichotomy (ρ 0) v with low | head | big
  · let p := ρ.symm v
    obtain ⟨π,hπ,_⟩ := exists_unique_delete p ρ
    have hv : ρ p=v := ρ.apply_symm_apply v
    rw [hv] at hπ
    exact Or.inl ⟨p,π,hπ,Or.inl low⟩
  · obtain ⟨σ,hσ,_⟩ := exists_unique_delete 0 ρ
    rw [head] at hσ
    let x := σ 0
    have next : ρ (0:Fin (n+1)).succ=v.succAbove x := by
      rw [← hσ,prepend_at_succ]
    rcases lt_or_gt_of_ne (Fin.succAbove_ne v x) with low | big
    · left
      refine ⟨0,σ,hσ,Or.inr ⟨rfl,?_⟩⟩
      intro j hj
      have he : j=(0:Fin (n+1)).succ := Fin.ext hj
      rwa [he,next]
    · obtain ⟨τ,hτ,_⟩ := exists_unique_delete 0 σ
      right
      refine ⟨x,τ,(threshold_above_gap v x).mp big,?_⟩
      change insertCard 0 v (insertCard 0 (σ 0) τ)=ρ
      rwa [hτ]
  · exact (hne (unmarked_first_is_largest ρ (high _ big))).elim

/-- The two ways to insert the greatest mark. An exceptional edit stores
only the suffix of its input, which must begin with its greatest value. -/
inductive Insertion (n : ℕ) where
  | ordinary (π : Equiv.Perm (Fin (n+1))) (p : Fin (n+2))
  | exceptional (τ : Equiv.Perm (Fin n)) (x : Fin (n+1))

def Insertion.input {n : ℕ} : Insertion n → Equiv.Perm (Fin (n+1))
  | .ordinary π _ => π
  | .exceptional τ _ => frontMax τ

def Insertion.output {n : ℕ} (v : Fin (n+2)) : Insertion n → Equiv.Perm (Fin (n+2))
  | .ordinary π p => insertCard p v π
  | .exceptional τ x => highPrefix v x τ

def Insertion.permitted {n : ℕ} (v : Fin (n+2)) : Insertion n → Prop
  | .ordinary π p =>
    (∀ j : Fin (n+1), j.val=0 → v.succAbove (π j)<v) ∧
      ∃ hn : (highSites π v).Nonempty, p∈gaps (highSites π v) hn
  | .exceptional _ x => v.val≤x.val

def InputBelow {n : ℕ} (S : Finset (Fin n)) (v : Fin (n+1)) : Prop :=
  ∀ s∈S, s.val<v.val

theorem source_high_unmarked {n : ℕ} (π : Equiv.Perm (Fin n)) (v : Fin (n+1))
    (below : InputBelow (markedValues π) v) :
    ∀ j, v < v.succAbove (π j) → ¬ Marked π j := by
  intro j hj hm
  have mem : π j ∈ markedValues π := (mem_markedValues π _).mpr (by simpa using hm)
  exact (not_lt_of_ge ((threshold_above_gap v _).mp hj)) (below _ mem)

theorem suffix_high_unmarked {n : ℕ} (τ : Equiv.Perm (Fin n)) (v : Fin (n+2))
    (below : InputBelow (markedValues (frontMax τ)) v) :
    ∀ j : Fin n, v.val≤(τ j).val → ¬ Marked τ j := by
  intro j hj hm
  have mem : (τ j).castSucc∈markedValues (frontMax τ) := by
    rw [markedValues_frontMax]
    exact Finset.mem_map.mpr ⟨τ j,(mem_markedValues τ _).mpr (by simpa using hm),rfl⟩
  exact (not_lt_of_ge hj) (below _ mem)

theorem resulting_high_unmarked {n : ℕ} (ρ : Equiv.Perm (Fin (n+1)))
    (S : Finset (Fin n)) (v : Fin (n+1)) (below : InputBelow S v)
    (hset : markedValues ρ=insert v (S.map v.succAboveEmb)) :
    ∀ j, v < ρ j → ¬ Marked ρ j := by
  intro j hj hm
  have mem : ρ j∈markedValues ρ := (mem_markedValues ρ _).mpr (by simpa using hm)
  rw [hset,Finset.mem_insert,Finset.mem_map] at mem
  rcases mem with he | ⟨s,hs,he⟩
  · exact hj.ne' he
  · change v.succAbove s=ρ j at he
    exact (not_lt_of_ge ((threshold_above_gap v s).mp (he ▸ hj))) (below s hs)

theorem recover_input_marks {n : ℕ} (S T : Finset (Fin n)) (v : Fin (n+1))
    (h : insert v (S.map v.succAboveEmb)=insert v (T.map v.succAboveEmb)) : S=T := by
  ext s
  have eqmem := Finset.ext_iff.mp h (v.succAbove s)
  simpa [Finset.mem_map,Fin.succAbove_ne] using eqmem

abbrev NonleadingClass {n : ℕ} (v : Fin (n+2)) (S : Finset (Fin (n+1))) :=
  {ρ : Equiv.Perm (Fin (n+2)) // Avoids ρ ∧
    markedValues ρ=insert v (S.map v.succAboveEmb) ∧ ρ 0≠Fin.last (n+1)}

abbrev AdmissibleInsertion {n : ℕ} (v : Fin (n+2)) (S : Finset (Fin (n+1))) :=
  {e : Insertion n // Avoids e.input ∧ markedValues e.input=S ∧ e.permitted v}

theorem insertion_output_valid {n : ℕ} (v : Fin (n+2)) (S : Finset (Fin (n+1)))
    (below : InputBelow S v) (hv : v.val<n+1) (e : AdmissibleInsertion v S) :
    Avoids (e.val.output v) ∧ markedValues (e.val.output v)=insert v (S.map v.succAboveEmb)
      ∧ (e.val.output v) 0≠Fin.last (n+1) := by
  obtain ⟨e,ha,hm,allowed⟩ := e
  cases e with
  | ordinary π p =>
    change Avoids π at ha
    change markedValues π=S at hm
    obtain ⟨low,hn,gap⟩ := allowed
    have out := insertion_from_gap π ha v hn (source_high_unmarked π v (hm ▸ below)) low p gap
    refine ⟨out.1,out.2.trans (by rw [hm]),?_⟩
    change insertCard p v π 0 ≠ Fin.last (n+1)
    rcases ordinary_front_of_insertion π p v low with h | ⟨rfl,_⟩
    · intro he
      rw [he] at h
      exact (not_lt_of_ge (Fin.le_last _)) h
    · rw [insertCard_at]
      exact fun he => (Nat.ne_of_lt hv) (congrArg Fin.val he)
  | exceptional τ x =>
    change Avoids (frontMax τ) at ha
    change markedValues (frontMax τ)=S at hm
    have high := suffix_high_unmarked τ v (hm ▸ below)
    have out := highPrefix_target τ v x allowed high
    refine ⟨highPrefix_avoids τ ((frontMax_avoids τ).mp ha) v x allowed high,
      out.trans (by rw [hm]),?_⟩
    change insertCard 0 v (insertCard 0 x τ) 0 ≠ Fin.last (n+1)
    rw [insertCard_at]
    exact fun he => (Nat.ne_of_lt hv) (congrArg Fin.val he)

noncomputable def nonleadingInsertionEquiv {n : ℕ} (v : Fin (n+2))
    (S : Finset (Fin (n+1))) (below : InputBelow S v) (hv : v.val<n+1) :
    AdmissibleInsertion v S ≃ NonleadingClass v S := by
  let f (e : AdmissibleInsertion v S) : NonleadingClass v S :=
    ⟨e.val.output v,insertion_output_valid v S below hv e⟩
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨a,_,_,ha⟩ ⟨b,_,_,hb⟩ he
    have out : a.output v=b.output v := congrArg Subtype.val he
    apply Subtype.ext
    cases a with
    | ordinary π p =>
      cases b with
      | ordinary σ q =>
        obtain ⟨rfl,rfl⟩ := insertCard_decodes out
        rfl
      | exceptional τ x => exact (ordinary_highPrefix_disjoint π p v x τ ha.1 hb out).elim
    | exceptional τ x =>
      cases b with
      | ordinary π p => exact (ordinary_highPrefix_disjoint π p v x τ hb.1 ha out.symm).elim
      | exceptional σ y =>
        obtain ⟨rfl,rfl⟩ := highPrefix_decodes out
        rfl
  · rintro ⟨ρ,ha,hs,hlead⟩
    have high := resulting_high_unmarked ρ S v below hs
    have mv : v∈markedValues ρ := hs ▸ Finset.mem_insert_self _ _
    rcases classify_marked_output ρ v hlead high with ⟨p,π,hπ,hf⟩ | ⟨x,τ,hx,hτ⟩
    · subst ρ
      have hinv : (insertCard p v π).symm v=p := (insertCard p v π).injective (by simp)
      have marked : Marked (insertCard p v π) p := by
        simpa [hinv] using (mem_markedValues _ _).mp mv
      obtain ⟨avoid,_,low,sites,marks⟩ := ordinary_inverse π p v ha marked hf high
      have old := recover_input_marks _ _ v (marks.symm.trans hs)
      exact ⟨⟨.ordinary π p,avoid,old,low,sites⟩,rfl⟩
    · subst ρ
      obtain ⟨avoid,unmarked⟩ := highPrefix_inverse τ v x hx ha high
      have marks := highPrefix_target τ v x hx unmarked
      have old := recover_input_marks _ _ v (marks.symm.trans hs)
      exact ⟨⟨.exceptional τ x,(frontMax_avoids τ).mpr avoid,old,hx⟩,rfl⟩

theorem highSites_nonempty {n : ℕ} (π : Equiv.Perm (Fin n)) (v : Fin (n+1))
    (hv : v.val<n) : (highSites π v).Nonempty := by
  apply Finset.card_pos.mp
  rw [count_high_sites]
  omega

noncomputable def gapNumber {n : ℕ} (π : Equiv.Perm (Fin n)) (v : Fin (n+1))
    (hv : v.val<n) :
    ↥(gaps (highSites π v) (highSites_nonempty π v hv)) ≃ Fin (n-v.val) :=
  Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,gap_count,count_high_sites])

noncomputable def highNumber {n : ℕ} (v : Fin (n+1)) :
    ↥(highSites (Equiv.refl (Fin n)) v) ≃ Fin (n-v.val) :=
  Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,count_high_sites])

noncomputable def Insertion.index {n : ℕ} (v : Fin (n+2)) (hv : v.val<n+1) :
    (e : Insertion n) → e.permitted v → Fin (n+1-v.val)
  | .ordinary π p, allowed =>
      gapNumber π v hv ⟨p,allowed.2.choose_spec⟩
  | .exceptional _ x, allowed =>
      highNumber v ⟨x,(highSite_iff (Equiv.refl _) v x).mpr allowed⟩

theorem first_low_excludes_max {n : ℕ} (π : Equiv.Perm (Fin (n+1))) (v : Fin (n+2))
    (hv : v.val<n+1) (low : ∀ j : Fin (n+1), j.val=0 → v.succAbove (π j)<v) :
    π 0≠Fin.last n := by
  intro h
  have hlow := low 0 rfl
  rw [h] at hlow
  exact ((threshold_above_gap v (Fin.last n)).mpr (show v.val≤n by omega)).not_gt hlow

noncomputable def insertionIndexEquiv {n : ℕ} (v : Fin (n+2))
    (S : Finset (Fin (n+1))) (below : InputBelow S v) (hv : v.val<n+1) :
    AdmissibleInsertion v S ≃ (MarkClass S × Fin (n+1-v.val)) := by
  let f (e : AdmissibleInsertion v S) : MarkClass S × Fin (n+1-v.val) :=
    (⟨e.val.input,e.property.1,e.property.2.1⟩,e.val.index v hv e.property.2.2)
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨a,_,_,ha⟩ ⟨b,_,_,hb⟩ eq
    have par : a.input=b.input := congrArg (fun t : MarkClass S × Fin (n+1-v.val) => t.1.val) eq
    have site : a.index v hv ha=b.index v hv hb := congrArg Prod.snd eq
    apply Subtype.ext
    cases a with
    | ordinary π p =>
      cases b with
      | ordinary σ q =>
        change π=σ at par
        subst σ
        have pos := congrArg Subtype.val ((gapNumber π v hv).injective site)
        change p=q at pos
        subst q
        rfl
      | exceptional τ x =>
        exact (first_low_excludes_max π v hv ha.1
          (congrArg (fun σ : Equiv.Perm (Fin (n+1)) => σ 0) par)).elim
    | exceptional τ x =>
      cases b with
      | ordinary π p =>
        exact (first_low_excludes_max π v hv hb.1
          (congrArg (fun σ : Equiv.Perm (Fin (n+1)) => σ 0) par.symm)).elim
      | exceptional σ y =>
        obtain rfl := frontMax_injective n par
        have val := congrArg Subtype.val ((highNumber v).injective site)
        change x=y at val
        subst y
        rfl
  · rintro ⟨⟨π,ha,hs⟩,k⟩
    have high := source_high_unmarked π v (hs ▸ below)
    rcases insertion_or_initial_largest π v high with low | head
    · let p := (gapNumber π v hv).symm k
      refine ⟨⟨.ordinary π p.val,ha,hs,low,highSites_nonempty π v hv,p.property⟩,?_⟩
      exact Prod.ext rfl ((gapNumber π v hv).apply_symm_apply k)
    · obtain ⟨τ,hτ,_⟩ := exists_unique_frontMax π head
      subst π
      let x := (highNumber v).symm k
      have hx := (highSite_iff (Equiv.refl _) v x.val).mp x.property
      refine ⟨⟨.exceptional τ x.val,ha,hs,hx⟩,?_⟩
      exact Prod.ext rfl ((highNumber v).apply_symm_apply k)

theorem nonleading_count {n : ℕ} (v : Fin (n+2)) (S : Finset (Fin (n+1)))
    (below : InputBelow S v) (hv : v.val<n+1) :
    Nat.card (NonleadingClass v S)=(n+1-v.val)*Nat.card (MarkClass S) := by
  have eq := (nonleadingInsertionEquiv v S below hv).symm.trans (insertionIndexEquiv v S below hv)
  simpa [Nat.card_prod,Nat.mul_comm] using Nat.card_congr eq

def restrictMarks (n : ℕ) (S : Finset ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun j => j.val∈S

@[simp] theorem mem_restrictMarks {n : ℕ} (S : Finset ℕ) (x : Fin n) :
    x∈restrictMarks n S ↔ x.val∈S := by simp [restrictMarks]

noncomputable def tally (n : ℕ) (S : Finset ℕ) := Nat.card (MarkClass (restrictMarks n S))

theorem restrictMarks_lift {n : ℕ} (S : Finset ℕ) (small : ∀ s∈S, s<n) :
    (restrictMarks n S).map Fin.castSuccEmb = restrictMarks (n+1) S := by
  ext x
  cases x using Fin.lastCases with
  | last =>
    have h : n∉S := fun hn => (Nat.lt_irrefl n) (small n hn)
    simp [Finset.mem_map,h]
  | cast x => simp [Finset.mem_map]

theorem restrictMarks_insert {n : ℕ} (S : Finset ℕ) (v : Fin (n+1)) (small : ∀ s∈S, s<v.val) :
    insert v ((restrictMarks n S).map v.succAboveEmb)=restrictMarks (n+1) (insert v.val S) := by
  ext x
  by_cases he : x=v
  · subst x
    simp
  · obtain ⟨u,rfl⟩ := Fin.exists_succAbove_eq he
    have hne : (v.succAbove u).val≠v.val := fun h => he (Fin.ext h)
    have hm : (v.succAbove u).val∈S ↔ u.val∈S := by
      by_cases hu : u.castSucc<v
      · rw [Fin.succAbove_of_castSucc_lt _ _ hu]
        rfl
      · have hb : v.val≤u.val := le_of_not_gt hu
        have hu' : u.val∉S := fun h => (not_lt_of_ge hb) (small _ h)
        have hh := (threshold_above_gap v u).mpr hb
        have hv' : (v.succAbove u).val∉S := fun h => (not_lt_of_ge hh.le) (small _ h)
        simp [hu',hv']
    simp [Finset.mem_map,he,hne,hm]

def markClassCondition {n : ℕ} (T : Finset (Fin n)) (P : Equiv.Perm (Fin n) → Prop) :
    {ρ : MarkClass T // P ρ.val} ≃
      {ρ : Equiv.Perm (Fin n) // Avoids ρ ∧ markedValues ρ=T ∧ P ρ} where
  toFun ρ := ⟨ρ.val.val,ρ.val.property.1,ρ.val.property.2,ρ.property⟩
  invFun ρ := ⟨⟨ρ.val,ρ.property.1,ρ.property.2.1⟩,ρ.property.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem split_count_by_head {n : ℕ} (T : Finset (Fin (n+1))) :
    Nat.card (MarkClass T)=
      Nat.card {ρ : Equiv.Perm (Fin (n+1)) // Avoids ρ ∧ markedValues ρ=T ∧ ρ 0=Fin.last n} +
      Nat.card {ρ : Equiv.Perm (Fin (n+1)) // Avoids ρ ∧ markedValues ρ=T ∧ ρ 0≠Fin.last n} := by
  classical
  let P (ρ : Equiv.Perm (Fin (n+1))) := ρ 0=Fin.last n
  have eq := (Equiv.sumCompl (fun ρ : MarkClass T => P ρ.val)).symm.trans
    (Equiv.sumCongr (markClassCondition T P) (markClassCondition T (fun ρ => ¬P ρ)))
  simpa [Nat.card_sum,P] using Nat.card_congr eq

/-- Growing the alphabet by one either prepends its maximum, or gives
exactly H+1 insertions per permutation on the previous alphabet. -/
theorem tally_insert_step (s H : ℕ) (S : Finset ℕ) (small : ∀ t∈S, t<s) :
    tally (s+H+2) (insert s S)=tally (s+H+1) (insert s S)+(H+1)*tally (s+H+1) S := by
  let v : Fin (s+H+2) := ⟨s,by omega⟩
  let U := restrictMarks (s+H+1) S
  let T := restrictMarks (s+H+1) (insert s S)
  let V := restrictMarks (s+H+2) (insert s S)
  have hv : v.val<s+H+1 := by dsimp [v]; omega
  have ub : InputBelow U v := by
    intro a ha
    exact small _ ((mem_restrictMarks S a).mp ha)
  have front : T.map Fin.castSuccEmb=V := by
    apply restrictMarks_lift
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · omega
    · have := small a ha
      omega
  have remove : insert v (U.map v.succAboveEmb)=V := restrictMarks_insert S v small
  have left : Nat.card {ρ : Equiv.Perm (Fin (s+H+2)) // Avoids ρ ∧ markedValues ρ=V ∧
      ρ 0=Fin.last (s+H+1)}=tally (s+H+1) (insert s S) := by
    rw [← front]
    exact leading_largest_count T
  have right := nonleading_count v U ub hv
  change Nat.card {ρ : Equiv.Perm (Fin (s+H+2)) // Avoids ρ ∧
      markedValues ρ=insert v (U.map v.succAboveEmb) ∧ ρ 0≠Fin.last (s+H+1)}=_ at right
  rw [remove] at right
  have stretch : s+H+1-v.val=H+1 := by dsimp [v]; omega
  change Nat.card (MarkClass V)=_
  rw [split_count_by_head,left,right,stretch]
  rfl

theorem maximum_unmarked {n : ℕ} (π : Equiv.Perm (Fin (n+1))) :
    Fin.last n ∉ markedValues π := by
  intro hm
  obtain ⟨_,l,_,hl⟩ := (mem_markedValues _ _).mp hm
  rw [π.apply_symm_apply] at hl
  exact (not_lt_of_ge (Fin.le_last _)) hl

theorem tally_largest_zero (s : ℕ) (S : Finset ℕ) : tally (s+1) (insert s S)=0 := by
  let T := restrictMarks (s+1) (insert s S)
  have last : Fin.last s∈T := (mem_restrictMarks _ _).mpr (Finset.mem_insert_self _ _)
  have : IsEmpty (MarkClass T) := ⟨fun ⟨π,_,hm⟩ => maximum_unmarked π (hm ▸ last)⟩
  exact Nat.card_of_isEmpty

theorem tally_empty (n : ℕ) : tally n ∅=1 := by
  unfold tally
  have h : restrictMarks n ∅=∅ := by ext j; simp
  rw [h,empty_marked_count]

theorem tally_insert_sum (s H : ℕ) (S : Finset ℕ) (small : ∀ t∈S, t<s) :
    tally (s+H+2) (insert s S)=∑ i∈range (H+1), (i+1)*tally (s+i+1) S := by
  induction H with
  | zero => simpa [tally_largest_zero] using tally_insert_step s 0 S small
  | succ H ih =>
    rw [tally_insert_step s (H+1) S small,Finset.sum_range_succ]
    rw [show s+(H+1)+1=s+H+2 by omega,ih]

/-- The least significant bit records the second-largest card. The greatest
card is always unmarked and has no corresponding bit. -/
def markCode (n : ℕ) (S : Finset ℕ) := ∑ s∈S, 2^(n-2-s)

theorem markCode_shift (s k : ℕ) (S : Finset ℕ) (small : ∀ t∈S, t<s) :
    markCode (s+k+1) S=2^k*markCode (s+1) S := by
  unfold markCode
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  have := small t ht
  rw [← pow_add]
  congr 1
  omega

theorem markCode_insert (s H : ℕ) (S : Finset ℕ) (small : ∀ t∈S, t<s) :
    markCode (s+H+2) (insert s S)=2^H*(2*markCode (s+1) S+1) := by
  have hs : s∉S := fun h => (Nat.lt_irrefl s) (small _ h)
  conv_lhs => unfold markCode
  rw [Finset.sum_insert hs]
  change 2^(s+H+2-2-s)+markCode (s+H+2) S=_
  rw [show s+H+2-2-s=H by omega,show s+H+2=s+(H+1)+1 by omega,
    markCode_shift s (H+1) S small,pow_succ]
  ring

/-- Rubey's refinement for every size and every possible marked set. -/
theorem tally_eq_binary (n : ℕ) (S : Finset ℕ) (valid : ∀ t∈S, t+1<n) :
    tally n S=binary (markCode n S) := by
  induction n using Nat.strong_induction_on generalizing S with
  | h n ih =>
    by_cases hs : S.Nonempty
    · let s := S.max' hs
      let U := S.erase s
      have mem : s∈S := S.max'_mem hs
      have small : ∀ t∈U, t<s := by
        intro t ht
        obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp ht
        exact lt_of_le_of_ne (S.le_max' t hmem) hne
      have dec : insert s U=S := Finset.insert_erase mem
      have bound := valid s mem
      let H := n-(s+2)
      have size : n=s+H+2 := by dsimp [H]; omega
      calc
        tally n S = ∑ i∈range (H+1), (i+1)*tally (s+i+1) U := by
          conv_lhs => rw [size,←dec]
          exact tally_insert_sum s H U small
        _ = ∑ i∈range (H+1), (i+1)*binary (2^i*markCode (s+1) U) := by
          apply Finset.sum_congr rfl
          intro i hi
          have ir := Finset.mem_range.mp hi
          have shorter : s+i+1<n := by omega
          rw [ih _ shorter U (by intro t ht; have := small t ht; omega),markCode_shift s i U small]
        _ = binary (markCode n S) := by
          conv_rhs => rw [size,←dec,markCode_insert s H U small]
          exact (binary_recurrence H (markCode (s+1) U)).symm
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
      simp [markCode,tally_empty]

abbrev PossibleMarks (n : ℕ) := ↥((range n).powerset)

def reflectedMarks (n : ℕ) (S : Finset ℕ) := S.image (fun t => n-1-t)

theorem reflection_preserves {n : ℕ} (S : PossibleMarks n) :
    reflectedMarks n S.val ⊆ range n := by
  rintro a ha
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp ha
  have h := Finset.mem_range.mp (Finset.mem_powerset.mp S.property ht)
  apply Finset.mem_range.mpr
  omega

theorem reflection_twice {n : ℕ} (S : PossibleMarks n) :
    reflectedMarks n (reflectedMarks n S.val)=S.val := by
  have inv (t) (ht : t∈S.val) : n-1-(n-1-t)=t := by
    have h := Finset.mem_range.mp (Finset.mem_powerset.mp S.property ht)
    omega
  ext t
  constructor
  · intro htwice
    obtain ⟨u,hu,he⟩ := Finset.mem_image.mp htwice
    obtain ⟨z,hz,he'⟩ := Finset.mem_image.mp hu
    subst u
    subst t
    rwa [inv z hz]
  · intro ht
    exact Finset.mem_image.mpr ⟨n-1-t,Finset.mem_image.mpr ⟨t,ht,rfl⟩,inv _ ht⟩

theorem markCode_as_powers {n : ℕ} (S : PossibleMarks n) :
    markCode (n+1) S.val = ∑ i∈reflectedMarks n S.val, 2^i := by
  unfold markCode reflectedMarks
  rw [Finset.sum_image]
  · rfl
  · intro i hi j hj he
    have a := Finset.mem_range.mp (Finset.mem_powerset.mp S.property hi)
    have b := Finset.mem_range.mp (Finset.mem_powerset.mp S.property hj)
    change n-1-i=n-1-j at he
    omega

noncomputable def codeEquiv (n : ℕ) : PossibleMarks n ≃ Fin (2^n) := by
  have bound (S : PossibleMarks n) : markCode (n+1) S.val < 2^n := by
    rw [markCode_as_powers S]
    apply Nat.geomSum_lt (by decide : 2≤2)
    exact fun k hk => Finset.mem_range.mp (reflection_preserves S hk)
  let f (S : PossibleMarks n) : Fin (2^n) := ⟨markCode (n+1) S.val,bound S⟩
  apply Equiv.ofBijective f
  apply (Fintype.bijective_iff_injective_and_card f).mpr
  constructor
  · intro S T he
    have h : markCode (n+1) S.val=markCode (n+1) T.val := congrArg Fin.val he
    rw [markCode_as_powers S,markCode_as_powers T] at h
    have r := Finset.geomSum_injective (n:=2) (by decide) h
    exact Subtype.ext ((reflection_twice S).symm.trans
      ((congrArg (reflectedMarks n) r).trans (reflection_twice T)))
  · simp [PossibleMarks,Finset.card_powerset]

@[simp] theorem codeEquiv_val {n : ℕ} (S : PossibleMarks n) :
    ((codeEquiv n) S).val=markCode (n+1) S.val := rfl

noncomputable def actualLabels {n : ℕ} (π : Equiv.Perm (Fin (n+1))) : PossibleMarks n := by
  refine ⟨(markedValues π).image Fin.val,Finset.mem_powerset.mpr ?_⟩
  intro t ht
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ht
  apply Finset.mem_range.mpr
  have hne : u≠Fin.last n := fun h => maximum_unmarked π (h ▸ hu)
  exact lt_of_le_of_ne (Fin.le_last u) (fun h => hne (Fin.ext h))

theorem restrict_actual {n : ℕ} (π : Equiv.Perm (Fin (n+1))) :
    restrictMarks (n+1) (actualLabels π).val=markedValues π := by
  ext u
  simp [actualLabels,Finset.mem_image,Fin.val_injective.eq_iff]

theorem actual_of_class {n : ℕ} (S : PossibleMarks n) (π : MarkClass (restrictMarks (n+1) S.val)) :
    actualLabels π.val=S := by
  apply Subtype.ext
  ext x
  change x∈(markedValues π.val).image Fin.val ↔ x∈S.val
  rw [π.property.2,Finset.mem_image]
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact (mem_restrictMarks _ _).mp hu
  · intro hx
    have hn := Finset.mem_range.mp (Finset.mem_powerset.mp S.property hx)
    let u : Fin (n+1) := ⟨x,by omega⟩
    exact ⟨u,(mem_restrictMarks _ _).mpr hx,rfl⟩

theorem count_by_marked_set (n : ℕ) :
    avoidanceCount (n+1)=∑ S : PossibleMarks n, tally (n+1) S.val := by
  classical
  let A := {π : Equiv.Perm (Fin (n+1)) // Avoids π}
  let f (π : A) := actualLabels π.val
  let fiber (S : PossibleMarks n) : {π : A // f π=S} ≃ MarkClass (restrictMarks (n+1) S.val) :=
    { toFun := fun π => ⟨π.val.val,π.val.property,(restrict_actual _).symm.trans
        (congrArg (fun u : PossibleMarks n => restrictMarks (n+1) u.val) π.property)⟩
      invFun := fun π => ⟨⟨π.val,π.property.1⟩,actual_of_class S π⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let eq := (Equiv.sigmaFiberEquiv f).symm.trans (Equiv.sigmaCongrRight fiber)
  have count : avoidanceCount (n+1)=Nat.card A := by
    simp [avoidanceCount,A,Nat.card_eq_fintype_card,Fintype.card_subtype]
  rw [count]
  simpa [Nat.card_sigma,tally] using Nat.card_congr eq

theorem dyadic_permutation_count (n : ℕ) :
    (∑ k∈range (2^n), binary k)=avoidanceCount (n+1) := by
  rw [count_by_marked_set]
  calc
    _ = ∑ k : Fin (2^n), binary k.val := (Fin.sum_univ_eq_sum_range _ _).symm
    _ = ∑ S : PossibleMarks n, binary (markCode (n+1) S.val) :=
      ((codeEquiv n).sum_comp (fun k : Fin (2^n) => binary k.val)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro S _
      apply (tally_eq_binary _ _ ?_).symm
      intro t ht
      have := Finset.mem_range.mp (Finset.mem_powerset.mp S.property ht)
      omega

/-- The original sequence and the count of actual avoiding permutations.
The only assumptions are the defining equations of the binary sequence. -/
theorem original_binary_permutation_count (b : ℕ → ℕ) (b0 : b 0=1)
    (step : ∀ h t, b (2^h*(2*t+1))=∑ i∈range (h+1), (i+1)*b (2^i*t))
    (n : ℕ) : (∑ k∈range (2^n), b k)=avoidanceCount (n+1) := by
  calc
    _ = walks n 0 := by simpa using source_recurrence_implies_dyadic_sum b b0 step n 0
    _ = _ := (dyadic_powered_catalan n).symm.trans (dyadic_permutation_count n)


end PoweredCatalanDyadic

/-!
# The coefficients of the powered Catalan generating function

Hrishikesh Huilgolkar, with AI assistance. Elizalde asks for a precise
asymptotic for the number of permutations avoiding 1–23–4. This development
starts from the production recurrence of David Callan. The complete
homogeneous polynomials below give the series in the collection manuscript.
-/

namespace PoweredCatalanSeries

open Finset Filter

/-- Coefficient of degree d in the product of (1−iz)⁻¹ for 0 ≤ i < m. -/
def productCoeff : ℕ → ℕ → ℕ
  | 0, _ => 1
  | d+1, m => ∑ i∈range m, i*productCoeff d (i+1)

theorem productCoeff_step (d m : ℕ) :
    productCoeff (d+1) (m+1)=productCoeff (d+1) m+m*productCoeff d (m+1) := by
  simp [productCoeff,Finset.sum_range_succ]

theorem productCoeff_bound (d m : ℕ) : productCoeff d m ≤ m^(2*d) := by
  induction d generalizing m with
  | zero => simp [productCoeff]
  | succ d ih =>
    calc
      productCoeff (d+1) m ≤ ∑ _i∈range m, m*m^(2*d) := by
        apply Finset.sum_le_sum
        intro i hi
        have hlt := Finset.mem_range.mp hi
        exact Nat.mul_le_mul hlt.le ((ih (i+1)).trans (Nat.pow_le_pow_left hlt _))
      _ = m^(2*(d+1)) := by simp; ring

theorem poisson_coeff_summable (j d : ℕ) :
    Summable (fun k : ℕ => (productCoeff d (j+k) : ℝ)/k.factorial) := by
  let C : ℝ := ((j+1 : ℕ):ℝ)^(2*d)
  have hmaj := (Real.summable_pow_div_factorial ((2:ℝ)^(2*d))).mul_left C
  refine Summable.of_nonneg_of_le (fun k => by positivity) ?_ hmaj
  · intro k
    have hj : j+k≤(j+1)*2^k := by
      have hk : k < 2^k := Nat.lt_two_pow_self
      calc j+k ≤ (j+1)*(k+1) := by nlinarith
           _ ≤ _ := Nat.mul_le_mul_left _ hk
    have hp := (productCoeff_bound d (j+k)).trans (Nat.pow_le_pow_left hj (2*d))
    have q : productCoeff d (j+k) ≤ (j+1)^(2*d)*(2^(2*d))^k := by
      simpa [mul_pow,←pow_mul,Nat.mul_comm k (2*d)] using hp
    rw [←mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    dsimp [C]
    exact_mod_cast q

/-- The coefficient of z^d in the manuscript's Q_j(z). -/
noncomputable def Q (j d : ℕ) : ℝ := ∑' k : ℕ, (productCoeff d (j+k):ℝ)/k.factorial

theorem Q_const (j : ℕ) : Q j 0=Real.exp 1 := by
  unfold Q
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  simp [productCoeff]

private theorem shifted_point (j d k : ℕ) :
    ((k+1:ℕ):ℝ)*productCoeff d (j+1+(k+1))/((k+1).factorial:ℝ) =
    (productCoeff d (j+2+k):ℝ)/k.factorial := by
  rw [show j+1+(k+1)=j+2+k by omega, Nat.factorial_succ]
  push_cast
  field_simp

private theorem shifted_sum (j d : ℕ) :
    HasSum (fun k : ℕ => (k:ℝ)*productCoeff d (j+1+k)/k.factorial) (Q (j+2) d) := by
  have ht : HasSum (fun k : ℕ => (((k+1:ℕ):ℝ)*productCoeff d (j+1+(k+1)) /
      ((k+1).factorial:ℝ))) (Q (j+2) d) := by
    simpa only [shifted_point, Q] using (poisson_coeff_summable (j+2) d).hasSum
  have hs : Summable (fun k : ℕ => (k:ℝ)*productCoeff d (j+1+k)/k.factorial) :=
    (summable_nat_add_iff 1).mp ht.summable
  have hval := hs.tsum_eq_zero_add
  simp only [Nat.cast_zero, zero_mul, zero_div, zero_add, ht.tsum_eq] at hval
  rw [← hval]
  exact hs.hasSum

/-- The coefficient recurrence from the factorial shift in the series for Q. -/
theorem Q_step (j d : ℕ) :
    Q (j+1) (d+1) = Q j (d+1) + j * Q (j+1) d + Q (j+2) d := by
  apply HasSum.unique (poisson_coeff_summable (j+1) (d+1)).hasSum
  have hr := (((poisson_coeff_summable j (d+1)).hasSum.add
    ((poisson_coeff_summable (j+1) d).hasSum.mul_left (j:ℝ))).add (shifted_sum j d))
  unfold Q at *
  convert hr using 1
  funext k
  rw [show j+1+k=j+k+1 by omega, productCoeff_step]
  push_cast
  ring

/-- Coefficients of the denominator Q₀ − z Q₁. -/
noncomputable def denominator : ℕ → ℝ
  | 0 => Q 0 0
  | n+1 => Q 0 (n+1)-Q 1 n

private theorem Q_production (j n : ℕ) :
    Q (j+1) (n+1) = denominator (n+1) + Q (j+2) n +
      ∑ i∈range (j+1), ((i+1:ℕ):ℝ)*Q (i+1) n := by
  induction j with
  | zero =>
    have hs := Q_step 0 n
    simp [denominator] at hs ⊢
    linarith
  | succ j ih =>
    rw [Finset.sum_range_succ]
    have hs := Q_step (j+1) n
    push_cast at ih hs ⊢
    linarith

/-- The Cauchy product of Callan's walk counts and the denominator recovers
the numerator at every starting level. The uniqueness of this coefficient
recursion gives the formal quotient without analytic convergence in z. -/
theorem walk_coefficient_identity (walks : ℕ → ℕ → ℕ)
    (h0 : ∀ h, walks 0 h = 1)
    (hnext : ∀ t h, walks (t+1) h = walks t (h+1) +
      ∑ i∈range (h+1), (i+1)*walks t i)
    (n j : ℕ) :
    (∑ t∈range (n+1), denominator (n-t)*(walks t j:ℝ)) = Q (j+1) n := by
  induction n generalizing j with
  | zero => simp [h0, denominator, Q_const]
  | succ n ih =>
    rw [Finset.sum_range_succ', Q_production, h0]
    simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, Nat.cast_one, mul_one]
    simp_rw [hnext]
    push_cast
    simp_rw [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
    rw [Finset.sum_comm (s:=range (n+1)) (t:=range (j+1))]
    conv_lhs =>
      enter [1,2,2,i,2,t]
      rw [mul_left_comm]
    simp_rw [← Finset.mul_sum, ih]
    ring

theorem productCoeff_stirling (d k : ℕ) :
    productCoeff d (k+1) = Nat.stirlingSecond (k+d) k := by
  induction d generalizing k with
  | zero => simp [productCoeff, Nat.stirlingSecond_self]
  | succ d ih =>
    induction k with
    | zero => simp [productCoeff]
    | succ k hk =>
      rw [productCoeff_step, hk, ih]
      rw [show k+1+(d+1)=(k+1+d)+1 by omega, Nat.stirlingSecond_succ_succ]
      rw [show k+(d+1)=k+1+d by omega]
      ring


end PoweredCatalanSeries

/-! Hrishikesh Huilgolkar, with AI assistance. The formal generating function
of actual permutations avoiding Elizalde's pattern 1–23–4, derived from
Callan's walk recurrence and the coefficientwise factorial sums Q. -/

namespace PoweredCatalanSeries

open Finset PowerSeries
open PoweredCatalanDyadic

noncomputable def qSeries (j : ℕ) : PowerSeries ℝ := PowerSeries.mk (Q j)

noncomputable def productSeries (m : ℕ) : PowerSeries ℝ :=
  PowerSeries.mk (fun d => (productCoeff d m:ℝ))

private theorem factor_step (m : ℕ) :
    productSeries (m+1) * (1-X*C (m:ℝ)) = productSeries m := by
  rw [mul_sub, mul_one, ←mul_assoc, mul_comm (productSeries _) X, mul_assoc]
  ext d
  cases d with
  | zero => simp [productSeries, productCoeff]
  | succ d =>
    simp only [map_sub, coeff_succ_X_mul, coeff_mul_C, productSeries, coeff_mk,
      productCoeff_step, Nat.cast_add, Nat.cast_mul]
    ring

theorem product_series_factors (m : ℕ) :
    productSeries m * (∏ i∈range m, (1-X*C (i:ℝ))) = 1 := by
  induction m with
  | zero =>
    simp only [range_zero, prod_empty, mul_one]
    ext d
    cases d <;> simp [productSeries, productCoeff]
  | succ m ih =>
    rw [prod_range_succ, mul_comm (∏ i∈range m, (1-X*C (i:ℝ))) _, ←mul_assoc,
      factor_step, ih]

private theorem denominator_series :
    PowerSeries.mk denominator = qSeries 0 - X*qSeries 1 := by
  ext n
  cases n with
  | zero => simp [denominator, qSeries]
  | succ n => simp [denominator, qSeries, coeff_succ_X_mul]

/-- G counts nonempty avoiders, shifted by one. -/
noncomputable def nonemptySeries : PowerSeries ℝ :=
  PowerSeries.mk (fun n => (avoidanceCount (n+1):ℝ))

private theorem nonempty_identity :
    nonemptySeries * PowerSeries.mk denominator = qSeries 1 := by
  ext n
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [nonemptySeries, qSeries, coeff_mk]
  have h := walk_coefficient_identity walks (by intro j; rfl)
    (by intro t j; rfl) n 0
  have heq (t : ℕ) : walks t 0 = avoidanceCount (t+1) :=
    (dyadic_powered_catalan t).symm.trans (dyadic_permutation_count t)
  simpa only [zero_add, heq, mul_comm] using h

noncomputable def avoidanceSeries : PowerSeries ℝ :=
  PowerSeries.mk (fun n => (avoidanceCount n:ℝ))

private theorem avoidanceSeries_eq : avoidanceSeries = 1+X*nonemptySeries := by
  ext n
  cases n with
  | zero =>
    have hempty : ∀ π : Equiv.Perm (Fin 0), Avoids π := by
      intro π
      rintro ⟨i, _⟩
      exact i.elim0
    simp [avoidanceSeries, avoidanceCount, hempty]
  | succ n => simp [avoidanceSeries, nonemptySeries, coeff_succ_X_mul]

/-- The full ordinary generating function satisfies A(z)(Q₀(z)−zQ₁(z))=Q₀(z).
The denominator has constant term exp(1), so the product identity uniquely
specifies A over the ring of real formal power series. -/
theorem avoidance_generating_function :
    avoidanceSeries * (qSeries 0-X*qSeries 1) = qSeries 0 := by
  rw [avoidanceSeries_eq, ←denominator_series, add_mul, one_mul,
    mul_assoc, nonempty_identity, denominator_series]
  ring

theorem denominator_constant : PowerSeries.coeff 0 (qSeries 0-X*qSeries 1)=Real.exp 1 := by
  rw [←denominator_series, coeff_mk]
  exact Q_const 0


end PoweredCatalanSeries

/-! The factorial ratios in the positive-moment representation of the
powered Catalan sequence. Hrishikesh Huilgolkar, with AI assistance. -/

namespace PoweredCatalanSeries
open Filter Finset
open scoped Topology

/-- This finite product is j^k j!/(j+k)!. -/
noncomputable def ratio (j k : ℕ) : ℝ :=
  ∏ t∈range k, (j:ℝ)/((j:ℝ)+(t+1:ℕ))

theorem ratio_nonneg (j k : ℕ) : 0 ≤ ratio j k := by
  unfold ratio
  exact Finset.prod_nonneg (by intros; positivity)

theorem ratio_le_one (j k : ℕ) : ratio j k ≤ 1 := by
  apply Finset.prod_le_one (by intros; positivity)
  intro t ht
  apply (div_le_one (by positivity)).mpr
  linarith [Nat.cast_nonneg (t+1 : ℕ) (α:=ℝ)]

theorem ratio_factorials (j k : ℕ) :
    ratio j k = (j:ℝ)^k * j.factorial / (j+k).factorial := by
  induction k with
  | zero => simp [ratio, Nat.factorial_ne_zero]
  | succ k ih =>
    rw [ratio, Finset.prod_range_succ, ←ratio, ih, pow_succ,
      show j+(k+1)=j+k+1 by omega, Nat.factorial_succ]
    push_cast
    rw [show (j:ℝ)+((k:ℝ)+1)=(j+k+1:ℝ) by ring]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring

theorem ratio_tendsto (k : ℕ) : Tendsto (fun j => ratio j k) atTop (𝓝 1) := by
  induction k with
  | zero => simp [ratio]
  | succ k ih =>
    simp only [ratio, Finset.prod_range_succ] at *
    simpa using ih.mul (tendsto_natCast_div_add_atTop ((k+1:ℕ):ℝ))

noncomputable def correction (j : ℕ) : ℝ :=
  ∑' k : ℕ, (-1:ℝ)^k / k.factorial * ratio j k

private theorem term_bound (j k : ℕ) :
    ‖(-1:ℝ)^k / k.factorial * ratio j k‖ ≤ (1:ℝ)/k.factorial := by
  rw [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, Real.norm_of_nonneg
    (Nat.cast_nonneg _), Real.norm_of_nonneg (ratio_nonneg j k)]
  exact mul_le_of_le_one_right (by positivity) (ratio_le_one j k)

theorem correction_tendsto : Tendsto correction atTop (𝓝 (Real.exp (-1))) := by
  have hsum : Summable (fun k : ℕ => (1:ℝ)/k.factorial) := by
    simpa using Real.summable_pow_div_factorial 1
  have h := tendsto_tsum_of_dominated_convergence hsum
    (f:=fun j k : ℕ => (-1:ℝ)^k / k.factorial * ratio j k)
    (g:=fun k : ℕ => (-1:ℝ)^k / k.factorial)
    (fun k => by simpa using (ratio_tendsto k).const_mul ((-1:ℝ)^k/k.factorial))
    (Eventually.of_forall term_bound)
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  change Tendsto (fun j => ∑' k : ℕ, (-1:ℝ)^k/k.factorial * ratio j k) atTop _
  simpa [tsum_apply] using h

end PoweredCatalanSeries

/-! Elementary finite differences for the Stirling expansion used to obtain
the moments of the powered Catalan generating series. -/

namespace PoweredCatalanSeries
open Finset Function

private def diff (f : ℕ → ℝ) (k x : ℕ) : ℝ := (fwdDiff 1)^[k] f x

private theorem diff_zero (f : ℕ → ℝ) (x : ℕ) : diff f 0 x = f x := rfl

private theorem diff_succ (f : ℕ → ℝ) (k x : ℕ) :
    diff f (k+1) x = diff f k (x+1) - diff f k x := by
  simp only [diff, Function.iterate_succ_apply', fwdDiff]

private theorem diff_const_succ (c : ℝ) (k x : ℕ) :
    diff (fun _ => c) (k+1) x = 0 := by
  induction k generalizing x with
  | zero => simp [diff_succ, diff_zero]
  | succ k ih => simp [diff_succ _ (k+1), ih]

private theorem diff_times (f : ℕ → ℝ) (k x : ℕ) :
    diff (fun t => (t:ℝ)*f t) (k+1) x =
      ((x:ℝ)+k+1)*diff f (k+1) x + ((k:ℝ)+1)*diff f k x := by
  induction k generalizing x with
  | zero =>
    simp [diff_succ, diff_zero]
    ring
  | succ k ih =>
    rw [diff_succ (fun t => (t:ℝ)*f t) (k+1), ih, ih, diff_succ f (k+1)]
    rw [diff_succ f k x]
    push_cast
    ring

private theorem diff_pow (n k : ℕ) :
    diff (fun x : ℕ => (x:ℝ)^n) k 0 = (k.factorial:ℝ) * Nat.stirlingSecond n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [diff_zero]
    | succ k => simp [diff_const_succ]
  | succ n ih =>
    cases k with
    | zero => simp [diff_zero]
    | succ k =>
      simp_rw [pow_succ' (_:ℝ) n, diff_times]
      rw [ih, ih, Nat.stirlingSecond_succ_succ, Nat.factorial_succ]
      push_cast
      ring

/-- The exact finite signed-power expansion of a Stirling number, including
the empty case. -/
theorem factorial_stirling_expansion (n k : ℕ) :
    (k.factorial:ℝ) * Nat.stirlingSecond n k =
      ∑ j ∈ range (k+1), (-1:ℝ)^(k-j) * (k.choose j:ℝ) * (j:ℝ)^n := by
  rw [← diff_pow, diff, fwdDiff_iter_eq_sum_shift]
  simp [zsmul_eq_mul]


theorem powers_from_stirling (n j : ℕ) : (j:ℝ)^n =
    ∑ k∈range (n+1), ((j.choose k:ℝ)*k.factorial)*(Nat.stirlingSecond n k:ℝ) := by
  let f (k : ℕ) : ℝ := ((j.choose k:ℝ)*k.factorial)*(Nat.stirlingSecond n k:ℝ)
  have hn := shift_eq_sum_fwdDiff_iter (1:ℕ) (fun x : ℕ => (x:ℝ)^n) j 0
  have hd (k : ℕ) : ((fwdDiff (1:ℕ))^[k] (fun x : ℕ => (x:ℝ)^n)) 0 =
      (k.factorial:ℝ) * Nat.stirlingSecond n k := diff_pow n k
  have h : (j:ℝ)^n = ∑ k∈range (j+1), f k := by
    simpa [nsmul_eq_mul,hd,f,mul_assoc] using hn
  rw [h]
  change (∑ k∈range (j+1), f k) = ∑ k∈range (n+1), f k
  obtain hj|hj := le_total j n
  · apply Finset.sum_subset (range_mono (by omega))
    intro k _ hk
    have hkt : j < k := by simp only [mem_range,not_lt] at hk; omega
    simp [f,Nat.choose_eq_zero_of_lt hkt]
  · symm
    apply Finset.sum_subset (range_mono (by omega))
    intro k _ hk
    have hkt : n < k := by simp only [mem_range,not_lt] at hk; omega
    simp [f,Nat.stirlingSecond_eq_zero_of_lt hkt]

end PoweredCatalanSeries

/-! Hrishikesh Huilgolkar, with AI assistance. The finite Stirling expansion
and an absolutely convergent triangular sum give the moment measure for Q₁. -/
namespace PoweredCatalanSeries
open Finset

theorem correction_interval (j : ℕ) : 1/((j:ℝ)+1) ≤ correction j ∧ correction j ≤ 1 := by
  let f : ℕ → ℝ := fun k => ratio j k / k.factorial
  have hpos : ∀ k, 0 ≤ f k := by
    intro k
    exact div_nonneg (ratio_nonneg _ _) (by positivity)
  have hf : Summable f := by
    refine Summable.of_nonneg_of_le hpos ?_ (Real.summable_pow_div_factorial 1)
    intro k
    simp only [one_pow]
    exact div_le_div_of_nonneg_right (ratio_le_one _ _) (by positivity)
  have hmono : Antitone f := by
    apply antitone_nat_of_succ_le
    intro k
    have hk : ratio j (k+1) ≤ ratio j k := by
      rw [ratio, prod_range_succ, ← ratio]
      apply mul_le_of_le_one_right (ratio_nonneg _ _)
      apply (div_le_one (by positivity)).mpr
      linarith [Nat.cast_nonneg (k+1) (α:=ℝ)]
    dsimp [f]
    apply div_le_div₀ (ratio_nonneg _ _) hk (by positivity)
    exact_mod_cast Nat.factorial_le (Nat.le_succ k)
  have heq : (∑' k : ℕ, (-1:ℝ)^k * f k) = correction j := by
    unfold correction
    congr 1
    funext k
    dsimp [f]
    ring
  have h := hf.tendsto_alternating_series_tsum
  rw [heq] at h
  have hlo := Antitone.alternating_series_le_tendsto h hmono 1
  have hhi := Antitone.tendsto_le_alternating_series h hmono 0
  norm_num [f, ratio, Finset.sum_range_succ] at hlo hhi
  constructor
  · have heq : 1/((j:ℝ)+1) = 1-(j:ℝ)/((j:ℝ)+1) := by field_simp; ring
    rw [heq]
    linarith
  · exact hhi

theorem correction_bounds (j : ℕ) : 0 < correction j ∧ correction j ≤ 1 :=
  ⟨lt_of_lt_of_le (by positivity) (correction_interval j).1, (correction_interval j).2⟩

noncomputable def baseMoment (m j : ℕ) : ℝ :=
  (j:ℝ)^(m+j)/(j.factorial:ℝ)^2

private noncomputable def triangleTerm (m : ℕ) (p : ℕ × ℕ) : ℝ :=
  baseMoment m p.1 * ((-1:ℝ)^p.2 / p.2.factorial * ratio p.1 p.2)

private theorem baseMoment_summable (m : ℕ) : Summable (baseMoment m) := by
  refine Summable.of_nonneg_of_le (fun j => by unfold baseMoment; positivity) ?_
    (Real.summable_pow_div_factorial ((2:ℝ)^m * Real.exp 1))
  intro j
  have hpow : (j:ℝ)^m ≤ ((2:ℝ)^m)^j := by
    have hn : j ≤ 2^j := Nat.le_of_lt Nat.lt_two_pow_self
    have hp := Nat.pow_le_pow_left hn m
    rw [←pow_mul, Nat.mul_comm] at hp
    rw [←pow_mul]
    exact_mod_cast hp
  have hexp := Real.pow_div_factorial_le_exp (x:=(j:ℝ)) (by positivity) j
  rw [show (j:ℝ)=(j:ℝ)*1 by ring, Real.exp_nat_mul] at hexp
  simp only [mul_one] at hexp
  calc
    baseMoment m j = (j:ℝ)^m * ((j:ℝ)^j / j.factorial) / j.factorial := by
      simp [baseMoment, pow_add, pow_two, div_eq_mul_inv, mul_inv_rev]
      ring
    _ ≤ ((2:ℝ)^m)^j * Real.exp 1 ^ j / j.factorial := by gcongr
    _ = _ := by rw [mul_pow]

private theorem triangle_summable (m : ℕ) : Summable (triangleTerm m) := by
  have hf : Summable (fun k : ℕ => (1:ℝ)/k.factorial) := by
    simpa using Real.summable_pow_div_factorial 1
  have h := (baseMoment_summable m).mul_of_nonneg hf (fun i => by unfold baseMoment; positivity)
    (fun _ => by positivity)
  apply h.of_norm_bounded
  intro p
  have hb : 0 ≤ baseMoment m p.1 := by unfold baseMoment; positivity
  rw [triangleTerm, norm_mul, Real.norm_of_nonneg hb]
  apply mul_le_mul_of_nonneg_left _ hb
  rw [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow,
    Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (ratio_nonneg _ _)]
  exact mul_le_of_le_one_right (by positivity) (ratio_le_one _ _)

private theorem triangle_antidiagonal (m k : ℕ) :
    (∑ p∈Finset.HasAntidiagonal.antidiagonal k, triangleTerm m p) =
      (productCoeff m (1+k):ℝ)/k.factorial := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Nat.add_comm 1 k, productCoeff_stirling]
  have hf := factorial_stirling_expansion (k+m) k
  have hk : (k.factorial:ℝ) ≠ 0 := by positivity
  calc
    _ = (∑ j∈range (k+1), (-1:ℝ)^(k-j) * (k.choose j:ℝ) * (j:ℝ)^(k+m)) /
        (k.factorial:ℝ)^2 := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j hj
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
      have hplus : j+(k-j)=k := by omega
      have hc : (k.choose j:ℝ) * (j.factorial:ℝ) * ((k-j).factorial:ℝ) = (k.factorial:ℝ) :=
        by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjk
      simp only [triangleTerm, baseMoment, ratio_factorials, hplus]
      rw [show k+m=(m+j)+(k-j) by omega, pow_add]
      field_simp
      rw [← hc]
      ring
    _ = _ := by rw [←hf]; field_simp

theorem Q_one_moment (m : ℕ) :
    Q 1 m = ∑' j : ℕ, baseMoment m j * correction j := by
  have hs := triangle_summable m
  let e := Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A:=ℕ)
  have hdiag : (∑' p : ℕ × ℕ, triangleTerm m p) =
      ∑' k : ℕ, ∑ p∈Finset.HasAntidiagonal.antidiagonal k, triangleTerm m p := by
    rw [← e.tsum_eq (triangleTerm m)]
    have hs' : Summable (fun c => triangleTerm m (e c)) := e.summable_iff.mpr hs
    rw [hs'.tsum_sigma' (fun k => (hasSum_fintype _).summable)]
    congr 1
    funext k
    rw [tsum_fintype]
    exact Finset.sum_finset_coe (triangleTerm m) (Finset.HasAntidiagonal.antidiagonal k)
  calc
    Q 1 m = ∑' k : ℕ, ∑ p∈Finset.HasAntidiagonal.antidiagonal k, triangleTerm m p := by
      simp only [Q, triangle_antidiagonal]
    _ = _ := hdiag.symm
    _ = _ := by
      rw [hs.tsum_prod]
      congr 1
      funext j
      simp only [triangleTerm, correction, tsum_mul_left]


noncomputable def momentTerm (m j : ℕ) : ℝ := baseMoment m j * correction j

theorem momentTerm_summable (m : ℕ) : Summable (momentTerm m) := by
  have hpos (j : ℕ) : 0 ≤ baseMoment m j := by unfold baseMoment; positivity
  exact Summable.of_nonneg_of_le
    (fun j => mul_nonneg (hpos j) (correction_bounds j).1.le)
    (fun j => mul_le_of_le_one_right (hpos j) (correction_bounds j).2)
    (baseMoment_summable m)

theorem momentTerm_succ (m j : ℕ) :
    momentTerm (m+1) j = (j:ℝ)*momentTerm m j := by
  unfold momentTerm baseMoment
  rw [show m+1+j=(m+j)+1 by omega, pow_succ]
  ring

theorem Q_one_pos (m : ℕ) : 0 < Q 1 m := by
  rw [Q_one_moment]
  change 0 < ∑' j, momentTerm m j
  have h : 0 < momentTerm m 1 := by simpa [momentTerm,baseMoment] using (correction_bounds 1).1
  exact h.trans_le ((momentTerm_summable m).le_tsum 1 (fun j _ => by
    apply mul_nonneg _ (correction_bounds j).1.le; unfold baseMoment; positivity))

theorem Q_one_logconvex (m : ℕ) : (Q 1 (m+1))^2 ≤ Q 1 m * Q 1 (m+2) := by
  let c := Q 1 (m+1) / Q 1 m
  have h (j : ℕ) :
      momentTerm (m+2) j + c^2*momentTerm m j - (2*c)*momentTerm (m+1) j =
        ((j:ℝ)-c)^2 * momentTerm m j := by
    rw [momentTerm_succ (m+1), momentTerm_succ m]
    ring
  have hp : 0 ≤ ∑' j, (momentTerm (m+2) j + c^2*momentTerm m j - (2*c)*momentTerm (m+1) j) := by
    apply tsum_nonneg
    intro j
    rw [h]
    have hb : 0 ≤ baseMoment m j := by unfold baseMoment; positivity
    exact mul_nonneg (sq_nonneg _) (mul_nonneg hb (correction_bounds j).1.le)
  rw [((momentTerm_summable (m+2)).add ((momentTerm_summable m).mul_left _)).tsum_sub
    ((momentTerm_summable (m+1)).mul_left _),
    (momentTerm_summable (m+2)).tsum_add ((momentTerm_summable m).mul_left _)] at hp
  simp only [tsum_mul_left, momentTerm, ←Q_one_moment] at hp
  have hm := Q_one_pos m
  dsimp [c] at hp
  field_simp at hp
  nlinarith


open Filter Real
open scoped Topology

/-- The weight correction to the Touchard moment measure at an individual
positive integer, normalized so its limit is exp(-1). -/
theorem stirling_weight_limit :
    Tendsto (fun j : ℕ => correction j *
      (Real.sqrt (2*j*Real.pi)*((j:ℝ)/Real.exp 1)^j / j.factorial))
      atTop (𝓝 (Real.exp (-1))) := by
  have h : Tendsto (fun j : ℕ => Real.sqrt (2*j*Real.pi)*((j:ℝ)/Real.exp 1)^j /
      j.factorial) atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one (Eventually.of_forall
      (fun n : ℕ => (by positivity : (n.factorial:ℝ) ≠ 0)))).mp
      Stirling.factorial_isEquivalent_stirling.symm
  simpa using correction_tendsto.mul h

end PoweredCatalanSeries

/-! Growth estimates from the positive moment representation. -/
namespace PoweredCatalanSeries
open Filter Real Finset
open scoped Topology

theorem moment_power (n j : ℕ) : momentTerm n j = (j:ℝ)^n * momentTerm 0 j := by
  induction n with
  | zero => simp
  | succ n ih => rw [momentTerm_succ, ih, pow_succ]; ring

theorem moment_nonneg (n j : ℕ) : 0 ≤ momentTerm n j := by
  apply mul_nonneg _ (correction_bounds j).1.le
  unfold baseMoment
  positivity

theorem positive_weight (j : ℕ) (hj : 0 < j) : 0 < momentTerm 0 j := by
  apply mul_pos _ (correction_bounds j).1
  unfold baseMoment
  positivity

theorem mass_le_Q (n j : ℕ) : momentTerm n j ≤ Q 1 n := by
  rw [Q_one_moment]
  exact (momentTerm_summable n).le_tsum j (fun k _ => moment_nonneg n k)

/-- Every fixed exponential is negligible beside the moments. -/
theorem powers_over_Q (k : ℕ) :
    Tendsto (fun n : ℕ => (k:ℝ)^n / Q 1 n) atTop (𝓝 0) := by
  let j := k+1
  have hj : 0 < (j:ℝ) := by dsimp [j]; positivity
  have hw := positive_weight j (by omega)
  have hk : (k:ℝ)/(j:ℝ) < 1 := (div_lt_one hj).mpr (by dsimp [j]; push_cast; linarith)
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (by positivity) hj.le) hk).div_const
    (momentTerm 0 j)
  apply squeeze_zero (fun n => div_nonneg (by positivity) (Q_one_pos n).le) _ (by simpa using hlim)
  intro n
  have h := mass_le_Q n j
  rw [moment_power] at h
  rw [div_pow, div_div]
  exact div_le_div_of_nonneg_left (by positivity) (mul_pos (pow_pos hj _) hw) h


private theorem next_moment_bound (k n : ℕ) :
    (k:ℝ)*Q 1 n ≤ Q 1 (n+1) + (k:ℝ)^(n+1)*Q 1 0 := by
  have h (j : ℕ) : (k:ℝ)*momentTerm n j ≤
      momentTerm (n+1) j + (k:ℝ)^(n+1)*momentTerm 0 j := by
    by_cases hj : j < k
    · apply le_add_of_nonneg_of_le (moment_nonneg _ _)
      rw [moment_power n j, pow_succ]
      have hh : (j:ℝ)^n ≤ (k:ℝ)^n := pow_le_pow_left₀ (by positivity) (by exact_mod_cast hj.le) n
      calc
        (k:ℝ)*((j:ℝ)^n * momentTerm 0 j) = ((j:ℝ)^n * k)*momentTerm 0 j := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg _)) (moment_nonneg 0 j)
    · rw [momentTerm_succ]
      apply le_add_of_le_of_nonneg
      · exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_of_not_gt hj) (moment_nonneg n j)
      · exact mul_nonneg (by positivity) (moment_nonneg _ _)
  have hl := (momentTerm_summable n).mul_left (k:ℝ)
  have ht := (momentTerm_summable 0).mul_left ((k:ℝ)^(n+1))
  have hh := hl.tsum_le_tsum h ((momentTerm_summable (n+1)).add ht)
  rw [(momentTerm_summable (n+1)).tsum_add ht] at hh
  simpa only [tsum_mul_left, momentTerm, ←Q_one_moment] using hh

/-- The ratio of two successive moments tends to infinity. -/
theorem successive_Q_growth : Tendsto (fun n => Q 1 (n+1)/Q 1 n) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  obtain ⟨k,hk⟩ := exists_nat_gt b
  have small := (powers_over_Q k).const_mul ((k:ℝ)*Q 1 0)
  have hl : Tendsto (fun n : ℕ => (k:ℝ) - ((k:ℝ)*Q 1 0)*((k:ℝ)^n / Q 1 n))
      atTop (𝓝 (k:ℝ)) := by simpa using tendsto_const_nhds.sub small
  filter_upwards [hl.eventually (lt_mem_nhds hk)] with n hn
  have hb := next_moment_bound k n
  have hq := Q_one_pos n
  rw [le_div_iff₀ hq]
  field_simp at hn
  rw [pow_succ] at hb
  nlinarith

theorem previous_Q_negligible : Tendsto (fun n => Q 1 n/Q 1 (n+1)) atTop (𝓝 0) := by
  simpa [Function.comp_def] using (tendsto_inv_atTop_zero.comp successive_Q_growth)


set_option maxHeartbeats 800000 in
private theorem Q_zero_bound (n k : ℕ) :
    Q 0 (n+1) ≤ Q 1 (n+1) / ((k:ℝ)+1) +
      ((k^2:ℕ):ℝ)^(n+1)*Real.exp 1 := by
  let d := n+1
  let a : ℕ → ℝ := fun i => (productCoeff d (1+i):ℝ)/i.factorial
  let h : ℕ → ℝ := fun i => (productCoeff d (i+1):ℝ)/(i+1).factorial
  have ha : Summable a := poisson_coeff_summable 1 d
  have hb := poisson_coeff_summable 0 d
  have hbase : Summable (fun i : ℕ => (productCoeff d i:ℝ)/i.factorial) := by
    simpa only [Nat.zero_add] using hb
  have hh := (summable_nat_add_iff (f:=fun i : ℕ => (productCoeff d i:ℝ)/i.factorial) 1).mpr hbase
  have hsum : Q 0 d = ∑' i, h i := by
    have ht := hb.tsum_eq_zero_add
    have hz : productCoeff d 0=0 := by simp [d,productCoeff]
    simpa only [Q,h,Nat.zero_add,hz,Nat.cast_zero,zero_div,zero_add] using ht
  have hf : Summable (fun i : ℕ => (1:ℝ)/i.factorial) := by simpa using Real.summable_pow_div_factorial 1
  have hx (i : ℕ) : h i ≤ a i/((k:ℝ)+1) + ((k^2:ℕ):ℝ)^d * (1/(i.factorial:ℝ)) := by
    have hapos : 0 ≤ a i := by dsimp [a]; positivity
    have hsplit : h i = a i / ((i:ℝ)+1) := by
      dsimp [h,a]
      rw [Nat.add_comm 1 i, Nat.factorial_succ, div_div, mul_comm (i.factorial:ℝ)]
      push_cast
      rfl
    rw [hsplit]
    by_cases hki : k ≤ i
    · apply le_add_of_le_of_nonneg _ (by positivity)
      exact div_le_div_of_nonneg_left hapos (by positivity) (by exact_mod_cast Nat.add_le_add_right hki 1)
    · apply le_add_of_nonneg_of_le (div_nonneg hapos (by positivity))
      apply le_trans (div_le_self hapos (by linarith [Nat.cast_nonneg (α:=ℝ) i]))
      have hi : 1+i ≤ k := by omega
      have hp := (productCoeff_bound d (1+i)).trans (Nat.pow_le_pow_left hi (2*d))
      rw [pow_mul] at hp
      dsimp [a]
      rw [←mul_div_assoc,mul_one]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hp) (by positivity)
  have hbound := hh.tsum_le_tsum hx ((ha.div_const _).add (hf.mul_left _))
  rw [(ha.div_const _).tsum_add (hf.mul_left _), tsum_mul_left, tsum_div_const] at hbound
  have he : (∑' i : ℕ, (1:ℝ)/i.factorial) = Real.exp 1 := by
    simpa only [Q,productCoeff,Nat.cast_one] using Q_const 0
  rw [he] at hbound
  rw [hsum]
  exact hbound

theorem Q_zero_negligible : Tendsto (fun n => Q 0 (n+1)/Q 1 (n+1)) atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (2/ε)
  have hk' : 1/((k:ℝ)+1) < ε/2 := by
    rw [div_lt_iff₀ hε] at hk
    rw [div_lt_iff₀ (by positivity : (0:ℝ)<k+1)]
    nlinarith
  have hs := ((powers_over_Q (k^2)).comp (tendsto_add_atTop_nat 1)).mul_const (Real.exp 1)
  have hs' : Tendsto (fun n : ℕ => ((k^2:ℕ):ℝ)^(n+1)/Q 1 (n+1)*Real.exp 1) atTop (𝓝 0) := by
    simpa only [Function.comp_def, zero_mul] using hs
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hs'.eventually (gt_mem_nhds (half_pos hε)))
  refine ⟨N, fun n hn => ?_⟩
  have hp := Q_one_pos (n+1)
  have h0 : 0 ≤ Q 0 (n+1) := tsum_nonneg (fun _ => by positivity)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg h0 hp.le)]
  have hb := div_le_div_of_nonneg_right (Q_zero_bound n k) hp.le
  rw [add_div, div_right_comm (Q 1 _) _ _, div_self hp.ne', mul_div_right_comm] at hb
  linarith [hN n hn]

theorem denominator_negligible : Tendsto (fun n => denominator (n+1)/Q 1 (n+1)) atTop (𝓝 0) := by
  simpa only [denominator, sub_div, sub_zero] using Q_zero_negligible.sub previous_Q_negligible


end PoweredCatalanSeries

/-! A four-step bound for the positive moments, without using a saddle-point estimate.
Hrishikesh Huilgolkar, with AI assistance. -/
namespace PoweredCatalanSeries
open Finset Filter Real
open scoped Topology

private theorem base_shift (j : ℕ) :
    baseMoment 0 j ≤ ((j:ℝ)+1)*baseMoment 0 (j+1) := by
  have h := pow_le_pow_left₀ (show (0:ℝ) ≤ j by positivity)
    (show (j:ℝ) ≤ j+1 by linarith) j
  simp only [baseMoment, zero_add, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  rw [pow_succ]
  have hf : (0:ℝ) < j.factorial := by positivity
  field_simp
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_right h (by positivity)

private theorem weight_shift (j : ℕ) :
    momentTerm 0 j ≤ 2*((j:ℝ)+1)^2*momentTerm 0 (j+1) := by
  have hb : 0 ≤ baseMoment 0 j := by unfold baseMoment; positivity
  have hc := (correction_interval (j+1)).1
  push_cast at hc
  rw [div_le_iff₀ (by positivity)] at hc
  have hc' : 1 ≤ (2*((j:ℝ)+1))*correction (j+1) := by
    nlinarith [(correction_bounds (j+1)).1, mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) (correction_bounds (j+1)).1.le]
  calc
    momentTerm 0 j ≤ baseMoment 0 j := mul_le_of_le_one_right hb (correction_bounds j).2
    _ ≤ ((j:ℝ)+1)*baseMoment 0 (j+1) := base_shift j
    _ ≤ ((j:ℝ)+1)*baseMoment 0 (j+1)*((2*((j:ℝ)+1))*correction (j+1)) :=
      le_mul_of_one_le_right (by unfold baseMoment; positivity) hc'
    _ = _ := by unfold momentTerm; ring

private theorem binomial_lower (n j : ℕ) :
    (((n+2).choose 2:ℕ):ℝ)*(j:ℝ)^n ≤ ((j:ℝ)+1)^(n+2) := by
  rw [add_comm (j:ℝ) 1, add_pow]
  have h := Finset.single_le_sum (f:=fun i : ℕ => (1:ℝ)^i * (j:ℝ)^(n+2-i)*((n+2).choose i:ℝ))
    (fun i _ => by positivity) (show 2 ∈ range (n+2+1) by simp)
  simpa only [one_pow,one_mul,Nat.add_sub_cancel, mul_comm ((n+2).choose 2:ℝ)] using h

theorem four_step_growth (n : ℕ) :
    ((n:ℝ)+2)*((n:ℝ)+1)*Q 1 n ≤ 4*Q 1 (n+4) := by
  have hbin : ((n:ℝ)+2)*((n:ℝ)+1) = ((n+2).choose 2:ℝ)*2 := by
    have hn : (n+2)*(n+1) = (n+2).choose 2 * 2 := by
      simpa using Nat.add_one_mul_choose_eq (n+1) 1
    exact_mod_cast hn
  have h (j : ℕ) :
      ((n:ℝ)+2)*((n:ℝ)+1)*momentTerm n j ≤ 4*momentTerm (n+4) (j+1) := by
    rw [moment_power n, moment_power (n+4), Nat.cast_add, Nat.cast_one, hbin]
    calc
      _ = 2*((((n+2).choose 2:ℝ))*(j:ℝ)^n)*momentTerm 0 j := by ring
      _ ≤ 2*(((j:ℝ)+1)^(n+2))*(2*((j:ℝ)+1)^2*momentTerm 0 (j+1)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (binomial_lower n j) (by norm_num))
          (weight_shift j) (moment_nonneg _ _) (by positivity)
      _ = _ := by rw [show n+4=(n+2)+2 by omega, pow_add]; ring
  let c := ((n:ℝ)+2)*((n:ℝ)+1)
  have ht := (summable_nat_add_iff (f:=momentTerm (n+4)) 1).mpr (momentTerm_summable _)
  have hb := ((momentTerm_summable n).mul_left c).tsum_le_tsum h (ht.mul_left 4)
  rw [tsum_mul_left, tsum_mul_left] at hb
  have hc := (momentTerm_summable (n+4)).tsum_eq_zero_add
  have hle : (∑' j : ℕ, momentTerm (n+4) (j+1)) ≤ ∑' j, momentTerm (n+4) j := by
    rw [hc]
    exact le_add_of_nonneg_left (moment_nonneg _ _)
  change c*Q 1 n ≤ 4*Q 1 (n+4)
  simp only [Q_one_moment]
  exact hb.trans (mul_le_mul_of_nonneg_left hle (by norm_num))

end PoweredCatalanSeries

/-! Division of the moment series by its formal denominator. -/
namespace PoweredCatalanSeries
open Filter Finset Real
open scoped Topology

private theorem ratio_monotone : Monotone (fun n => Q 1 (n+1)/Q 1 n) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [div_le_div_iff₀ (Q_one_pos _) (Q_one_pos _)]
  nlinarith [Q_one_logconvex n]

private theorem outward_step {a b : ℕ} (h : a ≤ b) :
    Q 1 (a+1)*Q 1 b ≤ Q 1 a*Q 1 (b+1) := by
  have hr := ratio_monotone h
  change Q 1 (a+1)/Q 1 a ≤ Q 1 (b+1)/Q 1 b at hr
  rw [div_le_div_iff₀ (Q_one_pos _) (Q_one_pos _)] at hr
  simpa only [mul_comm (Q 1 a) _] using hr

private theorem outward (k j b : ℕ) (h : k+j ≤ b) :
    Q 1 (k+j)*Q 1 b ≤ Q 1 k*Q 1 (b+j) := by
  induction j generalizing b with
  | zero => simp
  | succ j ih =>
    exact (outward_step (a:=k+j) (b:=b) (by omega)).trans (by
      simpa only [Nat.succ_add, Nat.add_succ] using ih (b+1) (by omega))

theorem middle_product (a b k : ℕ) (ha : k ≤ a) (hb : k ≤ b) :
    Q 1 a*Q 1 b ≤ Q 1 k*Q 1 (a+b-k) := by
  obtain h|h := le_total a b
  · simpa only [show k+(a-k)=a by omega, show b+(a-k)=a+b-k by omega] using
      outward k (a-k) b (by omega)
  · rw [mul_comm]
    simpa only [show k+(b-k)=b by omega, show a+(b-k)=a+b-k by omega] using
      outward k (b-k) a (by omega)

theorem four_step_negligible :
    Tendsto (fun n : ℕ => ((n:ℝ)+1)*Q 1 n/Q 1 (n+4)) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => 4*(1/((n:ℝ)+1))) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul 4
  apply squeeze_zero (fun n => div_nonneg (mul_nonneg (by positivity) (Q_one_pos _).le) (Q_one_pos _).le) _ h
  intro n
  rw [div_le_iff₀ (Q_one_pos _)]
  have hn : (0:ℝ) < n+1 := by positivity
  field_simp
  nlinarith [four_step_growth n, mul_nonneg hn.le (Q_one_pos n).le]

private theorem positive_moments_monotone : Monotone (fun n => Q 1 (n+1)) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [Q_one_moment, Q_one_moment]
  apply (momentTerm_summable (n+1)).tsum_le_tsum _ (momentTerm_summable (n+2))
  intro j
  change momentTerm (n+1) j ≤ momentTerm (n+2) j
  cases j with
  | zero => simp [momentTerm_succ]
  | succ j =>
    rw [momentTerm_succ (n+1)]
    exact le_mul_of_one_le_left (moment_nonneg _ _) (by exact_mod_cast Nat.le_add_left 1 j)

private theorem Q_le {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) : Q 1 i ≤ Q 1 j := by
  simpa only [show i-1+1=i by omega, show j-1+1=j by omega] using
    positive_moments_monotone (a:=i-1) (b:=j-1) (Nat.sub_le_sub_right hij 1)

private theorem interior_bound (n : ℕ) :
    (∑ i∈range (n+7), Q 1 (i+1)*Q 1 (n+7-i)) ≤
      6*(Q 1 3*Q 1 (n+7)) + ((n:ℝ)+1)*(Q 1 4*Q 1 (n+4)) := by
  let f (i : ℕ) := Q 1 (i+1)*Q 1 (n+7-i)
  let e := Q 1 3*Q 1 (n+7)
  let m := Q 1 4*Q 1 (n+4)
  have hl : (∑ i∈range 3, f i) ≤ ∑ _i∈range 3, e := by
    apply Finset.sum_le_sum
    intro i hi
    have hh := mem_range.mp hi
    exact mul_le_mul (Q_le (by omega) (by omega)) (Q_le (by omega) (by omega))
      (Q_one_pos _).le (Q_one_pos _).le
  have hc : (∑ j∈range (n+1), f (3+j)) ≤ ∑ _j∈range (n+1), m := by
    apply Finset.sum_le_sum
    intro j hj
    have hh := mem_range.mp hj
    have h := middle_product (3+j+1) (n+7-(3+j)) 4 (by omega) (by omega)
    simpa only [f,m,show 3+j+1+(n+7-(3+j))-4=n+4 by omega] using h
  have hr : (∑ j∈range 3, f (3+(n+1)+j)) ≤ ∑ _j∈range 3, e := by
    apply Finset.sum_le_sum
    intro j hj
    have hh := mem_range.mp hj
    dsimp [e,f]
    rw [mul_comm (Q 1 3)]
    exact mul_le_mul (Q_le (by omega) (by omega)) (Q_le (by omega) (by omega))
      (Q_one_pos _).le (Q_one_pos _).le
  change (∑ i∈range (n+7), f i) ≤ 6*e + ((n:ℝ)+1)*m
  rw [show n+7=(3+(n+1))+3 by omega, Finset.sum_range_add, Finset.sum_range_add]
  simp only [sum_const, card_range, nsmul_eq_mul,Nat.cast_ofNat,Nat.cast_one,Nat.cast_add] at hl hc hr
  linarith

private noncomputable def convolutionError (n : ℕ) : ℝ :=
  ∑ t∈range n, |denominator (n-t)| * Q 1 t

theorem convolution_negligible :
    Tendsto (fun n => convolutionError n / Q 1 n) atTop (𝓝 0) := by
  have hd := denominator_negligible.abs
  simp only [abs_zero] at hd
  obtain ⟨C,hC⟩ := hd.bddAbove_range
  have hc (n : ℕ) : |denominator (n+1)| ≤ C * Q 1 (n+1) := by
    have hh := hC (Set.mem_range_self n)
    simpa only [abs_div, abs_of_pos (Q_one_pos _), div_le_iff₀ (Q_one_pos _)] using hh
  have hC0 : 0 ≤ C := by
    have h := hC (Set.mem_range_self 0)
    exact (abs_nonneg _).trans h
  apply (tendsto_add_atTop_iff_nat 8).mp
  have hfirst := (hd.comp (tendsto_add_atTop_nat 7)).mul_const (Q 1 0)
  have hlast := (previous_Q_negligible.comp (tendsto_add_atTop_nat 7)).const_mul (C*6*Q 1 3)
  have hmid := (four_step_negligible.comp (tendsto_add_atTop_nat 4)).const_mul (C*Q 1 4)
  have hu := hfirst.add (hlast.add hmid)
  simp only [zero_mul,mul_zero,add_zero,Function.comp_def,abs_div,abs_of_pos (Q_one_pos _)] at hu
  apply squeeze_zero (fun n => div_nonneg (Finset.sum_nonneg (fun _ _ => mul_nonneg (abs_nonneg _) (Q_one_pos _).le)) (Q_one_pos _).le) _ hu
  intro n
  have hmore : ((n:ℝ)+1)*(Q 1 4*Q 1 (n+4)) ≤ (((n+4:ℕ):ℝ)+1)*(Q 1 4*Q 1 (n+4)) := by
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg (Q_one_pos _).le (Q_one_pos _).le)
    push_cast
    linarith
  have hbound := (interior_bound n).trans (add_le_add (le_refl _) hmore)
  have hs : (∑ i∈range (n+7), |denominator (n+7-i)| * Q 1 (i+1)) ≤
      C*(∑ i∈range (n+7), Q 1 (i+1)*Q 1 (n+7-i)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have hh := mem_range.mp hi
    have hg := hc (n+7-i-1)
    rw [show n+7-i-1+1=n+7-i by omega] at hg
    calc
      _ ≤ (C*Q 1 (n+7-i))*Q 1 (i+1) := mul_le_mul_of_nonneg_right hg (Q_one_pos _).le
      _ = _ := by ring
  have htop := hs.trans (mul_le_mul_of_nonneg_left hbound hC0)
  change convolutionError (n+8)/Q 1 (n+8) ≤ _
  rw [convolutionError, Finset.sum_range_succ']
  simp only [Nat.succ_sub_succ_eq_sub,Nat.sub_zero]
  field_simp
  apply div_le_div_of_nonneg_right _ (Q_one_pos _).le
  linarith

open PoweredCatalanDyadic

private noncomputable def walkMoment (n : ℕ) : ℝ := (walks n 0:ℝ)

private noncomputable def remainder (n : ℕ) : ℝ :=
  ∑ t∈range n, denominator (n-t)*walkMoment t

private theorem walk_recurrence (n : ℕ) :
    Real.exp 1 * walkMoment n = Q 1 n - remainder n := by
  have h := walk_coefficient_identity walks (fun _ => rfl) (fun _ _ => rfl) n 0
  rw [sum_range_succ, Nat.sub_self] at h
  simpa only [zero_add, denominator, Q_const, walkMoment, remainder] using
    (eq_sub_of_add_eq' h)

private theorem remainder_bound (C : ℝ) (n : ℕ)
    (h : ∀ t < n, walkMoment t ≤ C*Q 1 t) : |remainder n| ≤ C*convolutionError n := by
  change |∑ t∈range n, denominator (n-t)*walkMoment t| ≤ _
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  rw [convolutionError, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro t ht
  rw [abs_mul, abs_of_nonneg (show 0 ≤ walkMoment t by unfold walkMoment; positivity)]
  calc
      _ ≤ |denominator (n-t)| * (C*Q 1 t) := mul_le_mul_of_nonneg_left (h _ (mem_range.mp ht)) (abs_nonneg _)
    _ = _ := by ring

private theorem walks_uniform : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, walkMoment n ≤ C*Q 1 n := by
  have he := Real.exp_pos 1
  obtain ⟨N,hN⟩ := eventually_atTop.1 (convolution_negligible.eventually
    (gt_mem_nhds (show 0 < Real.exp 1/2 by positivity)))
  let C := max (2/Real.exp 1) (∑ t∈range N, walkMoment t / Q 1 t)
  have hC : 2/Real.exp 1 ≤ C := le_max_left _ _
  have hC0 : 0 ≤ C := (by positivity : 0 ≤ 2/Real.exp 1).trans hC
  refine ⟨C,hC0, ?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hsmall : n < N
    · apply (div_le_iff₀ (Q_one_pos n)).mp
      apply le_trans _ (le_max_right _ _)
      exact Finset.single_le_sum (f:=fun i => walkMoment i / Q 1 i)
        (fun i _ => div_nonneg (by unfold walkMoment; positivity) (Q_one_pos _).le)
        (mem_range.mpr hsmall)
    · have hb := remainder_bound C n ih
      have hlow := neg_abs_le (remainder n)
      have hr := walk_recurrence n
      have hs := (div_lt_iff₀ (Q_one_pos n)).mp (hN n (by omega))
      have hc := (div_le_iff₀ he).mp hC
      have ht := mul_le_mul_of_nonneg_left hs.le hC0
      have hk := mul_le_mul_of_nonneg_right hc (Q_one_pos n).le
      apply le_of_mul_le_mul_left (a:=Real.exp 1) _ he
      nlinarith

/-- The permutation count is asymptotic to the explicit moment series from formula (3), divided by e. -/
theorem avoidance_moment_equivalent :
    Tendsto (fun n : ℕ => (avoidanceCount (n+1):ℝ)/Q 1 n) atTop (𝓝 (1/Real.exp 1)) := by
  obtain ⟨C, _, hC⟩ := walks_uniform
  have hl : Tendsto (fun n => |remainder n|/Q 1 n) atTop (𝓝 0) := by
    apply squeeze_zero (f:=fun n => |remainder n|/Q 1 n) (g:=fun n => C*(convolutionError n/Q 1 n))
      (fun n => div_nonneg (abs_nonneg _) (Q_one_pos _).le)
    · intro n
      rw [←mul_div_assoc]
      exact div_le_div_of_nonneg_right (remainder_bound C n (fun t _ => hC t)) (Q_one_pos n).le
    · simpa only [mul_div_assoc, mul_zero] using convolution_negligible.const_mul C
  have hr : Tendsto (fun n => remainder n/Q 1 n) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [Real.norm_eq_abs, abs_div, abs_of_pos (Q_one_pos _)] using hl
  have hf := (tendsto_const_nhds (x:=(1:ℝ))).sub hr
  rw [sub_zero] at hf
  apply (hf.div_const (Real.exp 1)).congr'
  apply Eventually.of_forall
  intro n
  have ha := (dyadic_powered_catalan n).symm.trans (dyadic_permutation_count n)
  change (1-remainder n/Q 1 n)/Real.exp 1 = (avoidanceCount (n+1):ℝ)/Q 1 n
  rw [←ha]
  have h := walk_recurrence n
  dsimp [walkMoment] at h
  field_simp [ne_of_gt (Q_one_pos n), Real.exp_ne_zero]
  linarith


end PoweredCatalanSeries

/-! Averaging the Stirling estimate against the powered Catalan moment measure. -/
namespace PoweredCatalanSeries
open Filter Real
open scoped Topology

private theorem weighted_summable (f : ℕ → ℝ) {a : ℝ} (hf : Tendsto f atTop (𝓝 a)) (n : ℕ) :
    Summable (fun j => f j * momentTerm n j) := by
  obtain ⟨C,hC⟩ := hf.abs.bddAbove_range
  apply ((momentTerm_summable n).mul_left C).of_norm_bounded
  intro j
  simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (moment_nonneg _ _)]
  exact mul_le_mul_of_nonneg_right (hC (Set.mem_range_self j)) (moment_nonneg _ _)

private theorem weighted_zero (g : ℕ → ℝ) (hg : Tendsto g atTop (𝓝 0)) :
    Tendsto (fun n => (∑' j, g j * momentTerm n j)/Q 1 n) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := hg.abs.bddAbove_range
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC (Set.mem_range_self 0))
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨k,hk⟩ := Metric.tendsto_atTop.mp hg (ε/2) (half_pos hε)
  have hl := (powers_over_Q k).const_mul (C*Q 1 0)
  simp only [mul_zero] at hl
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hl.eventually (gt_mem_nhds (half_pos hε)))
  refine ⟨N,fun n hn => ?_⟩
  let c := C*(k:ℝ)^n
  have hw (j : ℕ) : |g j * momentTerm n j| ≤ c*momentTerm 0 j+(ε/2)*momentTerm n j := by
    rw [abs_mul,abs_of_nonneg (moment_nonneg _ _)]
    by_cases hj : k ≤ j
    · apply le_add_of_nonneg_of_le (mul_nonneg (mul_nonneg hC0 (by positivity)) (moment_nonneg _ _))
      exact mul_le_mul_of_nonneg_right (by simpa [Real.dist_eq] using (hk j hj).le) (moment_nonneg _ _)
    · apply le_add_of_le_of_nonneg _ (mul_nonneg (half_pos hε).le (moment_nonneg _ _))
      rw [moment_power n j, ←mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (hC (Set.mem_range_self j))
        (pow_le_pow_left₀ (by positivity) (by exact_mod_cast (Nat.le_of_not_ge hj)) _)
        (by positivity) hC0) (moment_nonneg _ _)
  have hs := weighted_summable g hg n
  have hh := (norm_tsum_le_tsum_norm hs.norm).trans (hs.norm.tsum_le_tsum hw
    (((momentTerm_summable 0).mul_left c).add ((momentTerm_summable n).mul_left (ε/2))))
  rw [((momentTerm_summable 0).mul_left c).tsum_add ((momentTerm_summable n).mul_left (ε/2))] at hh
  simp only [Real.norm_eq_abs,tsum_mul_left,momentTerm,←Q_one_moment] at hh
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos (Q_one_pos _),div_lt_iff₀ (Q_one_pos _)]
  have hb := hN n hn
  rw [←mul_div_assoc,div_lt_iff₀ (Q_one_pos _)] at hb
  dsimp [c] at hh
  change |∑' j, g j*(baseMoment n j*correction j)| < _
  linarith

theorem weighted_average (f : ℕ → ℝ) {a : ℝ} (hf : Tendsto f atTop (𝓝 a)) :
    Tendsto (fun n => (∑' j, f j*momentTerm n j)/Q 1 n) atTop (𝓝 a) := by
  have h := weighted_zero (fun j => f j-a) (by simpa using hf.sub_const a)
  have hh := h.add_const a
  rw [zero_add] at hh
  apply hh.congr'
  apply Eventually.of_forall
  intro n
  simp only [sub_mul]
  rw [(weighted_summable f hf n).tsum_sub ((momentTerm_summable n).mul_left a), tsum_mul_left]
  have hq : (∑' j, momentTerm n j) = Q 1 n := (Q_one_moment n).symm
  rw [hq]
  field_simp [(Q_one_pos n).ne']
  ring

noncomputable def reciprocalCorrection (j : ℕ) : ℝ :=
  (correction j * (sqrt (2*(j:ℝ)*Real.pi)*((j:ℝ)/exp 1)^j / j.factorial))⁻¹

private theorem reciprocal_limit : Tendsto reciprocalCorrection atTop (𝓝 (exp 1)) := by
  unfold reciprocalCorrection
  simpa only [exp_neg,inv_inv] using
    (stirling_weight_limit.inv₀ (Real.exp_ne_zero _))

/-- A positive sum in the generalized Touchard moment has no alternating correction factors. -/
noncomputable def touchardMoment (n : ℕ) : ℝ :=
  ∑' j : ℕ, ((j:ℝ)^n*(exp 1)^j) / ((j.factorial:ℝ)*sqrt (2*(j:ℝ)*Real.pi))

private theorem simplify_weight (n j : ℕ) :
    reciprocalCorrection j * momentTerm n j =
      ((j:ℝ)^n*(exp 1)^j) / ((j.factorial:ℝ)*sqrt (2*(j:ℝ)*Real.pi)) := by
  cases j with
  | zero => simp [reciprocalCorrection,momentTerm,baseMoment]
  | succ j =>
    have hj : (0:ℝ)<(j+1:ℕ) := by positivity
    have hπ := Real.pi_pos
    have hs : (0:ℝ) < sqrt (2*((j+1:ℕ):ℝ)*Real.pi) := by positivity
    have hc := (correction_bounds (j+1)).1
    simp only [reciprocalCorrection,momentTerm,baseMoment,pow_add,div_pow]
    field_simp

theorem touchard_moment_limit : Tendsto (fun n => touchardMoment n / Q 1 n) atTop (𝓝 (exp 1)) := by
  simpa only [simplify_weight,touchardMoment] using weighted_average reciprocalCorrection reciprocal_limit

end PoweredCatalanSeries

namespace PoweredCatalanSeries
open Filter Real PoweredCatalanDyadic
open scoped Topology

/-- An asymptotic equivalent for the actual number of pattern avoiders in
terms of a single Poisson moment of noninteger order. -/
theorem avoidance_touchard_equivalent :
    Tendsto (fun n : ℕ => (avoidanceCount (n+1):ℝ)/touchardMoment n) atTop (𝓝 (exp (-2))) := by
  have h := avoidance_moment_equivalent.div touchard_moment_limit (Real.exp_ne_zero _)
  have he : 1 / exp 1 / exp 1 = exp (-2) := by
    rw [show (-2:ℝ) = -(1+1) by norm_num, exp_neg, exp_add]
    ring
  rw [he] at h
  apply h.congr'
  apply Eventually.of_forall
  intro n
  change (avoidanceCount (n+1):ℝ)/Q 1 n/(touchardMoment n/Q 1 n) = _
  simp [div_div_div_cancel_right₀ (Q_one_pos n).ne']

end PoweredCatalanSeries

/-! Integer and half-integer moments of the Poisson weights at parameter e. -/
namespace PoweredCatalanSeries
open Filter Finset Real
open scoped Topology

noncomputable def poissonTerm (n j : ℕ) : ℝ := (j:ℝ)^n*(exp 1)^j/j.factorial
noncomputable def poissonMoment (n : ℕ) : ℝ := ∑' j, poissonTerm n j

theorem poisson_nonneg (n j : ℕ) : 0 ≤ poissonTerm n j := by unfold poissonTerm; positivity

theorem poisson_summable (n : ℕ) : Summable (poissonTerm n) := by
  apply Summable.of_nonneg_of_le (poisson_nonneg n) _ (Real.summable_pow_div_factorial ((2:ℝ)^n*exp 1))
  intro j
  have h : (j:ℝ)^n ≤ ((2:ℝ)^n)^j := by
    have h := Nat.pow_le_pow_left (Nat.le_of_lt (Nat.lt_two_pow_self (n:=j))) n
    rw [←pow_mul,Nat.mul_comm] at h
    rw [←pow_mul]
    exact_mod_cast h
  rw [mul_pow]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity)) (by positivity)

theorem poisson_next (n j : ℕ) : poissonTerm (n+1) j = (j:ℝ)*poissonTerm n j := by
  unfold poissonTerm
  rw [pow_succ]
  ring

private noncomputable def tilted (n j : ℕ) : ℝ := poissonTerm (n+1) (j+1)

private theorem zero_weight (n : ℕ) : poissonTerm (n+1) 0=0 := by simp [poissonTerm]

private theorem tilted_summable (n : ℕ) : Summable (tilted n) :=
  (summable_nat_add_iff 1).mpr (poisson_summable _)

private theorem tilted_mass (n : ℕ) : (∑' j, tilted n j) = poissonMoment (n+1) := by
  simpa only [poissonMoment,zero_weight,zero_add,tilted] using (poisson_summable (n+1)).tsum_eq_zero_add.symm

private theorem tilted_first_identity (n j : ℕ) :
    (j:ℝ)*tilted n j = tilted (n+1) j - tilted n j := by
  unfold tilted
  rw [poisson_next (n+1)]
  push_cast
  ring

private theorem tilted_first_sum (n : ℕ) :
    HasSum (fun j : ℕ => (j:ℝ)*tilted n j) (poissonMoment (n+2)-poissonMoment (n+1)) := by
  simp only [tilted_first_identity]
  rw [←tilted_mass (n+1), ←tilted_mass n]
  exact (tilted_summable (n+1)).hasSum.sub (tilted_summable n).hasSum

private theorem poisson_first_sum (n : ℕ) :
    HasSum (fun j : ℕ => (j:ℝ)*poissonTerm n j) (poissonMoment (n+1)) := by
  simp only [←poisson_next]
  exact (poisson_summable _).hasSum

private theorem tilt_formula (n j : ℕ) :
    tilted n j = (((j:ℝ)+1)^n*(exp 1)^(j+1))/j.factorial := by
  dsimp [tilted,poissonTerm]
  rw [Nat.factorial_succ,pow_succ ((j+1:ℕ):ℝ)]
  push_cast
  field_simp

private theorem ordered_tilt (n i j : ℕ) (hij : i ≤ j) :
    poissonTerm n i * tilted n j ≤ tilted n i * poissonTerm n j := by
  have h : (i:ℝ)*((j:ℝ)+1) ≤ ((i:ℝ)+1)*j := by
    have hh : (i:ℝ) ≤ j := by exact_mod_cast hij
    linarith
  have hp := pow_le_pow_left₀ (mul_nonneg (by positivity) (by positivity)) h n
  rw [mul_pow,mul_pow] at hp
  rw [tilt_formula,tilt_formula,poissonTerm,poissonTerm,pow_succ (exp 1) j,pow_succ (exp 1) i]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hp (show 0 ≤ (exp 1)^i*(exp 1)^j*exp 1 by positivity)]

private theorem covariance_term (n i j : ℕ) :
    ((i:ℝ)-j)*(tilted n i*poissonTerm n j - poissonTerm n i*tilted n j) ≤ 0 := by
  obtain h|h := le_total i j
  · apply mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast sub_nonpos.mpr (show (i:ℝ) ≤ j by exact_mod_cast h))
    exact sub_nonneg.mpr (ordered_tilt _ _ _ h)
  · apply mul_nonpos_of_nonneg_of_nonpos (by exact_mod_cast sub_nonneg.mpr (show (j:ℝ) ≤ i by exact_mod_cast h))
    exact sub_nonpos.mpr (by simpa only [mul_comm] using ordered_tilt n j i h)

private theorem covariance_row (n i : ℕ) :
    ((i:ℝ)*tilted n i)*poissonMoment n + poissonTerm n i*(poissonMoment (n+2)-poissonMoment (n+1)) ≤
    ((i:ℝ)*poissonTerm n i)*poissonMoment (n+1) + tilted n i*poissonMoment (n+1) := by
  have hl := (((poisson_summable n).hasSum.mul_left ((i:ℝ)*tilted n i)).add
    ((tilted_first_sum n).mul_left (poissonTerm n i)))
  have hr := (((tilted_summable n).hasSum.mul_left ((i:ℝ)*poissonTerm n i)).add
    ((poisson_first_sum n).mul_left (tilted n i)))
  rw [tilted_mass] at hr
  apply hasSum_le _ hl hr
  intro j
  have h := covariance_term n i j
  linarith

theorem poisson_variance_bound (n : ℕ) :
    poissonMoment n * poissonMoment (n+2) ≤ (poissonMoment (n+1))^2 + poissonMoment n*poissonMoment (n+1) := by
  have hl := ((tilted_first_sum n).mul_right (poissonMoment n)).add
    ((poisson_summable n).hasSum.mul_right (poissonMoment (n+2)-poissonMoment (n+1)))
  have hr := ((poisson_first_sum n).mul_right (poissonMoment (n+1))).add
    ((tilted_summable n).hasSum.mul_right (poissonMoment (n+1)))
  rw [tilted_mass] at hr
  have h := hasSum_le (covariance_row n) hl hr
  change _ + poissonMoment n*_ ≤ _ at h
  nlinarith


theorem poisson_pos (n : ℕ) : 0 < poissonMoment n := by
  have hp : 0 < poissonTerm n 1 := by unfold poissonTerm; positivity
  exact hp.trans_le ((poisson_summable n).le_tsum 1 (fun j _ => poisson_nonneg n j))

private theorem poisson_power (n j : ℕ) : poissonTerm n j = (j:ℝ)^n*poissonTerm 0 j := by
  simp [poissonTerm, mul_div_assoc]

private theorem poisson_exponential (k : ℕ) :
    Tendsto (fun n : ℕ => (k:ℝ)^n / poissonMoment n) atTop (𝓝 0) := by
  let j := k+1
  have hj : 0 < (j:ℝ) := by dsimp [j]; positivity
  have hw : 0 < poissonTerm 0 j := by unfold poissonTerm; positivity
  have hk : (k:ℝ)/(j:ℝ) < 1 := (div_lt_one hj).mpr (by dsimp [j]; push_cast; linarith)
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (by positivity) hj.le) hk).div_const
    (poissonTerm 0 j)
  apply squeeze_zero (fun n => div_nonneg (by positivity) (poisson_pos n).le) _ (by simpa using hlim)
  intro n
  have h := (poisson_summable n).le_tsum j (fun i _ => poisson_nonneg n i)
  rw [poisson_power n j] at h
  rw [div_pow, div_div]
  exact div_le_div_of_nonneg_left (by positivity) (mul_pos (pow_pos hj _) hw) h

noncomputable def meanSize (n : ℕ) : ℝ := poissonMoment (n+1)/poissonMoment n

private theorem mean_pos (n : ℕ) : 0 < meanSize n := div_pos (poisson_pos _) (poisson_pos _)

theorem mean_diverges : Tendsto meanSize atTop atTop := by
  apply tendsto_atTop.2
  intro b
  obtain ⟨k,hk⟩ := exists_nat_gt b
  have small := (poisson_exponential k).const_mul ((k:ℝ)*poissonMoment 0)
  have hl : Tendsto (fun n : ℕ => (k:ℝ) - ((k:ℝ)*poissonMoment 0)*((k:ℝ)^n / poissonMoment n))
      atTop (𝓝 (k:ℝ)) := by simpa using tendsto_const_nhds.sub small
  filter_upwards [hl.eventually (lt_mem_nhds hk)] with n hn
  have hh (j : ℕ) : (k:ℝ)*poissonTerm n j ≤ poissonTerm (n+1) j + (k:ℝ)^(n+1)*poissonTerm 0 j := by
    by_cases hj : j < k
    · apply le_add_of_nonneg_of_le (poisson_nonneg _ _)
      rw [poisson_power n j,pow_succ,mul_left_comm,←mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hj.le) _) (by positivity)) (poisson_nonneg _ _)
    · rw [poisson_next]
      exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_of_not_gt hj) (poisson_nonneg _ _))
        (mul_nonneg (by positivity) (poisson_nonneg _ _))
  have ht := (poisson_summable 0).mul_left ((k:ℝ)^(n+1))
  have hb := ((poisson_summable n).mul_left (k:ℝ)).tsum_le_tsum hh ((poisson_summable (n+1)).add ht)
  rw [(poisson_summable (n+1)).tsum_add ht] at hb
  simp only [tsum_mul_left,pow_succ] at hb
  change (k:ℝ)*poissonMoment n ≤ poissonMoment (n+1) + (k:ℝ)^n*k*poissonMoment 0 at hb
  change b ≤ poissonMoment (n+1) / poissonMoment n
  rw [le_div_iff₀ (poisson_pos n)]
  field_simp [(poisson_pos n).ne'] at hn
  rw [lt_div_iff₀ (poisson_pos n)] at hn
  nlinarith

noncomputable def halfMoment (n : ℕ) : ℝ := ∑' j : ℕ, sqrt j * poissonTerm n j

theorem half_summable (n : ℕ) : Summable (fun j : ℕ => sqrt j * poissonTerm n j) := by
  apply Summable.of_nonneg_of_le (fun j => mul_nonneg (sqrt_nonneg _) (poisson_nonneg _ _)) _
    ((poisson_summable n).add (poisson_summable (n+1)))
  intro j
  rw [poisson_next,←one_add_mul]
  apply mul_le_mul_of_nonneg_right _ (poisson_nonneg _ _)
  have hj := Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) j)
  nlinarith [sq_nonneg (sqrt (j:ℝ)-1)]

private theorem std_bounds (n : ℕ) :
    0 ≤ 2*poissonMoment (n+1) - 2*sqrt (meanSize n)*halfMoment n ∧
      2*poissonMoment (n+1) - 2*sqrt (meanSize n)*halfMoment n ≤ poissonMoment n := by
  let m := meanSize n
  have hm : 0 < m := mean_pos _
  have hm' : m*poissonMoment n = poissonMoment (n+1) := div_mul_cancel₀ _ (poisson_pos _).ne'
  have hs := Real.sq_sqrt hm.le
  let v (j : ℕ) := (sqrt (j:ℝ)-sqrt m)^2*poissonTerm n j
  have hv : HasSum v (2*poissonMoment (n+1)-2*sqrt m*halfMoment n) := by
    have h := ((poisson_summable (n+1)).hasSum.add ((poisson_summable n).hasSum.mul_left m)).sub
      ((half_summable n).hasSum.mul_left (2*sqrt m))
    change HasSum _ (poissonMoment (n+1)+m*poissonMoment n-2*sqrt m*halfMoment n) at h
    convert h using 1
    · funext j
      dsimp [v]
      rw [poisson_next]
      linear_combination poissonTerm n j * (Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) j)) + poissonTerm n j * hs
    · rw [hm']; ring
  have hw := (((poisson_summable (n+2)).hasSum.add ((poisson_summable n).hasSum.mul_left (m^2))).sub
    ((poisson_summable (n+1)).hasSum.mul_left (2*m))).div_const m
  have hle (j : ℕ) : v j ≤ (poissonTerm (n+2) j+m^2*poissonTerm n j - 2*m*poissonTerm (n+1) j)/m := by
    rw [poisson_next (n+1),poisson_next n]
    have t := Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) j)
    have h : m*(sqrt (j:ℝ)-sqrt m)^2 ≤ ((j:ℝ)-m)^2 := by
      calc
        _ ≤ (sqrt (j:ℝ)+sqrt m)^2*(sqrt (j:ℝ)-sqrt m)^2 := by
          apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
          nlinarith [mul_nonneg (sqrt_nonneg (j:ℝ)) (sqrt_nonneg m)]
        _ = _ := by
          rw [←mul_pow]
          congr 1
          nlinarith
    rw [le_div_iff₀ hm]
    dsimp [v]
    nlinarith [mul_le_mul_of_nonneg_right h (poisson_nonneg n j)]
  refine ⟨?_, (hasSum_le hle hv hw).trans ?_⟩
  · rw [←hv.tsum_eq]
    exact tsum_nonneg (fun i => mul_nonneg (sq_nonneg _) (poisson_nonneg _ _))
  change (poissonMoment (n+2)+m^2*poissonMoment n-2*m*poissonMoment (n+1))/m ≤ _
  rw [div_le_iff₀ hm]
  have hb := poisson_variance_bound n
  apply le_of_mul_le_mul_left (a:=poissonMoment n) _ (poisson_pos n)
  nlinarith [congrArg (fun x : ℝ => x*x) hm',congrArg (fun x : ℝ => x*poissonMoment n) hm',
    congrArg (fun x : ℝ => x*poissonMoment (n+1)) hm']


theorem half_moment_equivalent :
    Tendsto (fun n => halfMoment n / sqrt (poissonMoment n*poissonMoment (n+1))) atTop (𝓝 1) := by
  have hlimit : Tendsto (fun n => (meanSize n)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def] using tendsto_inv_atTop_zero.comp mean_diverges
  have scaled : Tendsto (fun n => 1-sqrt (meanSize n)*halfMoment n/poissonMoment (n+1)) atTop (𝓝 0) := by
    apply squeeze_zero (g:=fun n => (meanSize n)⁻¹)
    · intro n
      have hs := (std_bounds n).1
      apply sub_nonneg.mpr
      rw [div_le_one (poisson_pos _)]
      linarith
    · intro n
      rw [show (meanSize n)⁻¹ = poissonMoment n/poissonMoment (n+1) by simp [meanSize]]
      rw [sub_le_iff_le_add,←add_div, le_div_iff₀ (poisson_pos _),one_mul]
      have h := std_bounds n
      linarith
    · exact hlimit
  have hh := tendsto_const_nhds (x:=(1:ℝ)) |>.sub scaled
  rw [sub_zero] at hh
  apply hh.congr'
  apply Eventually.of_forall
  intro n
  change 1-(1-sqrt (meanSize n)*halfMoment n/poissonMoment (n+1)) =
    halfMoment n / sqrt (poissonMoment n * poissonMoment (n+1))
  rw [sub_sub_cancel,meanSize,sqrt_div (poisson_pos _).le,sqrt_mul (poisson_pos _).le]
  have h := Real.sq_sqrt (poisson_pos (n+1)).le
  field_simp [ne_of_gt (sqrt_pos.mpr (poisson_pos _)),(poisson_pos _).ne']
  nlinarith [congrArg (fun x : ℝ => halfMoment n*x) h]

end PoweredCatalanSeries

/-! The asymptotic equivalent for actual permutations using the classical
Touchard polynomials. R. B. Paris, *The asymptotics of the Touchard polynomials*,
equations (1.1) and (1.3), gives the two standard expressions. -/
namespace PoweredCatalanSeries
open Real Filter Finset PoweredCatalanDyadic
open scoped Topology



private noncomputable def factorialTerm (k j : ℕ) : ℝ :=
  ((j.choose k:ℝ)*k.factorial)*(exp 1)^j / j.factorial

private theorem factorial_sum (k : ℕ) :
    HasSum (factorialTerm k) ((exp 1)^k*exp (exp 1)) := by
  let c := exp 1
  have h (j : ℕ) : factorialTerm k (j+k) = c^k*(c^j/j.factorial) := by
    have hfac : ((j+k).choose k:ℝ)*k.factorial*j.factorial = (j+k).factorial := by
      exact_mod_cast (by simpa using (Nat.choose_mul_factorial_mul_factorial (n:=j+k) (k:=k) (by omega)))
    simp only [factorialTerm,pow_add,c]
    field_simp
    rw [←hfac]
  have he : HasSum (fun j : ℕ => c^j/j.factorial) (exp c) := by
    have hc := (Real.summable_pow_div_factorial c).hasSum
    rwa [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have htail : HasSum (fun j : ℕ => factorialTerm k (j+k)) (c^k*exp c) := by
    simpa only [h] using he.mul_left (c^k)
  have hs := (summable_nat_add_iff k).mp htail.summable
  have hzero : ∑ j∈range k, factorialTerm k j = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    simp [factorialTerm,Nat.choose_eq_zero_of_lt (mem_range.mp hj)]
  have hh := hs.sum_add_tsum_nat_add k
  rw [hzero, zero_add,htail.tsum_eq] at hh
  have hs' := hs.hasSum
  rw [←hh] at hs'
  exact hs'

theorem dobinski (n : ℕ) : poissonMoment n = exp (exp 1)*touchard n (exp 1) := by
  let s (k j : ℕ) := (Nat.stirlingSecond n k:ℝ)*factorialTerm k j
  have h (j : ℕ) : poissonTerm n j = ∑ k∈range (n+1), s k j := by
    rw [poissonTerm,powers_from_stirling,Finset.sum_mul,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k _
    dsimp [s,factorialTerm]
    ring
  have hs (k : ℕ) : Summable (s k) := (factorial_sum k).summable.mul_left _
  unfold poissonMoment
  simp only [h]
  rw [Summable.tsum_finsetSum (fun k _ => hs k), touchard, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp only [s,tsum_mul_left,(factorial_sum k).tsum_eq]
  ring

private theorem moment_to_half (n : ℕ) :
    touchardMoment (n+1) = halfMoment n / sqrt (2*Real.pi) := by
  unfold touchardMoment halfMoment
  rw [←tsum_div_const]
  congr 1
  funext j
  cases j with
  | zero => simp [poissonTerm]
  | succ j =>
    have hj : 0 < ((j+1:ℕ):ℝ) := by positivity
    have h := Real.sq_sqrt hj.le
    rw [show (2:ℝ)*((j+1:ℕ):ℝ)*Real.pi = (2*Real.pi)*((j+1:ℕ):ℝ) by ring,
      Real.sqrt_mul (by positivity),pow_succ,poissonTerm]
    field_simp
    nlinarith [congrArg (fun x : ℝ => (((j+1:ℕ):ℝ)^n*(exp 1)^(j+1))*x) h]

/-- A precise multiplicative equivalent, evaluated by two finite polynomials.
No permutation counts or asymptotic hypotheses occur on the right. -/
theorem avoidance_touchard_polynomials :
    Tendsto (fun n : ℕ => (avoidanceCount (n+2):ℝ) /
      sqrt (touchard n (exp 1)*touchard (n+1) (exp 1))) atTop
      (𝓝 (exp (exp 1-2)/sqrt (2*Real.pi))) := by
  have ha := avoidance_touchard_equivalent.comp (tendsto_add_atTop_nat 1)
  have h := (ha.mul half_moment_equivalent).mul_const (exp (exp 1)/sqrt (2*Real.pi))
  have hc : exp (-2)*1*(exp (exp 1)/sqrt (2*Real.pi)) = exp (exp 1-2)/sqrt (2*Real.pi) := by
    rw [mul_one,←mul_div_assoc,←exp_add]
    congr 2
    ring
  rw [hc] at h
  apply h.congr'
  apply Eventually.of_forall
  intro n
  change (avoidanceCount (n+2):ℝ)/touchardMoment (n+1) *
    (halfMoment n/sqrt (poissonMoment n*poissonMoment (n+1))) * _ = _
  have hh : 0 < halfMoment n := by
    have ht : 0 < sqrt ((1:ℕ):ℝ)*poissonTerm n 1 := by unfold poissonTerm; positivity
    exact ht.trans_le ((half_summable n).le_tsum 1 (fun j _ => mul_nonneg (sqrt_nonneg _) (poisson_nonneg _ _)))
  have he := exp_pos (exp 1)
  have hr : sqrt (poissonMoment n*poissonMoment (n+1)) =
      exp (exp 1)*sqrt (touchard n (exp 1)*touchard (n+1) (exp 1)) := by
    rw [dobinski n,dobinski (n+1),
      show exp (exp 1)*touchard n (exp 1)*(exp (exp 1)*touchard (n+1) (exp 1)) =
        (exp (exp 1))^2*(touchard n (exp 1)*touchard (n+1) (exp 1)) by ring,
      sqrt_mul (sq_nonneg _),sqrt_sq he.le]
  rw [moment_to_half,hr]
  have hs : 0 < sqrt (2*Real.pi) := by positivity
  field_simp

end PoweredCatalanSeries


theorem OMA.solution : type_of% @OMA.S_elizalde_asymptotic_1_23_4_avoidance.main := by
  exact PoweredCatalanSeries.avoidance_touchard_polynomials
