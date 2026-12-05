import OMAStatements.S_adin_elizalde_gessel_roichman_peaks_of_a_fixed_cycle_shuffle
import Mathlib

/-! # Peaks in shuffles of two copies of a specified cycle

Author: Hrishikesh Huilgolkar, with AI assistance.

Adin, Elizalde, Gessel and Roichman's “Shuffles of permutations in cycle form”
(§5, https://arxiv.org/html/2611.15723v1#S5) asks for peak-statistic
analogues of its equal-cycle enumeration. The exact peak-set half-count is
the manuscript's result. We also prove the needed two-copy descent identity
(AEGR Lemma 4.1). Its colored-cycle reconstruction follows the periodic-word
description of the Gessel–Reutenauer necklace bijection in AEGR §2.1.
Mathlib supplies stable sorting of finite tuples and finite-set arithmetic.
Run in the pinned Mathlib project with `lake env lean /path/to/EqualCycleShufflePeaks.lean`. -/

namespace OMA.S_adin_elizalde_gessel_roichman_peaks_of_a_fixed_cycle_shuffle

namespace CycleShufflePeaks

open Finset



/-- The exact-descent coefficients of the doubled-alphabet correction. -/
def correction (e a t : Finset ℕ) : ℤ :=
  if t ∩ e = a then (-1 : ℤ) ^ (t \ e).card else 0

private theorem corr_insert {e a t : Finset ℕ} {j : ℕ}
    (he : j ∉ e) (ht : j ∉ t) :
    correction e a (insert j t) = -correction e a t := by
  have hi : insert j t ∩ e = t ∩ e := by ext; simp; grind
  have hs : insert j t \ e = insert j (t \ e) := by ext; simp; grind
  have hj : j ∉ t \ e := by simp [ht]
  unfold correction
  rw [hi, hs, card_insert_of_notMem hj, pow_succ]
  split <;> simp

private theorem sum_cancel_insert (s : Finset ℕ) (f : Finset ℕ → ℤ) (j : ℕ)
    (hj : j ∈ s) (hp : ∀ t ⊆ s.erase j, f (insert j t) = -f t) :
    ∑ t ∈ s.powerset, f t = 0 := by
  conv_lhs => rw [← insert_erase hj]
  rw [sum_powerset_insert (notMem_erase j s), ← sum_add_distrib]
  apply sum_eq_zero
  intro t ht
  rw [hp t (mem_powerset.mp ht), add_neg_cancel]

/-- In the monomial basis these signed coefficients give precisely the
indicator of the cuts which include all required even cuts and have no odd cuts. -/
theorem correction_zeta (e a s : Finset ℕ) :
    ∑ t ∈ s.powerset, correction e a t = if a ⊆ s ∧ s ⊆ e then 1 else 0 := by
  by_cases h : s ⊆ e
  · have ht (t : Finset ℕ) (h' : t ∈ s.powerset) :
        correction e a t = if t = a then 1 else 0 := by
      have hte := (mem_powerset.mp h').trans h
      simp [correction, inter_eq_left.mpr hte, sdiff_eq_empty_iff_subset.mpr hte]
    rw [sum_congr rfl ht]
    simp [h, mem_powerset]
  · obtain ⟨j,hj,hje⟩ := not_subset.mp h
    simp only [h, and_false, if_false]
    exact sum_cancel_insert s _ j hj fun t ht =>
      corr_insert hje (fun htj => notMem_erase j s (ht htj))

private theorem eq_of_zeta (u : Finset ℕ) (v w : Finset ℕ → ℤ)
    (hz : ∀ s ⊆ u, ∑ t ∈ s.powerset, v t = ∑ t ∈ s.powerset, w t)
    (s : Finset ℕ) (hs : s ⊆ u) : v s = w s := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    have hm : s ∈ s.powerset := mem_powerset.mpr (Subset.rfl)
    have he : ∑ t ∈ s.powerset.erase s, v t = ∑ t ∈ s.powerset.erase s, w t := by
      apply sum_congr rfl
      intro t ht
      obtain ⟨hne, ht⟩ := mem_erase.mp ht
      have ht' := mem_powerset.mp ht
      exact ih t (lt_of_le_of_ne ht' hne) (ht'.trans hs)
    have ha := hz s hs
    rw [← sum_erase_add _ _ hm, ← sum_erase_add _ _ hm, he] at ha
    exact add_left_cancel ha

private theorem peaks_insert {t : Finset ℕ} {j : ℕ}
    (hleft : j ≤ 1 ∨ j-1 ∈ t) (hright : j+1 ∉ t) :
    peaks (insert j t) = peaks t := by
  ext i
  simp only [peaks, mem_filter, mem_insert]
  by_cases h : i = j
  · subst i
    rcases hleft with h | h
    · have : ¬ 1 < j := by omega
      simp [this]
    · simp [h]
  · by_cases h' : i-1 = j
    · by_cases hi : 1 < i
      · have hij : i = j+1 := by omega
        simp [hij, hright]
      · simp [h, hi]
    · simp [h, h']

/-- A correction cancels on each individual peak set. The odd cut after
the final prescribed even descent can be toggled. -/
theorem correction_peak_sum (u e a p : Finset ℕ) (j : ℕ) (hu : j ∈ u)
    (he : j ∉ e) (hl : j ≤ 1 ∨ j-1 ∈ a)
    (hr : j+1 ∈ e ∨ j+1 ∉ u) (ha : j+1 ∉ a) :
    (∑ t ∈ u.powerset, if peaks t = p then correction e a t else 0) = 0 := by
  apply sum_cancel_insert u _ j hu
  intro t ht
  have htu := ht.trans (erase_subset j u)
  have htj : j ∉ t := fun h => notMem_erase j u (ht h)
  have hc := corr_insert (a := a) he htj
  by_cases hta : t ∩ e = a
  · have hl' : j ≤ 1 ∨ j-1 ∈ t := hl.imp_right fun hx =>
      mem_of_mem_inter_left (hta ▸ hx)
    have hr' : j+1 ∉ t := by
      intro hx
      rcases hr with h | h
      · exact ha (hta ▸ mem_inter.mpr ⟨hx,h⟩)
      · exact h (htu hx)
    rw [peaks_insert hl' hr', hc]
    split <;> simp
  · have hz : correction e a t = 0 := by simp [correction, hta]
    simp [hc, hz]

def evenCuts (n : ℕ) := (cuts (2*n)).filter (fun j => j % 2 = 0)

/-- The half-count consequence, stated for the exact descent distributions.
The hypothesis is the monomial-coefficient statement of AEGR Lemma 4.1. -/
theorem peak_distribution (n : ℕ) (hn : 0 < n) (a p : Finset ℕ)
    (ha : a ⊆ evenCuts n) (cyc ord : Finset ℕ → ℤ)
    (hAEGR : ∀ s ⊆ cuts (2*n),
      ∑ t ∈ s.powerset, (2 * cyc t - ord t) =
      if a ⊆ s ∧ s ⊆ evenCuts n then 1 else 0) :
    2 * (∑ t ∈ (cuts (2*n)).powerset, if peaks t = p then cyc t else 0) =
        ∑ t ∈ (cuts (2*n)).powerset, if peaks t = p then ord t else 0 := by
  classical
  let m := (insert 0 a).max' (by simp)
  have hm : m = 0 ∨ m ∈ a := mem_insert.mp (max'_mem _ _)
  have hm' : m < 2*n ∧ m%2 = 0 := by
    rcases hm with h | h
    · simp [h]; omega
    · have hh := mem_filter.mp (ha h)
      exact ⟨(mem_Ico.mp hh.1).2, hh.2⟩
  have hmax : ∀ i ∈ a, i ≤ m := fun i hi => le_max' _ _ (mem_insert_of_mem hi)
  have hmem : m+1 ∈ cuts (2*n) := mem_Ico.mpr (by omega)
  have he : m+1 ∉ evenCuts n := by
    intro h
    have := (mem_filter.mp h).2
    omega
  have hl : m+1 ≤ 1 ∨ m+1-1 ∈ a := by simpa using hm
  have hr : m+1+1 ∈ evenCuts n ∨ m+1+1 ∉ cuts (2*n) := by
    by_cases h : m+1+1 ∈ cuts (2*n)
    · exact Or.inl (mem_filter.mpr ⟨h, by omega⟩)
    · exact Or.inr h
  have hafter : m+1+1 ∉ a := by
    intro h
    have := hmax _ h
    omega
  have hcorr (t : Finset ℕ) (ht : t ⊆ cuts (2*n)) :
      2 * cyc t - ord t = correction (evenCuts n) a t :=
    eq_of_zeta (cuts (2*n)) _ _ (fun s hs => (hAEGR s hs).trans
      (correction_zeta _ _ s).symm) t ht
  have hzero := correction_peak_sum (cuts (2*n)) (evenCuts n) a p (m+1)
    hmem he hl hr hafter
  rw [← sub_eq_zero, mul_sum, ← sum_sub_distrib]
  convert hzero using 1
  apply sum_congr rfl
  intro t ht
  split_ifs <;> simp [hcorr t (mem_powerset.mp ht)]

open Equiv
open scoped Classical


def doubledDescents {n : ℕ} (σ : Perm (Fin n)) := (descents σ).image (fun i => 2*i)

private theorem doubles_even {n : ℕ} (σ : Perm (Fin n)) : doubledDescents σ ⊆ evenCuts n := by
  intro j hj
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
  obtain ⟨hlt,hgt⟩ := mem_Ico.mp (mem_filter.mp hi).1
  exact mem_filter.mpr ⟨mem_Ico.mpr (by omega), by omega⟩

private theorem sum_descent_fibers {n : ℕ} (x : Finset (Perm (Fin n))) (u : Finset ℕ)
    (hu : ∀ π ∈ x, descents π ⊆ u) (P : Finset ℕ → Prop) [DecidablePred P] :
    (∑ t ∈ u.powerset, if P t then ((x.filter (fun π => descents π = t)).card : ℤ) else 0)
     = ((x.filter (fun π => P (descents π))).card : ℤ) := by
  classical
  have hf (t : Finset ℕ) :
      (if P t then ((x.filter (fun π => descents π = t)).card : ℤ) else 0)
       = ∑ π ∈ x, if descents π = t ∧ P t then (1:ℤ) else 0 := by
    by_cases h : P t
    · simp [h]
    · simp [h]
  simp_rw [hf]
  rw [sum_comm]
  have hs (π : Perm (Fin n)) (hπ : π ∈ x) :
      (∑ t ∈ u.powerset, if descents π = t ∧ P t then (1:ℤ) else 0) =
       if P (descents π) then 1 else 0 := by
    rw [sum_eq_single (descents π)]
    · simp
    · intro s hs hne
      simp [Ne.symm hne]
    · intro hn
      exact False.elim (hn (mem_powerset.mpr (hu π hπ)))
  rw [sum_congr rfl hs]
  simp

/-- The monomial-coefficient form of Lemma 4.1 of AEGR. The source proves
this when σ is an n-cycle. It is stated only in terms of actual permutations. -/
def SourceDescentIdentity {n : ℕ} (σ : Perm (Fin n)) : Prop :=
  ∀ s ⊆ cuts (2*n),
    2 * (((byCycle σ).filter (fun π => descents π ⊆ s)).card : ℤ) -
        (((ordinary σ).filter (fun π => descents π ⊆ s)).card : ℤ)
      = if doubledDescents σ ⊆ s ∧ s ⊆ evenCuts n then 1 else 0

private theorem count_below {n : ℕ} (x : Finset (Perm (Fin n))) (s : Finset ℕ) :
    (∑ t ∈ s.powerset, ((x.filter (fun π => descents π = t)).card : ℤ)) =
    ((x.filter (fun π => descents π ⊆ s)).card : ℤ) := by
  let y := x.filter (fun π => descents π ⊆ s)
  have hp : ∀ π ∈ y, descents π ⊆ s := fun π h => (mem_filter.mp h).2
  have hs (t : Finset ℕ) (ht : t ∈ s.powerset) :
      x.filter (fun π => descents π = t) = y.filter (fun π => descents π = t) := by
    ext π
    simp only [y, mem_filter]
    constructor
    · rintro ⟨hm, rfl⟩
      exact ⟨⟨hm, mem_powerset.mp ht⟩, rfl⟩
    · exact fun h => ⟨h.1.1,h.2⟩
  have h := sum_descent_fibers y s hp (fun _ => True)
  simpa [y, sum_congr rfl (fun t ht => congrArg (fun l : Finset (Perm (Fin n)) => (l.card : ℤ))
    (hs t ht))] using h

/-- Every prescribed interior peak set has twice as many ordinary shuffled
permutations as shuffled-by-cycle ones, given AEGR's published descent identity. -/
theorem half_count_of_source {n : ℕ} (hn : 0 < n) (σ : Perm (Fin n))
    (hAEGR : SourceDescentIdentity σ) (p : Finset ℕ) :
    2 * ((byCycle σ).filter (fun π => peaks (descents π) = p)).card =
        ((ordinary σ).filter (fun π => peaks (descents π) = p)).card := by
  classical
  let c := fun t => (((byCycle σ).filter (fun π => descents π = t)).card : ℤ)
  let o := fun t => (((ordinary σ).filter (fun π => descents π = t)).card : ℤ)
  have hd (s : Finset ℕ) (hs : s ⊆ cuts (2*n)) :
      (∑ t ∈ s.powerset, (2*c t - o t)) =
      if doubledDescents σ ⊆ s ∧ s ⊆ evenCuts n then 1 else 0 := by
    simp only [c, o, sum_sub_distrib, ← mul_sum, count_below]
    exact hAEGR s hs
  have hu (π : Perm (Fin (n+n))) : descents π ⊆ cuts (2*n) := by
    rw [two_mul]
    exact filter_subset _ _
  have h := peak_distribution n hn (doubledDescents σ) p (doubles_even σ) c o hd
  have h' := (congrArg (fun z : ℤ => 2*z)
    (sum_descent_fibers (byCycle σ) _ (fun π _ => hu π) (fun t => peaks t = p))).symm.trans
    (h.trans (sum_descent_fibers (ordinary σ) _ (fun π _ => hu π) (fun t => peaks t = p)))
  exact_mod_cast h'

end CycleShufflePeaks

namespace CycleShufflePeaks.Necklace
open Equiv
open scoped Classical
variable {n : ℕ}

def IncreasingTies (q : Fin n → ℕ) (w : Perm (Fin n)) : Prop :=
  ∀ x y, x < y → q x = q y → w x < w y

def orbitWord (w : Perm (Fin n)) (q : Fin n → ℕ) (x : Fin n) : Lex (ℕ → ℕ) :=
  toLex (fun k => q ((w^k) x))

@[simp] theorem orbit_zero (w : Perm (Fin n)) (q : Fin n → ℕ) (x : Fin n) :
    orbitWord w q x 0 = q x := by simp [orbitWord]

@[simp] theorem orbit_next (w : Perm (Fin n)) (q : Fin n → ℕ) (x : Fin n) (k : ℕ) :
    orbitWord w q x (k+1) = orbitWord w q (w x) k := by
  simp [orbitWord, pow_succ, Perm.mul_apply]

private theorem iter_lt {w : Perm (Fin n)} {q : Fin n → ℕ} (h : IncreasingTies q w)
    {x y : Fin n} (hxy : x < y) (k : ℕ)
    (h' : ∀ j < k, orbitWord w q x j = orbitWord w q y j) :
    (w^k) x < (w^k) y := by
  induction k with
  | zero => simpa using hxy
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply, Perm.mul_apply]
    exact h _ _ (ih (fun j hj => h' j (by omega))) (h' k (by omega))

/-- In a stable standardization the alphabet itineraries appear in sorted order. -/
theorem orbit_monotone {w : Perm (Fin n)} {q : Fin n → ℕ} (hq : Monotone q)
    (h : IncreasingTies q w) : Monotone (orbitWord w q) := by
  apply monotone_iff_forall_lt.mpr
  intro x y hxy
  apply le_of_not_gt
  rintro ⟨k, hpre, hlt⟩
  have hi := iter_lt h hxy k (fun j hj => (hpre j hj).symm)
  exact (not_lt_of_ge (hq hi.le)) hlt

private theorem pow_intertwines {w v θ : Perm (Fin n)}
    (h : ∀ x, θ (w x) = v (θ x)) (k : ℕ) (x : Fin n) :
    θ ((w^k) x) = (v^k) (θ x) := by
  induction k with
  | zero => simp
  | succ k ih => simpa [pow_succ', Perm.mul_apply, h] using congrArg v ih

/-- A conjugacy preserving the alphabet sends each periodic word to itself. -/
theorem orbit_conjugate {w v θ : Perm (Fin n)} {q r : Fin n → ℕ}
    (hθ : ∀ x, θ (w x) = v (θ x)) (hq : ∀ x, r (θ x) = q x) (x : Fin n) :
    orbitWord v r (θ x) = orbitWord w q x := by
  apply toLex_inj.mpr
  funext k
  simp only [← pow_intertwines hθ k, hq]

private theorem past_as_power (w : Perm (Fin n)) :
    w ^ (Fintype.card (Perm (Fin n)) - 1) = w⁻¹ := by
  apply eq_inv_iff_mul_eq_one.mpr
  rw [← pow_succ, Nat.sub_add_cancel (by exact Fintype.card_pos), pow_card_eq_one]

/-- Stable permutations with the same colored conjugacy class are equal.
Sorted orbit words first recover the symbol preceding each site. The stable
sort of those preceding symbols recovers the permutation itself. -/
theorem stable_unique {w v θ : Perm (Fin n)} {q : Fin n → ℕ}
    (hm : Monotone q) (hw : IncreasingTies q w) (hv : IncreasingTies q v)
    (hθ : ∀ x, θ (w x) = v (θ x)) (hq : ∀ x, q (θ x) = q x) : w = v := by
  have he : orbitWord v q ∘ θ = orbitWord w q := funext (orbit_conjugate hθ hq)
  have hw' : Monotone (orbitWord v q ∘ θ) := he ▸ orbit_monotone hm hw
  have hv' : Monotone (orbitWord v q ∘ Equiv.refl _) := orbit_monotone hm hv
  have hkeys : orbitWord w q = orbitWord v q :=
    he ▸ Tuple.unique_monotone hw' hv'
  let K := Fintype.card (Perm (Fin n)) - 1
  have hp (x : Fin n) : q (w.symm x) = q (v.symm x) := by
    have heq := congrArg (fun t : Lex (ℕ → ℕ) => t K) (congrFun hkeys x)
    simpa [orbitWord, K, past_as_power] using heq
  let f := q ∘ w.symm
  have hfw (i : Fin n) : f (w i) = q i := by simp [f]
  have hfv (i : Fin n) : f (v i) = q i := by simp [f, hp]
  have hsort (u : Perm (Fin n)) (hu : IncreasingTies q u)
      (hk : ∀ i, f (u i) = q i) : u = Tuple.sort f := by
    apply Tuple.eq_sort_iff.mpr
    constructor
    · intro i j hij
      simpa only [Function.comp_apply, hk] using hm hij
    · intro i j hij h
      exact hu i j hij (by simpa [hk] using h)
  exact (hsort w hw hfw).trans (hsort v hv hfv).symm

/-- A stable sort orders distinct keys first, then ties by the initial positions. -/
theorem rank_lt_iff {α : Type*} [LinearOrder α] (f : Fin n → α) (x y : Fin n) :
    (Tuple.sort f).symm x < (Tuple.sort f).symm y ↔ f x < f y ∨ f x = f y ∧ x < y := by
  let s := Tuple.sort f
  have hs := (Tuple.eq_sort_iff (σ := s) (f := f)).mp rfl
  have forward (a b : Fin n) (h : s.symm a < s.symm b) :
      f a < f b ∨ f a = f b ∧ a < b := by
    have ha : f a ≤ f b := by simpa [Function.comp_apply] using hs.1 h.le
    rcases ha.lt_or_eq with h' | h'
    · exact Or.inl h'
    · exact Or.inr ⟨h', by simpa using hs.2 _ _ h (by simpa using h')⟩
  refine ⟨forward x y, fun h => lt_of_not_ge fun h' => ?_⟩
  rcases h'.lt_or_eq with h' | h'
  · have := forward y x h'
    rcases h with h | ⟨h1,h2⟩ <;> rcases this with h' | ⟨h3,h4⟩ <;> order
  · have := s.symm.injective h'
    subst y
    simp at h

private theorem shift_lt {w : Perm (Fin n)} {q : Fin n → ℕ} {x y : Fin n}
    (h : q x = q y) : orbitWord w q x < orbitWord w q y ↔
      orbitWord w q (w x) < orbitWord w q (w y) := by
  constructor
  · rintro ⟨k,hp,hk⟩
    cases k with
    | zero => simp [h] at hk
    | succ k =>
      exact ⟨k, fun j hj => by simpa using hp (j+1) (by omega), by simpa using hk⟩
  · rintro ⟨k,hp,hk⟩
    refine ⟨k+1, ?_, by simpa using hk⟩
    intro j hj
    cases j with
    | zero => simpa using h
    | succ j => simpa using hp j (by omega)

private theorem shift_eq {w : Perm (Fin n)} {q : Fin n → ℕ} {x y : Fin n}
    (h : orbitWord w q x = orbitWord w q y) :
      orbitWord w q (w x) = orbitWord w q (w y) := by
  apply toLex_inj.mpr
  funext j
  simpa [orbitWord, pow_succ, Perm.mul_apply] using
    congrArg (fun t : Lex (ℕ → ℕ) => t (j+1)) h

noncomputable def sortedSites (q : Fin n → ℕ) (w : Perm (Fin n)) :=
  Tuple.sort (orbitWord w q)
noncomputable def normalized (q : Fin n → ℕ) (w : Perm (Fin n)) :=
  ((sortedSites q w).trans w).trans (sortedSites q w).symm

/-- Sorting the starting sites of the periodic words produces a permutation
whose one-line form increases on each equal-symbol interval. -/
theorem normalize_stable {q : Fin n → ℕ} {w : Perm (Fin n)} (hw : IncreasingTies q w) :
    Monotone (q ∘ sortedSites q w) ∧ IncreasingTies (q ∘ sortedSites q w) (normalized q w) := by
  let s := sortedSites q w
  have hs (i j : Fin n) (h : i < j) :
      orbitWord w q (s i) < orbitWord w q (s j) ∨
        orbitWord w q (s i) = orbitWord w q (s j) ∧ s i < s j :=
    (rank_lt_iff _ _ _).mp (by change s.symm (s i) < s.symm (s j); simpa using h)
  constructor
  · apply monotone_iff_forall_lt.mpr
    intro i j hij
    change q (s i) ≤ q (s j)
    rcases hs i j hij with ⟨k, hk, hl⟩ | ⟨hk,_⟩
    · cases k with
      | zero => simpa using hl.le
      | succ k => exact le_of_eq (by simpa using hk 0 (by omega))
    · exact le_of_eq (by simpa using congrArg (fun f : Lex (ℕ → ℕ) => f 0) hk)
  · intro i j hij hq
    change q (s i) = q (s j) at hq
    change s.symm (w (s i)) < s.symm (w (s j))
    apply (rank_lt_iff _ _ _).mpr
    rcases hs i j hij with h | ⟨h,h'⟩
    · exact Or.inl ((shift_lt (w := w) hq).mp h)
    · exact Or.inr ⟨shift_eq h, hw _ _ h' hq⟩

/-- A listed subcycle whose alphabet is already sorted retains its rank
order under the global necklace normalization. -/
theorem sortedSites_preserves_copy {m : ℕ} {q : Fin n → ℕ} {w : Perm (Fin n)}
    (ι : Fin m → Fin n) (v : Perm (Fin m)) (hι : StrictMono ι)
    (hstep : ∀ i, w (ι i) = ι (v i)) (hq : Monotone (q ∘ ι))
    (hv : IncreasingTies (q ∘ ι) v) :
    StrictMono ((sortedSites q w).symm ∘ ι) := by
  have hc (k : ℕ) (i : Fin m) : (w^k) (ι i) = ι ((v^k) i) := by
    induction k with
    | zero => simp
    | succ k ih => simp [pow_succ', Perm.mul_apply, ih, hstep]
  have hwords (i : Fin m) : orbitWord w q (ι i) = orbitWord v (q ∘ ι) i := by
    apply toLex_inj.mpr
    funext k
    simp only [hc, Function.comp_apply]
  intro i j hij
  apply (rank_lt_iff _ _ _).mpr
  simp only [hwords]
  exact ((orbit_monotone hq hv hij.le).lt_or_eq).imp_right (fun h => ⟨h, hι hij⟩)

end CycleShufflePeaks.Necklace

namespace CycleShufflePeaks
open Equiv Function Necklace
open scoped Classical
variable {n : ℕ}
abbrev Twice (n : ℕ) := Fin (n+n)
abbrev leftSite (i : Fin n) : Twice n := i.castAdd n
abbrev rightSite (i : Fin n) : Twice n := i.natAdd n

@[simp] theorem blocks_left (σ : Perm (Fin n)) (i : Fin n) :
    twoBlocks σ (leftSite i) = leftSite (σ i) := by
  change finSumFinEquiv ((σ.sumCongr σ) (finSumFinEquiv.symm (Fin.castAdd n i))) = _
  rw [finSumFinEquiv_symm_apply_castAdd]
  rfl
@[simp] theorem blocks_right (σ : Perm (Fin n)) (i : Fin n) :
    twoBlocks σ (rightSite i) = rightSite (σ i) := by
  change finSumFinEquiv ((σ.sumCongr σ) (finSumFinEquiv.symm (Fin.natAdd n i))) = _
  rw [finSumFinEquiv_symm_apply_natAdd]
  rfl

private theorem left_strict : StrictMono (@leftSite n) := fun _ _ h => h
private theorem right_strict : StrictMono (@rightSite n) := fun i j h => by
  change n+i.val < n+j.val
  omega

def Rearrangement {N : ℕ} (q f : Fin N → ℕ) := ∃ θ : Perm (Fin N), f = q ∘ θ

private theorem rearrange_unique {N : ℕ} {q f : Fin N → ℕ} (h : Rearrangement q f)
    (hq : Monotone q) (hf : Monotone f) : f = q := by
  obtain ⟨θ,rfl⟩ := h
  exact Tuple.unique_monotone hf (show Monotone (q ∘ Equiv.refl _) from hq)

private theorem rearrange_comp {N : ℕ} {q f : Fin N → ℕ} (h : Rearrangement q f)
    (u : Perm (Fin N)) : Rearrangement q (f ∘ u) := by
  obtain ⟨θ,rfl⟩ := h
  exact ⟨u.trans θ,rfl⟩

structure ValidProfile (σ : Perm (Fin n)) (q f : Twice n → ℕ) : Prop where
  symbols : Rearrangement q f
  left : Monotone (f ∘ leftSite)
  right : Monotone (f ∘ rightSite)
  ties : IncreasingTies f (twoBlocks σ)

noncomputable def profiles (σ : Perm (Fin n)) (q : Twice n → ℕ) : Finset (Twice n → ℕ) :=
  (Finset.univ.image fun θ : Perm (Twice n) => q ∘ θ).filter (ValidProfile σ q)

@[simp] theorem mem_profiles {σ : Perm (Fin n)} {q f : Twice n → ℕ} :
    f ∈ profiles σ q ↔ ValidProfile σ q f := by
  simp only [profiles, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨And.right,fun h => ⟨h.symbols.imp fun _ he => he.symm,h⟩⟩

def record {N : ℕ} (q : Fin N → ℕ) (u : Perm (Fin N)) := q ∘ u.symm

noncomputable def ordinaryOf (σ : Perm (Fin n)) (f : Twice n → ℕ) :=
  Tuple.sort (f ∘ (twoBlocks σ).symm)

def ordinaryRecord (σ : Perm (Fin n)) (q : Twice n → ℕ) (π : Perm (Twice n)) :=
  (q ∘ π.symm) ∘ twoBlocks σ

theorem ordinaryOf_properties {σ : Perm (Fin n)} {q f : Twice n → ℕ} (hq : Monotone q)
    (h : ValidProfile σ q f) : ordinaryOf σ f ∈ ordinary σ ∧
    IncreasingTies q (ordinaryOf σ f) ∧ ordinaryRecord σ q (ordinaryOf σ f) = f := by
  let W := twoBlocks σ
  let g := f ∘ W.symm
  let p := ordinaryOf σ f
  have hp : p = Tuple.sort g := rfl
  have hsort := Tuple.eq_sort_iff.mp hp
  have hs : g ∘ p = q := rearrange_unique (rearrange_comp (rearrange_comp h.symbols W.symm) p) hq hsort.1
  have hk (i : Twice n) : g (p i) = q i := congrFun hs i
  have hr (x : Twice n) : q (p.symm (W x)) = f x := by
    simpa [g] using (hk (p.symm (W x))).symm
  refine ⟨?_,fun i j hij hqij => hsort.2 i j hij (by simpa only [hk] using hqij),funext hr⟩
  rw [ordinary, Finset.mem_image]
  refine ⟨p.trans W.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
  · have step (ι : Fin n → Twice n) (hι : StrictMono ι) (hf : Monotone (f ∘ ι)) :
        StrictMono (fun i => p.symm (W (ι i))) := by
      intro i j hij
      apply (rank_lt_iff g _ _).mpr
      have hm := hf hij.le
      simp only [Function.comp_apply] at hm
      simpa [g] using hm.lt_or_eq.imp_right (fun he => ⟨he,h.ties _ _ (hι hij) he⟩)
    exact ⟨step _ left_strict h.left, step _ right_strict h.right⟩
  · ext i
    simp [W,p]

noncomputable def cyclicOf (σ : Perm (Fin n)) (f : Twice n → ℕ) :=
  normalized f (twoBlocks σ)

theorem cyclicOf_properties {σ : Perm (Fin n)} {q f : Twice n → ℕ} (hq : Monotone q)
    (h : ValidProfile σ q f) : ∃ u, isShuffle u ∧ cyclicOf σ f = (u.trans (twoBlocks σ)).trans u.symm ∧
      record q u = f ∧ IncreasingTies q (cyclicOf σ f) := by
  let W := twoBlocks σ
  let u := sortedSites f W
  have hs := normalize_stable h.ties
  have hs' : f ∘ u = q := rearrange_unique (rearrange_comp h.symbols u) hq hs.1
  have copy (ι : Fin n → Twice n) (hι : StrictMono ι) (hm : Monotone (f ∘ ι))
      (hw : ∀ i, W (ι i) = ι (σ i)) : StrictMono (u.symm ∘ ι) := by
    apply sortedSites_preserves_copy ι σ hι hw hm
    intro i j hij he
    apply hι.lt_iff_lt.mp
    rw [← hw, ← hw]
    exact h.ties _ _ (hι hij) he
  refine ⟨u,⟨copy _ left_strict h.left (blocks_left σ), copy _ right_strict h.right
      (blocks_right σ)⟩, rfl, ?_, ?_⟩
  · funext x
    simpa [record] using (congrFun hs' (u.symm x)).symm
  · rw [← hs']
    exact hs.2

def site (c : Bool) (i : Fin n) : Twice n := if c then rightSite i else leftSite i
@[simp] theorem site_false (i : Fin n) : site false i = leftSite i := rfl
@[simp] theorem site_true (i : Fin n) : site true i = rightSite i := rfl
@[simp] theorem blocks_site (σ : Perm (Fin n)) (c : Bool) (i : Fin n) :
    twoBlocks σ (site c i) = site c (σ i) := by
  cases c
  · exact blocks_left σ i
  · exact blocks_right σ i
theorem site_surj (x : Twice n) : ∃ c i, site c i = x := by
  exact Fin.addCases (fun i => ⟨false,i,rfl⟩) (fun i => ⟨true,i,rfl⟩) x
theorem site_ne (i j : Fin n) : site false i ≠ site true j := by
  intro he
  have := congrArg Fin.val he
  change i.val = n + j.val at this
  omega


private theorem sorted_ranks {φ : Fin n → Fin n} (h : StrictMono φ) (x : Fin n) : φ x = x := by
  let p := Equiv.ofBijective φ ⟨h.injective,Finite.surjective_of_injective h.injective⟩
  have hh := Tuple.unique_monotone (f := id) (σ := p) (τ := Equiv.refl _)
    (show Monotone (id ∘ p) from h.monotone) monotone_id
  exact congrFun hh x

private theorem chart_order {u : Perm (Twice n)} (h : isShuffle u) (c : Bool) :
    StrictMono (u.symm ∘ site c) := by cases c <;> first | exact h.1 | exact h.2

/-- Two increasing charts inducing one cyclic shuffle differ only by
interchanging the two entire copies. Transitivity includes the one-letter cycle. -/
theorem chart_dichotomy {σ : Perm (Fin n)} (hσ : TransitiveCycle σ) (hn : 0 < n)
    {u v : Perm (Twice n)} (hu : isShuffle u) (hv : isShuffle v)
    (h : (u.trans (twoBlocks σ)).trans u.symm = (v.trans (twoBlocks σ)).trans v.symm) :
    (∀ c i, v (u.symm (site c i)) = site c i) ∨
    (∀ c i, v (u.symm (site c i)) = site (!c) i) := by
  let W := twoBlocks σ
  let γ := u.symm.trans v
  have hγ (x : Twice n) : γ (W x) = W (γ x) := by
    have he := congrArg (fun p : Perm (Twice n) => v (p (u.symm x))) h
    simpa [W,γ] using he
  have hγk (c : Bool) (i : Fin n) (k : ℕ) : (W^k) (site c i) = site c ((σ^k) i) := by
    induction k with
    | zero => simp
    | succ k ih => simp [pow_succ', Perm.mul_apply, ih, W]
  have hpow (k : ℕ) (i : Twice n) : γ ((W^k) i) = (W^k) (γ i) := by
    induction k with
    | zero => simp
    | succ k ih => simp [pow_succ',Perm.mul_apply,hγ,ih]
  let z : Fin n := ⟨0,hn⟩
  have whole (c : Bool) : ∃ d, ∀ i, γ (site c i) = site d i := by
    obtain ⟨d,k,hk⟩ := site_surj (γ (site c z))
    have hcov (i : Fin n) : ∃ j, γ (site c i) = site d j := by
      obtain ⟨t,ht⟩ := hσ z i
      refine ⟨(σ^t) k,?_⟩
      rw [← ht, ← hγk, hpow, ← hk, hγk]
    choose φ hφ using hcov
    have hmon : StrictMono φ := by
      intro i j hij
      apply (chart_order hv d).lt_iff_lt.mp
      simp only [Function.comp_apply, ←hφ, γ, Equiv.trans_apply, Equiv.symm_apply_apply]
      exact chart_order hu c hij
    exact ⟨d,fun i => (hφ i).trans (congrArg (site d) (sorted_ranks hmon i))⟩
  obtain ⟨c,hc⟩ := whole false
  obtain ⟨d,hd⟩ := whole true
  have hne : c ≠ d := by
    intro he
    subst d
    exact site_ne z z (γ.injective ((hc z).trans (hd z).symm))
  cases c <;> cases d <;> simp_all only [ne_eq,not_true_eq_false, Bool.false_eq_true,
    Bool.true_eq_false, not_false_eq_true]
  · left; intro c i; cases c <;> first | exact hc i | exact hd i
  · right; intro c i; cases c <;> first | exact hc i | exact hd i

def switch {n : ℕ} : Perm (Twice n) := finAddFlip
@[simp] theorem switch_site (c : Bool) (i : Fin n) : switch (site c i) = site (!c) i := by
  cases c
  · exact finAddFlip_apply_castAdd i n
  · exact finAddFlip_apply_natAdd i n
@[simp] theorem switch_switch (i : Twice n) : switch (switch i) = i := by
  obtain ⟨c,k,rfl⟩ := site_surj i
  rw [switch_site,switch_site,Bool.not_not]
theorem switch_blocks (σ : Perm (Fin n)) (x : Twice n) :
    switch (twoBlocks σ x) = twoBlocks σ (switch x) := by
  obtain ⟨c,i,rfl⟩ := site_surj x
  rw [blocks_site,switch_site,switch_site,blocks_site]

private theorem level_ties {σ : Perm (Fin n)} {f : Twice n → ℕ}
    (h : ∀ c, IncreasingTies (f ∘ site c) σ) : IncreasingTies f (twoBlocks σ) := by
  intro x y hlt hf
  obtain ⟨c,i,rfl⟩ := site_surj x
  obtain ⟨d,j,rfl⟩ := site_surj y
  rw [blocks_site,blocks_site]
  cases c <;> cases d
  · exact left_strict (h false i j (left_strict.lt_iff_lt.mp hlt) hf)
  · change (σ i).val < n+(σ j).val
    omega
  · change n+i.val < j.val at hlt
    omega
  · exact right_strict (h true i j (right_strict.lt_iff_lt.mp hlt) hf)

private theorem site_strict (c : Bool) : StrictMono (@site n c) := by
  cases c <;> first | exact left_strict | exact right_strict

theorem flip_profile {σ : Perm (Fin n)} {q f : Twice n → ℕ} (h : ValidProfile σ q f) :
    ValidProfile σ q (f ∘ switch) := by
  refine ⟨rearrange_comp h.symbols _, ?_, ?_, level_ties ?_⟩
  · intro i j hij
    change f (switch (site false i)) ≤ f (switch (site false j))
    rw [switch_site,switch_site]
    exact h.right hij
  · intro i j hij
    change f (switch (site true i)) ≤ f (switch (site true j))
    rw [switch_site,switch_site]
    exact h.left hij
  · intro c i j hij he
    apply (site_strict (!c)).lt_iff_lt.mp
    rw [←blocks_site,←blocks_site]
    apply h.ties _ _ ((site_strict (!c)) hij)
    simpa only [Function.comp_apply,switch_site] using he

theorem chart_profile {σ : Perm (Fin n)} {q : Twice n → ℕ} (hq : Monotone q)
    {u : Perm (Twice n)} (hu : isShuffle u)
    (ht : ∀ c i j, i < j → record q u (site c i) = record q u (site c j) → σ i < σ j) :
    ValidProfile σ q (record q u) :=
  ⟨⟨u.symm,rfl⟩, hq.comp hu.1.monotone, hq.comp hu.2.monotone, level_ties ht⟩

theorem ordinary_profile_inverse {σ : Perm (Fin n)} {q : Twice n → ℕ} (hq : Monotone q)
    {π : Perm (Twice n)} (hπ : π ∈ ordinary σ) (ht : IncreasingTies q π) :
    ValidProfile σ q (ordinaryRecord σ q π) ∧ ordinaryOf σ (ordinaryRecord σ q π) = π := by
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hπ
  have hu' := (Finset.mem_filter.mp hu).2
  let W := twoBlocks σ
  have hr : ordinaryRecord σ q (u.trans W) = record q u := by
    funext i
    simp [ordinaryRecord,record,W]
  rw [hr]
  constructor
  · apply chart_profile hq hu'
    intro c i j hij he
    apply (site_strict c).lt_iff_lt.mp
    have hh := ht _ _ (chart_order hu' c hij) he
    simpa only [Function.comp_apply,Equiv.trans_apply,Equiv.apply_symm_apply,blocks_site] using hh
  · symm
    apply Tuple.eq_sort_iff.mpr
    have he (x : Twice n) : (record q u ∘ W.symm) ((u.trans W) x) = q x := by simp [record]
    exact ⟨fun i j hij => by simpa only [Function.comp_apply,Equiv.trans_apply,record,
        Equiv.symm_apply_apply] using hq hij,
      fun i j hij hh => ht i j hij ((he i).symm.trans (hh.trans (he j)))⟩

theorem cyclic_chart_profile {σ : Perm (Fin n)} {q : Twice n → ℕ} (hq : Monotone q)
    {u : Perm (Twice n)} (hu : isShuffle u)
    (ht : IncreasingTies q ((u.trans (twoBlocks σ)).trans u.symm)) :
    ValidProfile σ q (record q u) := by
  apply chart_profile hq hu
  intro c i j hij he
  apply (chart_order hu c).lt_iff_lt.mp
  have hh := ht _ _ (chart_order hu c hij) he
  simpa only [Function.comp_apply,Equiv.trans_apply,Equiv.apply_symm_apply,blocks_site] using hh

private theorem compare_charts {σ : Perm (Fin n)} {q : Twice n → ℕ} (hq : Monotone q)
    {u v κ : Perm (Twice n)}
    (hu : IncreasingTies q ((u.trans (twoBlocks σ)).trans u.symm))
    (hv : IncreasingTies q ((v.trans (twoBlocks σ)).trans v.symm))
    (hk : ∀ i, κ (twoBlocks σ i) = twoBlocks σ (κ i))
    (hrec : ∀ i, record q v (κ i) = record q u i) :
    (u.trans (twoBlocks σ)).trans u.symm = (v.trans (twoBlocks σ)).trans v.symm := by
  apply stable_unique (θ := (u.trans κ).trans v.symm) hq hu hv
  · intro x
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply, hk]
  · intro x
    exact (hrec (u x)).trans (by simp [record])

theorem cyclic_records_same {σ : Perm (Fin n)} {q f g : Twice n → ℕ} (hq : Monotone q)
    (hf : ValidProfile σ q f) (hg : ValidProfile σ q g) (hσ : TransitiveCycle σ) (hn : 0 < n) :
    cyclicOf σ f = cyclicOf σ g ↔ f = g ∨ f = g ∘ switch := by
  obtain ⟨u,hu,hc,hr,ht⟩ := cyclicOf_properties hq hf
  obtain ⟨v,hv,hd,hs,hv'⟩ := cyclicOf_properties hq hg
  rw [hc] at ht ⊢
  rw [hd] at hv' ⊢
  constructor
  · intro he
    rcases chart_dichotomy hσ hn hu hv he with h | h
    · left
      rw [←hr,←hs]
      funext x
      obtain ⟨c,i,rfl⟩ := site_surj x
      exact congrArg q (v.symm_apply_eq.mpr (h c i).symm).symm
    · right
      rw [←hr,←hs]
      funext x
      obtain ⟨c,i,rfl⟩ := site_surj x
      exact congrArg q (v.symm_apply_eq.mpr ((switch_site c i).trans (h c i).symm)).symm
  · rintro (he|he)
    · apply compare_charts (κ := Equiv.refl _) hq ht hv' (fun _ => rfl)
      intro i
      rw [hr,hs,he]; rfl
    · apply compare_charts (κ := switch) hq ht hv' (switch_blocks σ)
      intro i
      rw [hr,hs,he]; rfl

theorem cyclic_profile_surjective {σ : Perm (Fin n)} {q : Twice n → ℕ} (hq : Monotone q)
    {π : Perm (Twice n)} (hπ : π ∈ byCycle σ) (ht : IncreasingTies q π) :
    ∃ f, ValidProfile σ q f ∧ cyclicOf σ f = π := by
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hπ
  have hf := cyclic_chart_profile hq (Finset.mem_filter.mp hu).2 ht
  refine ⟨_,hf,?_⟩
  obtain ⟨v,_,he,hv,ht'⟩ := cyclicOf_properties hq hf
  rw [he] at ht' ⊢
  exact compare_charts (κ := Equiv.refl _) hq ht' ht (fun _ => rfl)
    (fun i => (congrFun hv i).symm)

end CycleShufflePeaks

namespace CycleShufflePeaks
open Finset Equiv Necklace
open scoped Classical

private theorem paired_fiber_count {α β : Type*} [DecidableEq α] [DecidableEq β]
    (X : Finset α) (Y : Finset β) (g : α → β) (swap : α → α)
    (hs : ∀ x ∈ X, swap x ∈ X) (hi : ∀ x ∈ X, swap (swap x) = x)
    (hmap : ∀ x ∈ X, g x ∈ Y) (hsur : ∀ y ∈ Y, ∃ x ∈ X, g x = y)
    (hfib : ∀ x ∈ X, ∀ z ∈ X, g z = g x ↔ z = x ∨ z = swap x) :
    X.card + (X.filter (fun x => x = swap x)).card = 2*Y.card := by
  classical
  let A := X.filter (fun x => x = swap x)
  have ho := @card_eq_sum_card_fiberwise _ _ _ g X Y hmap
  have hA : (↑A : Set α).MapsTo g Y := fun x hx => hmap x (mem_filter.mp hx).1
  have hp := card_eq_sum_card_fiberwise hA
  change X.card + A.card = _
  rw [ho,hp,←sum_add_distrib]
  calc
    _ = ∑ _ ∈ Y, 2 := by
      apply sum_congr rfl
      intro y hy
      obtain ⟨x,hx,rfl⟩ := hsur y hy
      have hX : X.filter (fun z => g z = g x) = {x,swap x} := by
        ext z
        simp only [mem_filter,mem_insert,mem_singleton]
        exact ⟨fun h => (hfib x hx z h.1).mp h.2, fun h => by
          rcases h with rfl | rfl
          · exact ⟨hx,rfl⟩
          · exact ⟨hs x hx,(hfib x hx _ (hs x hx)).mpr (Or.inr rfl)⟩⟩
      have hfixed : A.filter (fun z => g z = g x) =
          (X.filter (fun z => g z = g x)).filter (fun z => z = swap z) := by
        ext z; simp [A,and_comm,and_left_comm]
      rw [hfixed,hX]
      by_cases h : x = swap x
      · have he : ({x,swap x} : Finset α) = {x} := by rw [←h]; simp
        rw [he]
        have hsx : ({x} : Finset α).filter (fun z => z = swap z) = {x} := by
          apply filter_eq_self.mpr
          intro z hz
          simpa only [mem_singleton.mp hz] using h
        rw [hsx]; simp
      · have h' := Ne.symm h
        simp [h,h', hi x hx]
    _ = _ := by simp [Nat.mul_comm]

theorem count_two_copies {n : ℕ} {σ : Perm (Fin n)} (hn : 0 < n) (hσ : TransitiveCycle σ)
    {q : Twice n → ℕ} (hq : Monotone q) :
    ((ordinary σ).filter (IncreasingTies q)).card +
      ((profiles σ q).filter (fun f => f = f ∘ switch)).card =
       2*((byCycle σ).filter (IncreasingTies q)).card := by
  classical
  let X := profiles σ q
  let O := (ordinary σ).filter (IncreasingTies q)
  let C := (byCycle σ).filter (IncreasingTies q)
  have hord : X.image (ordinaryOf σ) = O := by
    ext π
    constructor
    · intro h
      obtain ⟨f,hf,rfl⟩ := mem_image.mp h
      obtain ⟨h₁,h₂,_⟩ := ordinaryOf_properties hq (mem_profiles.mp hf)
      exact mem_filter.mpr ⟨h₁,h₂⟩
    · intro h
      obtain ⟨hπ,ht⟩ := mem_filter.mp h
      obtain ⟨hf,hr⟩ := ordinary_profile_inverse hq hπ ht
      exact mem_image.mpr ⟨_,mem_profiles.mpr hf,hr⟩
  have hinj : Set.InjOn (ordinaryOf σ) X := by
    intro f hf g hg he
    have h₁ := (ordinaryOf_properties hq (mem_profiles.mp hf)).2.2
    have h₂ := (ordinaryOf_properties hq (mem_profiles.mp hg)).2.2
    exact h₁.symm.trans ((congrArg (ordinaryRecord σ q) he).trans h₂)
  have hcard : O.card = X.card := hord ▸ card_image_of_injOn hinj
  change O.card + _ = 2*C.card
  rw [hcard]
  apply paired_fiber_count X C (cyclicOf σ) (fun f => f ∘ switch)
  · intro f hf
    exact mem_profiles.mpr (flip_profile (mem_profiles.mp hf))
  · intro f _
    funext i
    simp
  · intro f hf
    obtain ⟨u,hu,he,_,ht⟩ := cyclicOf_properties hq (mem_profiles.mp hf)
    exact mem_filter.mpr ⟨mem_image.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,hu⟩,he.symm⟩,ht⟩
  · intro π hπ
    obtain ⟨f,hf,he⟩ := cyclic_profile_surjective hq (mem_filter.mp hπ).1 (mem_filter.mp hπ).2
    exact ⟨f,mem_profiles.mpr hf,he⟩
  · intro f hf g hg
    exact cyclic_records_same hq (mem_profiles.mp hg) (mem_profiles.mp hf) hσ hn

end CycleShufflePeaks

namespace CycleShufflePeaks
open Equiv Finset Necklace

def rowAt (s : Finset ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => rowAt s j + if j+1 ∈ s then 1 else 0

theorem rowAt_mono (s : Finset ℕ) : Monotone (rowAt s) :=
  monotone_nat_of_le_succ fun j => by simp only [rowAt]; omega

def rows (n : ℕ) (s : Finset ℕ) (i : Fin n) := rowAt s i.val

theorem sorted_rows (n : ℕ) (s : Finset ℕ) : Monotone (rows n s) :=
  (rowAt_mono s).comp (fun _ _ h => h)

theorem ties_succ {m : ℕ} {q : Fin (m+1) → ℕ} {π : Perm (Fin (m+1))} (hq : Monotone q) :
    IncreasingTies q π ↔ ∀ i : Fin m, π i.succ < π i.castSucc → q i.castSucc < q i.succ := by
  constructor
  · intro ht i hi
    refine (hq (Fin.castSucc_le_succ i)).lt_of_ne ?_
    exact fun h => (not_lt_of_gt hi) (ht _ _ Fin.castSucc_lt_succ h)
  · intro h
    have hk : StrictMono (fun x => toLex (q x, π x)) := by
      apply Fin.strictMono_iff_lt_succ.mpr
      intro i
      apply Prod.Lex.toLex_lt_toLex.mpr
      rcases (hq (Fin.castSucc_le_succ (i := i))).lt_or_eq with hf | hf
      · exact Or.inl hf
      · apply Or.inr
        refine ⟨hf,lt_of_not_ge fun ha => ?_⟩
        have hne : π i.succ ≠ π i.castSucc := π.injective.ne Fin.castSucc_lt_succ.ne'
        exact (h i (ha.lt_of_ne hne)).ne hf
    intro x y hxy he
    exact ((Prod.Lex.toLex_lt_toLex.mp (hk hxy)).resolve_left he.not_lt).2

theorem descent_at {m : ℕ} (π : Perm (Fin (m+1))) (i : Fin m) :
    i.val+1 ∈ descents π ↔ π i.succ < π i.castSucc := by
  have h1 : i.val+1 < m+1 := by omega
  have h2 : i.val < m+1 := by omega
  change (i.val+1 ∈ (cuts (m+1)).filter _) ↔ _
  rw [Finset.mem_filter]
  have hu : i.val+1 ∈ cuts (m+1) := Finset.mem_Ico.mpr ⟨by omega,h1⟩
  rw [and_iff_right hu, Nat.add_sub_cancel]
  simp only [entry, dif_pos h1, dif_pos h2]
  rfl

theorem all_descents {m : ℕ} (π : Perm (Fin (m+1))) (X : ℕ → Prop) :
    (∀ j ∈ descents π, X j) ↔ ∀ i : Fin m, π i.succ < π i.castSucc → X (i.val+1) := by
  constructor
  · exact fun h i hi => h _ ((descent_at π i).mpr hi)
  · intro h j hj
    have hm := mem_Ico.mp (mem_filter.mp hj).1
    let i : Fin m := ⟨j-1,by omega⟩
    have hi : i.val+1=j := by dsimp [i]; omega
    rw [←hi] at hj ⊢
    exact h i ((descent_at π i).mp hj)

theorem descents_iff_ties {n : ℕ} (s : Finset ℕ) (π : Perm (Fin n)) :
    descents π ⊆ s ↔ IncreasingTies (rows n s) π := by
  cases n with
  | zero =>
    have he : descents π = ∅ := by simp [descents, cuts]
    exact ⟨fun _ i => Fin.elim0 i,fun _ => he ▸ empty_subset _⟩
  | succ m =>
    rw [ties_succ (sorted_rows _ s)]
    change (∀ j ∈ descents π, j ∈ s) ↔ _
    rw [all_descents]
    apply forall_congr'; intro i
    apply forall_congr'; intro _
    change (i.val+1 ∈ s) ↔ rowAt s i.val < rowAt s (i.val+1)
    simp only [rowAt]
    split <;> simp_all

end CycleShufflePeaks

namespace CycleShufflePeaks
open Equiv Finset Function Necklace
open scoped Classical
variable {n : ℕ}

def interleaved (c : Bool) (i : Fin n) : Twice n := ⟨2*i.val + (if c then 1 else 0),by
  split <;> omega⟩
def halfIndex (x : Twice n) : Fin n := ⟨x.val/2,by omega⟩
@[simp] theorem half_interleaved (c : Bool) (i : Fin n) :
    halfIndex (interleaved c i) = i := by
  apply Fin.ext
  cases c
  · simp [halfIndex,interleaved]
  · change (2*i.val+1)/2 = i.val
    omega

private def weaveFn (x : Twice n) : Twice n :=
  Fin.addCases (interleaved false) (interleaved true) x
@[simp] private theorem weaveFn_site (c : Bool) (i : Fin n) :
    weaveFn (site c i) = interleaved c i := by
  cases c
  · exact Fin.addCases_left i
  · exact Fin.addCases_right i
noncomputable def weave (n : ℕ) : Perm (Twice n) := Equiv.ofBijective weaveFn <|
  Finite.injective_iff_bijective.mp (by
    intro x y he
    obtain ⟨c,i,rfl⟩ := site_surj x
    obtain ⟨d,j,rfl⟩ := site_surj y
    simp only [weaveFn_site] at he
    have hij : i=j := by simpa using congrArg halfIndex he
    subst j
    have hh := congrArg Fin.val he
    cases c <;> cases d <;> simp_all [interleaved])
@[simp] theorem weave_site (c : Bool) (i : Fin n) : weave n (site c i) = interleaved c i :=
  weaveFn_site c i

def pairGood (σ : Perm (Fin n)) (q : Twice n → ℕ) : Prop :=
  (∀ i, q (interleaved false i) = q (interleaved true i)) ∧
    IncreasingTies (q ∘ interleaved false) σ
noncomputable def diagonalProfile (q : Twice n → ℕ) : Twice n → ℕ :=
  fun x => q (interleaved false (halfIndex (weave n x)))
@[simp] theorem diagonal_site (q : Twice n → ℕ) (c : Bool) (i : Fin n) :
    diagonalProfile q (site c i) = q (interleaved false i) := by simp [diagonalProfile]

private theorem diagonal_necessary {σ : Perm (Fin n)} {q f : Twice n → ℕ}
    (hq : Monotone q) (h : ValidProfile σ q f) (hfix : f = f ∘ switch) :
    pairGood σ q ∧ f = diagonalProfile q := by
  let L : Twice n → ℕ := fun x => f (site false (halfIndex x))
  have hpair (c : Bool) (i : Fin n) : f (site c i) = f (site false i) := by
    cases c
    · rfl
    · simpa only [comp_apply,switch_site,Bool.not_true] using congrFun hfix (site true i)
  have he : L = f ∘ (weave n).symm := by
    funext x
    obtain ⟨c,i,hi⟩ := site_surj ((weave n).symm x)
    have hx : x = interleaved c i := by simpa using congrArg (weave n) hi.symm
    change f (site false (halfIndex x)) = f ((weave n).symm x)
    rw [←hi,hx,half_interleaved]
    exact (hpair c i).symm
  have hm : Monotone L := by
    intro x y hxy
    apply h.left
    exact Nat.div_le_div_right hxy
  have hL : L = q := by
    obtain ⟨θ,hθ⟩ := h.symbols
    have h' : L = q ∘ ((weave n).symm.trans θ) := by rw [he,hθ]; rfl
    rw [h'] at hm ⊢
    exact Tuple.unique_monotone hm (show Monotone (q ∘ Equiv.refl _) from hq)
  have hL' (c : Bool) (i : Fin n) : f (site false i) = q (interleaved c i) := by
    simpa [L] using congrFun hL (interleaved c i)
  refine ⟨⟨(fun i => (hL' false i).symm.trans (hL' true i)),?_⟩,?_⟩
  · intro i j hij hh
    have heq : f (site false i) = f (site false j) := (hL' false i).trans (hh.trans (hL' false j).symm)
    have hstep := h.ties (site false i) (site false j) hij heq
    rw [blocks_site,blocks_site] at hstep
    exact hstep
  · funext x
    obtain ⟨c,i,rfl⟩ := site_surj x
    rw [diagonal_site,hpair,hL' false i]

private theorem diagonal_sufficient {σ : Perm (Fin n)} {q : Twice n → ℕ}
    (hq : Monotone q) (hg : pairGood σ q) :
    ValidProfile σ q (diagonalProfile q) ∧ diagonalProfile q = diagonalProfile q ∘ switch := by
  have hm : Monotone (q ∘ interleaved false) := hq.comp fun i j hij => by
    change 2*i.val+0 ≤ 2*j.val+0
    omega
  refine ⟨⟨⟨weave n,?_⟩,?_,?_,?_⟩,?_⟩
  · funext x
    obtain ⟨c,i,rfl⟩ := site_surj x
    simp only [comp_apply,diagonal_site,weave_site]
    cases c
    · rfl
    · exact hg.1 i
  · intro i j hij
    simpa only [←site_false,comp_apply,diagonal_site] using hm hij
  · intro i j hij
    simpa only [←site_true,comp_apply,diagonal_site] using hm hij
  · intro x y hxy he
    obtain ⟨c,i,rfl⟩ := site_surj x
    obtain ⟨d,j,rfl⟩ := site_surj y
    simp only [diagonal_site] at he
    rw [blocks_site,blocks_site]
    cases c <;> cases d
    · exact hg.2 i j hxy he
    · change (σ i).val < n+(σ j).val
      omega
    · change n+i.val < j.val at hxy
      omega
    · change n+i.val < n+j.val at hxy
      change n+(σ i).val < n+(σ j).val
      exact Nat.add_lt_add_left (hg.2 i j (by exact Nat.lt_of_add_lt_add_left hxy) he) _
  · funext x
    obtain ⟨c,i,rfl⟩ := site_surj x
    simp only [comp_apply,switch_site,diagonal_site]

theorem fixed_profile_count {σ : Perm (Fin n)} {q : Twice n → ℕ} (hq : Monotone q) :
    ((profiles σ q).filter (fun f => f = f ∘ switch)).card = if pairGood σ q then 1 else 0 := by
  classical
  by_cases hg : pairGood σ q
  · rw [if_pos hg]
    have hx : (profiles σ q).filter (fun f => f = f ∘ switch) = {diagonalProfile q} := by
      ext f
      simp only [mem_filter,mem_profiles,mem_singleton]
      exact ⟨fun h => (diagonal_necessary hq h.1 h.2).2, fun he =>
        he.symm ▸ diagonal_sufficient hq hg⟩
    simp [hx]
  · rw [if_neg hg, card_eq_zero, eq_empty_iff_forall_notMem]
    intro f hf
    have h := mem_filter.mp hf
    exact hg (diagonal_necessary hq (mem_profiles.mp h.1) h.2).1

end CycleShufflePeaks

namespace CycleShufflePeaks
open Equiv Finset Necklace Function
open scoped Classical

private theorem adjacent_pair {n : ℕ} (s : Finset ℕ) (i : Fin n) :
    rows (n+n) s (interleaved false i) = rows (n+n) s (interleaved true i)
      ↔ 2*i.val+1 ∉ s := by
  change rowAt s (2*i.val+0) = rowAt s (2*i.val+1) ↔ _
  simp only [Nat.add_zero,rowAt]
  split <;> simp_all

private theorem paired_even {n : ℕ} {s : Finset ℕ} (hs : s ⊆ cuts (2*n)) :
    (∀ i, rows (n+n) s (interleaved false i) = rows (n+n) s (interleaved true i))
      ↔ s ⊆ evenCuts n := by
  simp only [adjacent_pair]
  constructor
  · intro h j hj
    refine mem_filter.mpr ⟨hs hj,?_⟩
    by_contra hh
    have hb := (mem_Ico.mp (hs hj)).2
    let i : Fin n := ⟨j/2,by omega⟩
    have hi : j = 2*i.val+1 := by dsimp [i]; omega
    exact h i (hi ▸ hj)
  · intro h i hi
    have he := (mem_filter.mp (h hi)).2
    omega

private theorem half_row_lt {m : ℕ} {s : Finset ℕ} (hs : s ⊆ evenCuts (m+1)) (i : Fin m) :
    ((rows ((m+1)+(m+1)) s) ∘ interleaved false) i.castSucc <
      ((rows ((m+1)+(m+1)) s) ∘ interleaved false) i.succ ↔ 2*(i.val+1) ∈ s := by
  have ho : 2*i.val+1 ∉ s := fun h => by
    have := (mem_filter.mp (hs h)).2; omega
  change rowAt s (2*i.val+0) < rowAt s (2*(i.val+1)+0) ↔ _
  rw [Nat.add_zero,Nat.add_zero,show 2*(i.val+1) = (2*i.val+1)+1 by omega]
  rw [rowAt,rowAt,if_neg ho]
  split <;> simp_all

private theorem half_descents {n : ℕ} (σ : Perm (Fin n)) {s : Finset ℕ} (hs : s ⊆ evenCuts n) :
    IncreasingTies (rows (n+n) s ∘ interleaved false) σ ↔ doubledDescents σ ⊆ s := by
  have hm : Monotone (rows (n+n) s ∘ interleaved false) := (sorted_rows _ _).comp
    (fun i j hij => show 2*i.val+0 ≤ 2*j.val+0 by omega)
  cases n with
  | zero =>
    exact ⟨fun _ x hx => by simp [doubledDescents,descents,cuts] at hx,
      fun _ i => Fin.elim0 i⟩
  | succ m =>
    rw [ties_succ hm]
    simp only [half_row_lt hs]
    change _ ↔ (descents σ).image (fun i => 2*i) ⊆ s
    rw [Finset.image_subset_iff]
    exact (all_descents σ (fun j => 2*j ∈ s)).symm

private theorem pairGood_iff {n : ℕ} (σ : Perm (Fin n)) {s : Finset ℕ} (hs : s ⊆ cuts (2*n)) :
    pairGood σ (rows (n+n) s) ↔ doubledDescents σ ⊆ s ∧ s ⊆ evenCuts n := by
  unfold pairGood
  rw [paired_even hs]
  constructor
  · exact fun ⟨h,h'⟩ => ⟨(half_descents σ h).mp h',h⟩
  · exact fun ⟨h',h⟩ => ⟨h,(half_descents σ h).mpr h'⟩

/-- AEGR Lemma 4.1 in the monomial basis, with both sides counting actual permutations. -/
theorem equal_cycle_descent_identity {n : ℕ} (hn : 0 < n) (σ : Perm (Fin n))
    (hσ : TransitiveCycle σ) : SourceDescentIdentity σ := by
  intro s hs
  have hp := count_two_copies hn hσ (sorted_rows (n+n) s)
  rw [fixed_profile_count (sorted_rows _ _)] at hp
  have hf (X : Finset (Perm (Twice n))) :
      X.filter (IncreasingTies (rows (n+n) s)) = X.filter (fun π => descents π ⊆ s) :=
    filter_congr (fun π _ => (descents_iff_ties s π).symm)
  rw [hf,hf] at hp
  by_cases hg : pairGood σ (rows (n+n) s)
  · rw [if_pos hg] at hp
    rw [if_pos ((pairGood_iff σ hs).mp hg)]
    omega
  · rw [if_neg hg] at hp
    rw [if_neg (fun h => hg ((pairGood_iff σ hs).mpr h))]
    omega

/-- Every prescribed interior peak set appears exactly twice as often in the ordinary
shuffle of two copies of a specified cycle as in their shuffle-by-cycle. -/
theorem equal_cycle_peak_set {n : ℕ} (hn : 0 < n) (σ : Perm (Fin n))
    (hσ : TransitiveCycle σ) (p : Finset ℕ) :
    2 * ((byCycle σ).filter (fun π => peaks (descents π) = p)).card =
        ((ordinary σ).filter (fun π => peaks (descents π) = p)).card :=
  half_count_of_source hn σ (equal_cycle_descent_identity hn σ hσ) p

end CycleShufflePeaks

end OMA.S_adin_elizalde_gessel_roichman_peaks_of_a_fixed_cycle_shuffle

theorem OMA.solution : type_of% @OMA.S_adin_elizalde_gessel_roichman_peaks_of_a_fixed_cycle_shuffle.main :=
  @OMA.S_adin_elizalde_gessel_roichman_peaks_of_a_fixed_cycle_shuffle.CycleShufflePeaks.equal_cycle_peak_set
