import OMAStatements.S_nagy_odd_period_zero_avoidance
import Mathlib

/-!
# Nagy's odd-period zero-avoidance question

Formalization by Hrishikesh Huilgolkar, with AI assistance.

Gábor V. Nagy, *Lattice path enumeration and related topics*, English thesis
summary, Conjecture 2.20, page 5 (2014).
https://doktori.bibl.u-szeged.hu/id/eprint/2254/8/tezisfuzet_eng.pdf#page=6

The two sets below consist of actual unit-step walks. Only the origin at the
end of one of the final k+1 pairs in a period is forbidden. The partition
and the equivalence of the two enumeration questions hold for all k.
-/

namespace NagyOddPeriod
open OMA.S_nagy_odd_period_zero_avoidance

open Finset
open scoped Classical

theorem partition (k n : ℕ) :
    (alive k (n+1)).card + (firstFailure k n).card =
      (alive k n).card * 4^(2*k+1) := by
  let s := (alive k n) ×ˢ (univ : Finset (Block k))
  let pred : Walk k n × Block k → Prop := fun z => safeBlock (endpoint k n z.1) z.2
  change (s.filter pred).card + (s.filter (fun z => ¬ pred z)).card = _
  rw [card_filter_add_card_filter_not]
  dsimp [s]
  rw [card_product, card_univ]
  simp [Block, Word, ←mul_pow]

def survivalTarget (k n : ℕ) := 4^(2*k*n) * n.centralBinom
def failureTarget (k n : ℕ) := 4^(2*k*(n+1)) * (2*catalan n)

theorem central_step (n : ℕ) : (n+1).centralBinom + 2*catalan n = 4*n.centralBinom := by
  apply Nat.eq_of_mul_eq_mul_left (by omega : 0<n+1)
  calc
    (n+1)*((n+1).centralBinom + 2*catalan n)
        = (n+1)*(n+1).centralBinom + 2*((n+1)*catalan n) := by ring
    _ = (n+1)*(4*n.centralBinom) := by
      rw [Nat.succ_mul_centralBinom_succ, succ_mul_catalan_eq_centralBinom]
      ring

theorem target_partition (k n : ℕ) :
    survivalTarget k (n+1) + failureTarget k n =
      survivalTarget k n * 4^(2*k+1) := by
  unfold survivalTarget failureTarget
  rw [← Nat.mul_add, central_step, Nat.mul_succ, pow_add, pow_succ]
  ring

/-- Parts (b) and (a) of Nagy's source question are equivalent at each fixed k.
The n=0 survival count is the unique empty walk. -/
theorem conjecture_parts_equivalent (k : ℕ) :
    (∀ n, (alive k n).card = survivalTarget k n) ↔
      (∀ n, (firstFailure k n).card = failureTarget k n) := by
  constructor
  · intro h n
    have hp := partition k n
    rw [h, h, ←target_partition] at hp
    omega
  · intro h n
    induction n with
    | zero =>
      change ({()} : Finset Unit).card = survivalTarget k 0
      simp [survivalTarget]
    | succ n ih =>
      have hp := partition k n
      rw [h, ih, ←target_partition] at hp
      omega


section FirstPeriod

private def sgn (a : ℤ) : ℤ := if 0 < a then 1 else if a < 0 then -1 else 0

private lemma sum_words_succ (m : ℕ) (f : Word (m+1) → ℤ) :
    ∑ w, f w = (∑ w : Word m, f (Fin.cons true w)) +
      ∑ w : Word m, f (Fin.cons false w) := by
  let e := Fin.consEquiv (fun _ : Fin (m+1) => Bool)
  rw [← e.sum_comp f, Fintype.sum_prod_type, Fintype.sum_bool]
  rfl

private def signed (m : ℕ) (a : ℤ) := ∑ w : Word m, sgn (a + ending m w)

private lemma signed_succ (m : ℕ) (a : ℤ) :
    signed (m+1) a = signed m (a+1) + signed m (a-1) := by
  unfold signed
  rw [sum_words_succ]
  simp [ending, step, sub_eq_add_neg, add_assoc]

private lemma signed_neg (m : ℕ) (a : ℤ) : signed m (-a) = -signed m a := by
  induction m generalizing a with
  | zero =>
    simp [signed, ending, Word, sgn]
    split_ifs <;> omega
  | succ m ih =>
    rw [signed_succ, signed_succ, show -a+1 = -(a-1) by ring,
        show -a-1 = -(a+1) by ring, ih, ih]
    ring

private lemma signed_zero (m : ℕ) : signed m 0 = 0 := by
  have h := signed_neg m 0
  simp only [neg_zero] at h
  omega

private noncomputable def numberOff (m : ℕ) (a : ℤ) :=
  ∑ w : Word m, if staysOff m a w then (1 : ℤ) else 0

private lemma numberOff_succ (m : ℕ) (a : ℤ) :
    numberOff (m+1) a =
      if a = 0 then 0 else numberOff m (a+1) + numberOff m (a-1) := by
  unfold numberOff
  rw [sum_words_succ]
  by_cases h : a=0 <;> simp [h, staysOff, step, sub_eq_add_neg]

private lemma signed_at_positive (m : ℕ) (a : ℤ) (h : 0 ≤ a) :
    sgn a * signed m a = signed m a := by
  rcases eq_or_lt_of_le h with h | h
  · subst a; simp [signed_zero]
  · simp [sgn,h]

private lemma signed_at_negative (m : ℕ) (a : ℤ) (h : a ≤ 0) :
    sgn a * signed m a = -signed m a := by
  rcases eq_or_lt_of_le h with h | h
  · subst a; simp [signed_zero]
  · simp [sgn,h,not_lt_of_ge h.le]

/-- The absorbed-walk count is the signed difference of unrestricted endpoints.
Both sides satisfy the same recurrence on each side of the absorbing boundary. -/
private lemma numberOff_eq (m : ℕ) (a : ℤ) : numberOff m a = sgn a * signed m a := by
  induction m generalizing a with
  | zero =>
    simp [numberOff, signed, ending, staysOff, Word, sgn]
    split_ifs <;> omega
  | succ m ih =>
    rw [numberOff_succ]
    rcases lt_trichotomy a 0 with ha | ha | ha
    · rw [if_neg (ne_of_lt ha), ih, ih, signed_at_negative m _ (by omega),
          signed_at_negative m _ (by omega), signed_at_negative _ _ ha.le, signed_succ]
      ring
    · subst a; simp [sgn]
    · rw [if_neg (ne_of_gt ha), ih, ih, signed_at_positive m _ (by omega),
          signed_at_positive m _ (by omega), signed_at_positive _ _ ha.le, signed_succ]

theorem ending_parity (m : ℕ) (w : Word m) : (ending m w - (m : ℤ)) % 2 = 0 := by
  induction m with
  | zero => simp [ending]
  | succ m ih =>
    have hw := ih (fun j => w j.succ)
    cases h : w 0 <;> simp [ending, step, h] <;> omega

def prefixHeight : (m : ℕ) → Word m → ℕ → ℤ
  | 0,_,_ => 0
  | _+1,_,0 => 0
  | m+1,w,t+1 => step (w 0) + prefixHeight m (fun j => w j.succ) t

private lemma prefix_parity (m t : ℕ) (w : Word m) (h : t ≤ m) :
    (prefixHeight m w t-(t:ℤ)) % 2 = 0 := by
  induction m generalizing t with
  | zero => have := Nat.le_zero.mp h; subst t; simp [prefixHeight]
  | succ m ih =>
    cases t with
    | zero => simp [prefixHeight]
    | succ t =>
      have hw := ih t (fun j => w j.succ) (by omega)
      cases hb : w 0 <;> simp [prefixHeight,step,hb] <;> omega

private lemma off_iff (m : ℕ) (a : ℤ) (w : Word m) :
    staysOff m a w ↔ ∀ t, t ≤ m → a+prefixHeight m w t ≠ 0 := by
  induction m generalizing a with
  | zero => simp [staysOff,prefixHeight]
  | succ m ih =>
    rw [staysOff, ih]
    constructor
    · rintro ⟨ha,hh⟩ t ht
      cases t with
      | zero => simpa [prefixHeight] using ha
      | succ t => simpa [prefixHeight,add_assoc] using hh t (by omega)
    · intro h
      constructor
      · simpa [prefixHeight] using h 0 (by omega)
      · intro t ht
        simpa [prefixHeight,add_assoc] using h (t+1) (by omega)

private lemma endpoint_even (k n : ℕ) (w : Walk k n) : endpoint k n w % 2=0 := by
  induction n with
  | zero => simp [endpoint]
  | succ n ih =>
    obtain ⟨w,b⟩ := w
    have h1 := ending_parity _ b.1
    have h2 := ending_parity _ b.2
    have h0 := ih w
    simp only [endpoint]
    omega

/-- The test used by alive agrees with testing the k+1 named pairs in the
thesis: the offsets 1,3,…,2k+1 after the odd midpoint are precisely the
global times 2k+2,2k+4,…,4k+2 within this period. -/
theorem exact_forbidden_sites (k n : ℕ) (w : Walk k n) (b : Block k) :
    safeBlock (endpoint k n w) b ↔ ∀ l : Fin (k+1),
      endpoint k n w + ending (2*k+1) b.1 + prefixHeight (2*k+1) b.2 (2*l.val+1) ≠ 0 := by
  rw [safeBlock, off_iff]
  constructor
  · intro h l
    exact h _ (by omega)
  · intro h t ht
    by_cases he : t%2=0
    · have h0 := endpoint_even k n w
      have h1 := ending_parity (2*k+1) b.1
      have h2 := prefix_parity (2*k+1) t b.2 ht
      push_cast at h1
      omega
    · have ht' : 2*(t/2)+1=t := by omega
      simpa only [ht'] using h ⟨t/2, by omega⟩

private lemma sign_exchange (x y : ℤ) (_hx : x ≠ 0) (hy : y ≠ 0) :
    sgn x * sgn (x+y) + sgn y * sgn (y+x) = 1 + sgn x * sgn y := by
  rw [add_comm y x]
  unfold sgn
  split_ifs <;> omega

private lemma double_sum (k : ℕ) :
    let m := 2*k+1
    2 * (∑ u : Word m, numberOff m (ending m u)) = (4:ℤ)^m := by
  let m := 2*k+1
  change 2 * (∑ u : Word m, numberOff m (ending m u)) = (4:ℤ)^m
  let F (u v : Word m) := sgn (ending m u) * sgn (ending m u + ending m v)
  have nonzero (w : Word m) : ending m w ≠ 0 := by
    have := ending_parity m w
    dsimp [m] at *
    omega
  have vanish : (∑ u : Word m, sgn (ending m u)) = 0 := by
    simpa [signed] using signed_zero m
  have count : (∑ u : Word m, numberOff m (ending m u)) =
      ∑ u : Word m, ∑ v : Word m, F u v := by
    simp [numberOff_eq, signed, F, Finset.mul_sum]
  rw [count, two_mul]
  conv_lhs => rhs; rw [Finset.sum_comm]
  rw [←Finset.sum_add_distrib]
  simp_rw [←Finset.sum_add_distrib, F, sign_exchange _ _ (nonzero _) (nonzero _)]
  simp [Finset.sum_add_distrib, ←Finset.mul_sum, vanish, Word, ←mul_pow]

private lemma card_one (k : ℕ) : ((alive k 1).card : ℤ) =
    ∑ u : Word (2*k+1), numberOff (2*k+1) (ending (2*k+1) u) := by
  let s := ({()} : Finset Unit) ×ˢ (univ : Finset (Block k))
  let pred : Unit × Block k → Prop := fun w => safeBlock 0 w.2
  change ((s.filter pred).card : ℤ) = _
  rw [Finset.natCast_card_filter]
  dsimp [s]
  rw [Finset.sum_product]
  simp only [sum_singleton]
  rw [Fintype.sum_prod_type]
  simp only [safeBlock, zero_add, numberOff]

/-- For every odd observation period the exact first-period survival and
first-failure counts are both half the unrestricted count. -/
theorem original_one_period (k : ℕ) :
    (alive k 1).card = survivalTarget k 1 ∧
    (firstFailure k 0).card = failureTarget k 0 := by
  have h := double_sum k
  change 2 * (∑ u : Word (2*k+1), numberOff (2*k+1) (ending (2*k+1) u)) =
    (4:ℤ)^(2*k+1) at h
  rw [←card_one, pow_succ] at h
  have s : (alive k 1).card = survivalTarget k 1 := by
    change (alive k 1).card = 4^(2*k*1)*2
    rw [Nat.mul_one]
    exact_mod_cast (show ((alive k 1).card : ℤ) = (4:ℤ)^(2*k)*2 by omega)
  refine ⟨s, ?_⟩
  have hp := partition k 0
  rw [s] at hp
  have h0 : (alive k 0).card = survivalTarget k 0 := by
    change ({()} : Finset Unit).card = survivalTarget k 0
    simp [survivalTarget]
  rw [h0, ←target_partition] at hp
  exact Nat.add_left_cancel hp


end FirstPeriod

section SuccessivePeriods

def freeKernel (m : ℕ) (f : ℤ → ℤ) (a : ℤ) : ℤ :=
  ∑ w : Word m, f (a + ending m w)

noncomputable def killedKernel (m : ℕ) (f : ℤ → ℤ) (a : ℤ) : ℤ :=
  ∑ w : Word m, if staysOff m a w then f (a + ending m w) else 0

private lemma free_succ (m : ℕ) (f : ℤ → ℤ) (a : ℤ) :
    freeKernel (m+1) f a = freeKernel m f (a+1) + freeKernel m f (a-1) := by
  unfold freeKernel
  rw [sum_words_succ]
  simp [ending, step, sub_eq_add_neg, add_assoc]

private lemma killed_succ (m : ℕ) (f : ℤ → ℤ) (a : ℤ) :
    killedKernel (m+1) f a =
      if a=0 then 0 else killedKernel m f (a+1) + killedKernel m f (a-1) := by
  unfold killedKernel
  rw [sum_words_succ]
  by_cases h : a=0 <;> simp [h, ending, staysOff, step, sub_eq_add_neg, add_assoc]

private lemma free_even (m : ℕ) (f : ℤ → ℤ) (hf : ∀ a, f (-a) = f a) (a : ℤ) :
    freeKernel m f (-a) = freeKernel m f a := by
  induction m generalizing a with
  | zero => simp [freeKernel, ending, Word, hf]
  | succ m ih =>
    rw [free_succ, free_succ, show -a+1 = -(a-1) by ring,
        show -a-1 = -(a+1) by ring, ih, ih, add_comm]

private lemma free_odd (m : ℕ) (f : ℤ → ℤ) (hf : ∀ a, f (-a) = -f a) (a : ℤ) :
    freeKernel m f (-a) = -freeKernel m f a := by
  induction m generalizing a with
  | zero => simp [freeKernel, ending, Word, hf]
  | succ m ih =>
    rw [free_succ, free_succ, show -a+1 = -(a-1) by ring,
        show -a-1 = -(a+1) by ring, ih, ih]
    ring

private lemma sgn_neg (a : ℤ) : sgn (-a) = -sgn a := by
  unfold sgn
  split_ifs <;> omega

/-- The reflection principle for an arbitrary even continuation payoff. -/
theorem reflection_kernel (m : ℕ) (f : ℤ → ℤ) (hf : ∀ a, f (-a) = f a) (a : ℤ) :
    killedKernel m f a = sgn a * freeKernel m (fun x => sgn x * f x) a := by
  let g (x : ℤ) := sgn x * f x
  have oddg (x : ℤ) : g (-x) = -g x := by simp [g, sgn_neg, hf]
  have hz (j : ℕ) : freeKernel j g 0 = 0 := by
    have h := free_odd j g oddg 0
    simp only [neg_zero] at h
    omega
  have pos (j : ℕ) (x : ℤ) (hx : 0 ≤ x) :
      sgn x * freeKernel j g x = freeKernel j g x := by
    rcases eq_or_lt_of_le hx with h | h
    · subst x; simp [hz]
    · simp [sgn,h]
  have neg (j : ℕ) (x : ℤ) (hx : x ≤ 0) :
      sgn x * freeKernel j g x = -freeKernel j g x := by
    rcases eq_or_lt_of_le hx with h | h
    · subst x; simp [hz]
    · simp [sgn,h,not_lt_of_ge h.le]
  change killedKernel m f a = sgn a * freeKernel m g a
  induction m generalizing a with
  | zero =>
    simp [killedKernel, freeKernel, ending, staysOff, g, sgn, Word]
    split_ifs <;> omega
  | succ m ih =>
    rw [killed_succ]
    rcases lt_trichotomy a 0 with ha | ha | ha
    · rw [if_neg (ne_of_lt ha), ih, ih, neg m _ (by omega),
          neg m _ (by omega), neg _ _ ha.le, free_succ]
      ring
    · subst a; simp [sgn]
    · rw [if_neg (ne_of_gt ha), ih, ih, pos m _ (by omega),
          pos m _ (by omega), pos _ _ ha.le, free_succ]

def signMoment (m : ℕ) (f : ℤ → ℤ) (a : ℤ) : ℤ :=
  freeKernel m (fun x => sgn x * freeKernel m (fun y => sgn y * f y) x) a

private lemma signMoment_even (m : ℕ) (f : ℤ → ℤ) (hf : ∀ a, f (-a) = f a) (a : ℤ) :
    signMoment m f (-a) = signMoment m f a := by
  apply free_even
  intro x
  rw [sgn_neg, free_odd]
  · ring
  · intro y; simp [sgn_neg, hf]

noncomputable def weighted (k n : ℕ) (f : ℤ → ℤ) :=
  ∑ w ∈ alive k n, f (endpoint k n w)

private lemma weighted_succ (k n : ℕ) (f : ℤ → ℤ) :
    weighted k (n+1) f = weighted k n (freeKernel (2*k+1) (killedKernel (2*k+1) f)) := by
  let p := 2*k+1
  change (∑ w ∈ (((alive k n) ×ˢ (univ : Finset (Block k))).filter
    (fun z => safeBlock (endpoint k n z.1) z.2)),
    f (endpoint k n w.1 + ending p w.2.1 + ending p w.2.2)) = _
  rw [sum_filter, sum_product]
  unfold weighted
  apply sum_congr rfl
  intro w _
  rw [Fintype.sum_prod_type]
  rfl

/-- Summing the product of the signs at every half-period checkpoint over
all unrestricted walks gives the exact cardinality of Nagy's surviving set.
Each application of signMoment supplies the next two checkpoints. -/
theorem survival_eq_signed_moment (k n : ℕ) :
    ((alive k n).card : ℤ) = ((signMoment (2*k+1))^[n] (fun _ => 1)) 0 := by
  have aux (j : ℕ) (f : ℤ → ℤ) (hf : ∀ a, f (-a) = f a) :
      weighted k j f = ((signMoment (2*k+1))^[j] f) 0 := by
    induction j generalizing f with
    | zero =>
      change (∑ _w ∈ ({()} : Finset Unit), f 0) = f 0
      simp
    | succ j ih =>
      rw [weighted_succ, Function.iterate_succ_apply]
      have hk : killedKernel (2*k+1) f =
          fun a => sgn a * freeKernel (2*k+1) (fun y => sgn y * f y) a :=
        funext (reflection_kernel _ f hf)
      rw [hk]
      exact ih _ (signMoment_even _ f hf)
  simpa [weighted] using aux n (fun _ => 1) (fun _ => rfl)


end SuccessivePeriods

section EndpointSeries

abbrev Spatial := Polynomial ℤ
abbrev Series := PowerSeries Spatial

private def cone (m : ℕ) (s : ℤ) (n j : ℕ) : Prop :=
  0 < s * (2 * (j : ℤ) - (m : ℤ) * n) ∨ n=0 ∧ j=0

private def supported (m : ℕ) (s : ℤ) (F : Series) : Prop :=
  ∀ n j, ((PowerSeries.coeff n F).coeff j) ≠ 0 → cone m s n j

private lemma cone_add {m : ℕ} {s : ℤ} {a b i j : ℕ}
    (h : cone m s a i) (h' : cone m s b j) : cone m s (a+b) (i+j) := by
  rcases h with h | ⟨rfl,rfl⟩
  · rcases h' with h' | ⟨rfl,rfl⟩
    · left; push_cast; nlinarith
    · simpa [cone] using (Or.inl h : cone m s a i)
  · simpa using h'

private lemma supported_mul {m : ℕ} {s : ℤ} {A B : Series}
    (hA : supported m s A) (hB : supported m s B) : supported m s (A*B) := by
  intro n j h
  rw [PowerSeries.coeff_mul, Polynomial.finsetSum_coeff] at h
  obtain ⟨⟨a,b⟩, hab, h⟩ := exists_ne_zero_of_sum_ne_zero h
  have hab' : a+b=n := by simpa using hab
  rw [Polynomial.coeff_mul] at h
  obtain ⟨⟨i,l⟩, hil, h⟩ := exists_ne_zero_of_sum_ne_zero h
  have hil' : i+l=j := by simpa using hil
  rw [←hab', ←hil']
  exact cone_add (hA _ _ (left_ne_zero_of_mul h)) (hB _ _ (right_ne_zero_of_mul h))

private lemma supported_flip {m : ℕ} {s : ℤ} {F : Series} (h : supported m s F) :
    supported m s (PowerSeries.rescale (-1 : Spatial) F) := by
  intro n j hn
  apply h n j
  contrapose! hn
  rw [PowerSeries.coeff_rescale]
  rcases Nat.even_or_odd n with he | ho
  · simp [he.neg_one_pow, hn]
  · simp [ho.neg_one_pow, hn]

private lemma disjoint_cones (m : ℕ) (F : Series) (hPos : supported m 1 F)
    (hNeg : supported m (-1) F) (h₀ : PowerSeries.coeff 0 F = 1) : F=1 := by
  ext n j
  by_cases hn : n=0
  · subst n; simp [h₀]
  · have hz : (PowerSeries.coeff n F).coeff j = 0 := by
      by_contra h
      have hp := hPos n j h
      have hm := hNeg n j h
      simp [cone,hn] at hp hm
      omega
    simp [PowerSeries.coeff_one,hn,hz]

/-- The two one-sided endpoint series have an identical time-reflected product.
The only spatial coefficient supported on both sides at positive time is zero.
This is the algebraic step of the odd-increment fluctuation identity. -/
theorem signed_series_factorization (m : ℕ) (F : Series) (K : Spatial)
    (h0 : PowerSeries.coeff 0 F = 1)
    (pos : supported m 1 ((1 + PowerSeries.C K * PowerSeries.X) * F))
    (neg : supported m (-1) ((1 - PowerSeries.C K * PowerSeries.X) * F)) :
    (1 - (PowerSeries.C K * PowerSeries.X)^2) * F * PowerSeries.rescale (-1) F = 1 := by
  let u : Series := PowerSeries.C K * PowerSeries.X
  let bar := PowerSeries.rescale (-1 : Spatial)
  have bc : bar (PowerSeries.C K) = PowerSeries.C K := by
    apply PowerSeries.ext
    intro n
    by_cases h : n=0 <;> simp [bar,PowerSeries.coeff_C,h]
  have b : bar u = -u := by
    dsimp only [u]
    rw [map_mul,bc]
    simp [bar]
  have hp : ((1+u)*F) * bar ((1+u)*F) = (1-u^2)*F*bar F := by
    rw [map_mul, map_add, map_one, b]
    ring
  have hm : ((1-u)*F) * bar ((1-u)*F) = (1-u^2)*F*bar F := by
    rw [map_mul, map_sub, map_one, b]
    ring
  apply disjoint_cones m
  · rw [← hp]; exact supported_mul pos (supported_flip pos)
  · rw [← hm]; exact supported_mul neg (supported_flip neg)
  · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    have hc : PowerSeries.constantCoeff F = 1 := by
      rwa [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    have hf : PowerSeries.constantCoeff (bar F) = 1 := by
      rw [←PowerSeries.coeff_zero_eq_constantCoeff_apply]
      simp only [bar, PowerSeries.coeff_rescale, pow_zero, one_mul]
      exact h0
    simpa [hc] using hf

end EndpointSeries

section EndpointWeights

private def ups : (m : ℕ) → Word m → ℕ
  | 0, _ => 0
  | m+1,w => (if w 0 then 1 else 0) + ups m (fun j => w j.succ)

private lemma ending_ups (m : ℕ) (w : Word m) : ending m w = 2*(ups m w : ℤ)-m := by
  induction m with
  | zero => simp [ending, ups]
  | succ m ih =>
    cases h : w 0 <;> simp [ending,ups,step,h,ih] <;> omega

private def flipWord {m : ℕ} (w : Word m) : Word m := fun i => !(w i)

private lemma ending_flip (m : ℕ) (w : Word m) : ending m (flipWord w) = -ending m w := by
  induction m with
  | zero => simp [ending]
  | succ m ih =>
    change step (!(w 0)) + ending m (flipWord (fun j => w j.succ)) =
      -(step (w 0) + ending m (fun j => w j.succ))
    rw [ih]
    cases w 0 <;> simp [step] <;> ring

abbrev Deck (m n : ℕ) := Fin n → Word m

private def topUps (m : ℕ) : (n : ℕ) → Deck m n → ℕ
  | 0,_ => 0
  | n+1,w => ups m (w 0) + topUps m n (fun j => w j.succ)

private def height (m : ℕ) : (n : ℕ) → Deck m n → ℤ
  | 0,_ => 0
  | n+1,w => ending m (w 0) + height m n (fun j => w j.succ)

/-- The first coordinate is the most recent checkpoint. The tail holds all
previous checkpoints in that same order. -/
private def weight (m : ℕ) : (n : ℕ) → Deck m n → ℤ
  | 0,_ => 1
  | n+1,w => sgn (height m (n+1) w) * weight m n (fun j => w j.succ)

private lemma height_ups (m n : ℕ) (w : Deck m n) :
    height m n w = 2*(topUps m n w : ℤ) - (m:ℤ)*n := by
  induction n with
  | zero => simp [height,topUps]
  | succ n ih =>
    rw [height, topUps, ending_ups, ih]
    push_cast
    ring

private def flipDeck (m n : ℕ) : Equiv.Perm (Deck m n) where
  toFun w i := flipWord (w i)
  invFun w i := flipWord (w i)
  left_inv w := by funext i j; simp [flipWord]
  right_inv w := by funext i j; simp [flipWord]

private lemma height_flip (m n : ℕ) (w : Deck m n) :
    height m n (flipDeck m n w) = -height m n w := by
  induction n with
  | zero => simp [height]
  | succ n ih =>
    change ending m (flipWord (w 0)) + height m n (flipDeck m n (fun j => w j.succ)) =
      -(ending m (w 0) + height m n (fun j => w j.succ))
    rw [ending_flip, ih]
    ring

private lemma weight_flip (m n : ℕ) (w : Deck m n) :
    weight m n (flipDeck m n w) = (-1)^n * weight m n w := by
  induction n with
  | zero => simp [weight]
  | succ n ih =>
    change sgn (height m (n+1) (flipDeck m (n+1) w)) *
      weight m n (flipDeck m n (fun j => w j.succ)) = _
    rw [height_flip, sgn_neg, ih, weight, pow_succ]
    ring

private lemma sum_decks_succ {R : Type*} [AddCommMonoid R] (m n : ℕ)
    (f : Deck m (n+1) → R) : ∑ w, f w =
      ∑ u : Word m, ∑ v : Deck m n, f (Fin.cons u v) := by
  let e := Fin.consEquiv (fun _ : Fin (n+1) => Word m)
  rw [←e.sum_comp f, Fintype.sum_prod_type]
  rfl

private noncomputable def jumps (m : ℕ) : Spatial :=
  ∑ w : Word m, Polynomial.monomial (ups m w) 1

private noncomputable def signedPoly (m n : ℕ) : Spatial :=
  ∑ w : Deck m n, Polynomial.monomial (topUps m n w) (weight m n w)

private lemma before (m n : ℕ) : jumps m * signedPoly m n =
    ∑ w : Deck m (n+1), Polynomial.monomial (topUps m (n+1) w)
      (weight m n (fun j => w j.succ)) := by
  rw [sum_decks_succ]
  simp [jumps, signedPoly, Finset.sum_mul, Finset.mul_sum, topUps,
        Polynomial.monomial_mul_monomial]
  rw [sum_comm]

private lemma update_poly (m n j : ℕ) :
    (signedPoly m (n+1)).coeff j =
      sgn (2*(j:ℤ)-(m:ℤ)*(n+1)) * (jumps m * signedPoly m n).coeff j := by
  rw [before]
  unfold signedPoly
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.mul_sum]
  apply sum_congr rfl
  intro w _
  by_cases h : topUps m (n+1) w = j
  · simp [h, weight, height_ups]
  · simp [h]

private lemma zero_incoming (k n j : ℕ) (h : 2*j=(2*k+1)*(n+1)) :
    (jumps (2*k+1) * signedPoly (2*k+1) n).coeff j = 0 := by
  let m := 2*k+1
  have hc : (m:ℤ)*(n+1) = 2*j := by exact_mod_cast h.symm
  have odd : Odd n := by
    rcases Nat.even_or_odd n with ⟨a,ha⟩ | ho
    · exfalso
      have : 2*j = 2*((2*k+1)*a+k)+1 := by rw [h,ha]; ring
      omega
    · exact ho
  let v : Deck m (n+1) → ℤ := fun w =>
    if height m (n+1) w = 0 then weight m n (fun j => w j.succ) else 0
  have hsum : (jumps m * signedPoly m n).coeff j = ∑ w, v w := by
    rw [before, Polynomial.finsetSum_coeff]
    apply sum_congr rfl
    intro w _
    have he : height m (n+1) w = 0 ↔ topUps m (n+1) w = j := by
      rw [height_ups]
      change 2 * (topUps m (n+1) w : ℤ) - (m:ℤ)*(n+1) = 0 ↔ _
      rw [hc]; omega
    by_cases hx : height m (n+1) w=0
    · simp [v, hx, he.mp hx]
    · simp [v, hx, mt he.mpr hx, Polynomial.coeff_monomial]
  have hflip (w : Deck m (n+1)) : v (flipDeck m (n+1) w) = -v w := by
    change (if height m (n+1) (flipDeck m (n+1) w) = 0 then
      weight m n (flipDeck m n (fun j => w j.succ)) else 0) = _
    rw [height_flip, weight_flip, odd.neg_one_pow]
    by_cases hz : height m (n+1) w=0 <;> simp [v,hz]
  have hh := Equiv.sum_comp (flipDeck m (n+1)) v
  simp_rw [hflip, Finset.sum_neg_distrib] at hh
  change (jumps m * signedPoly m n).coeff j = 0
  omega

end EndpointWeights

section Evaluation

private noncomputable def endpointSeries (m : ℕ) : Series := PowerSeries.mk (signedPoly m)
private noncomputable def jumpSeries (m : ℕ) : Series :=
  PowerSeries.C (jumps m) * PowerSeries.X

private lemma signedPoly_zero (m : ℕ) : signedPoly m 0 = 1 := by
  simp [signedPoly, weight, topUps, Deck]

private lemma incoming_succ (m n : ℕ) :
    PowerSeries.coeff (n+1) (jumpSeries m * endpointSeries m) = jumps m * signedPoly m n := by
  unfold jumpSeries endpointSeries
  rw [mul_assoc, PowerSeries.coeff_C_mul]
  simp

private lemma incoming_zero (m : ℕ) :
    PowerSeries.coeff 0 (jumpSeries m * endpointSeries m) = 0 := by
  simp [PowerSeries.coeff_zero_eq_constantCoeff_apply,jumpSeries]

private lemma signed_left (x y : ℤ) (hz : x=0 → y=0) (h : sgn x*y+y ≠ 0) : 0<x := by
  by_contra! hn
  rcases eq_or_lt_of_le hn with h0 | hneg
  · simp [hz h0] at h
  · simp [sgn,not_lt_of_ge hn,hneg] at h

private lemma signed_right (x y : ℤ) (hz : x=0 → y=0) (h : sgn x*y-y ≠ 0) : x<0 := by
  by_contra! hn
  rcases eq_or_lt_of_le hn with h0 | hpos
  · simp [hz h0.symm] at h
  · simp [sgn,hpos] at h

private lemma cones_for_walk (k : ℕ) :
    supported (2*k+1) 1 ((1+jumpSeries (2*k+1))*endpointSeries (2*k+1)) ∧
    supported (2*k+1) (-1) ((1-jumpSeries (2*k+1))*endpointSeries (2*k+1)) := by
  let m := 2*k+1
  have equalcase (n j : ℕ) (h : (2:ℤ)*j-(m:ℤ)*(n+1)=0) :
      (jumps m * signedPoly m n).coeff j = 0 := by
    apply zero_incoming
    exact_mod_cast (show (2:ℤ)*j=(m:ℤ)*(n+1) by omega)
  constructor <;> intro n j h <;> cases n with
  | zero =>
    right
    refine ⟨rfl, ?_⟩
    by_contra hh
    first
    | rw [add_mul,one_mul,map_add,incoming_zero,add_zero] at h
    | rw [sub_mul,one_mul,map_sub,incoming_zero,sub_zero] at h
    simp [endpointSeries,signedPoly_zero,Polynomial.coeff_one,hh] at h
  | succ n =>
    first
    | rw [add_mul,one_mul,map_add,incoming_succ,Polynomial.coeff_add] at h
    | rw [sub_mul,one_mul,map_sub,incoming_succ,Polynomial.coeff_sub] at h
    simp only [endpointSeries,PowerSeries.coeff_mk,update_poly] at h
    left
    change 0 < _ * (2 * (j:ℤ) - (m:ℤ) * (n+1))
    first
    | simpa only [one_mul] using signed_left _ _ (equalcase n j) h
    | simpa only [neg_one_mul,neg_pos] using signed_right _ _ (equalcase n j) h

private noncomputable def moments (m : ℕ) : PowerSeries ℤ :=
  PowerSeries.map (Polynomial.evalRingHom (1:ℤ)) (endpointSeries m)

private lemma moment_coeff (m n : ℕ) :
    PowerSeries.coeff n (moments m) = ∑ w : Deck m n, weight m n w := by
  simp [moments,endpointSeries,signedPoly, Polynomial.eval_monomial,
    Polynomial.coe_evalRingHom]

private lemma moment_odd (m n : ℕ) (ho : Odd n) : PowerSeries.coeff n (moments m) = 0 := by
  rw [moment_coeff]
  have h := Equiv.sum_comp (flipDeck m n) (weight m n)
  simp_rw [weight_flip, ho.neg_one_pow, neg_one_mul, Finset.sum_neg_distrib] at h
  omega

private lemma flip_moments (m : ℕ) :
    PowerSeries.rescale (-1:ℤ) (moments m) = moments m := by
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_rescale]
  rcases Nat.even_or_odd n with he | ho
  · simp [he.neg_one_pow]
  · simp [moment_odd _ _ ho]

private lemma eval_jumps (m : ℕ) : (jumps m).eval 1 = (2:ℤ)^m := by
  simp [jumps,Polynomial.eval_finsetSum,Polynomial.eval_monomial,Word]

/-- The ordinary series of all checkpoint sign moments is the reciprocal
square root of 1 minus the square of the time variable scaled by the number
of half-period walks. -/
theorem odd_moment_square (k : ℕ) :
    (1 - (PowerSeries.C ((2:ℤ)^(2*k+1)) * PowerSeries.X)^2) *
      (moments (2*k+1))^2 = 1 := by
  let m := 2*k+1
  obtain ⟨hp,hn⟩ := cones_for_walk k
  have hf := signed_series_factorization m (endpointSeries m) (jumps m)
    (by simp [endpointSeries,signedPoly_zero]) hp hn
  let ev := Polynomial.evalRingHom (1:ℤ)
  have h := congrArg (PowerSeries.map ev) hf
  have hb : PowerSeries.map ev (PowerSeries.rescale (-1) (endpointSeries m)) =
      moments m := by
    rw [←PowerSeries.rescale_map]
    simpa [ev, moments] using flip_moments m
  simp only [map_mul,map_sub,map_one,map_pow, PowerSeries.map_X,PowerSeries.map_C,hb] at h
  change (1 - (PowerSeries.C ((2:ℤ)^m) * PowerSeries.X)^2) * (moments m)^2 = 1
  simpa [ev,Polynomial.coe_evalRingHom,eval_jumps,moments,pow_two,mul_assoc] using h


end Evaluation

section FinalCount

private def transform (m : ℕ) (f : ℤ → ℤ) (a : ℤ) : ℤ :=
  freeKernel m (fun z => sgn z * f z) a

private lemma all_checkpoints (m n : ℕ) (f : ℤ → ℤ) :
    (∑ w : Deck m n, weight m n w * f (height m n w)) = ((transform m)^[n] f) 0 := by
  induction n generalizing f with
  | zero => simp [Deck,weight,height]
  | succ n ih =>
    rw [Function.iterate_succ_apply, ←ih, sum_decks_succ, Finset.sum_comm]
    apply sum_congr rfl
    intro v _
    simp [transform, freeKernel, Finset.mul_sum, height, weight, mul_left_comm, add_comm,
      mul_assoc]

private lemma survival_coefficient (k n : ℕ) :
    ((alive k n).card : ℤ) = PowerSeries.coeff (2*n) (moments (2*k+1)) := by
  rw [survival_eq_signed_moment, moment_coeff]
  have h := all_checkpoints (2*k+1) (2*n) (fun _ => 1)
  simp only [mul_one, Function.iterate_mul] at h
  exact h.symm

private lemma euler_coeff (F : PowerSeries ℤ) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.X * PowerSeries.derivative ℤ F) =
      (n:ℤ) * PowerSeries.coeff n F := by
  cases n with
  | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  | succ n => rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]; push_cast; ring

private lemma central_recurrence (F : PowerSeries ℤ) (a : ℤ)
    (hf : (1 - (PowerSeries.C a * PowerSeries.X)^2) * F^2 = 1) (n : ℕ) :
    ((n:ℤ)+2)*PowerSeries.coeff (n+2) F =
      a^2*((n:ℤ)+1)*PowerSeries.coeff n F := by
  let A : PowerSeries ℤ := PowerSeries.C a
  let X : PowerSeries ℤ := PowerSeries.X
  let D := PowerSeries.derivative ℤ
  have d0 : F ≠ 0 := by intro eq; simp [eq] at hf
  have h := congrArg D hf
  simp only [D, pow_two, map_sub, Derivation.leibniz, smul_eq_mul,
    PowerSeries.derivative_C,PowerSeries.derivative_X,PowerSeries.derivative_one,
    mul_one, mul_zero, add_zero, zero_sub] at h
  have e : (1 - (A*X)^2) * D F = A^2 * X * F := by
    have ht : (2:PowerSeries ℤ) ≠ 0 := by
      intro eq
      rw [← one_add_one_eq_two] at eq
      have h2 := congrArg (PowerSeries.constantCoeff (R := ℤ)) eq
      simp only [map_add, map_one, map_zero] at h2
      omega
    apply (mul_left_cancel₀ (mul_ne_zero ht d0))
    change (2*F)*((1-(PowerSeries.C a*PowerSeries.X)^2)*PowerSeries.derivative ℤ F) =
      (2*F)*((PowerSeries.C a)^2*PowerSeries.X*F)
    linear_combination h
  let E := X * D F
  have l : E = PowerSeries.C (a^2) * (X^2*(E+F)) := by
    dsimp only [E]
    rw [map_pow]
    change X * D F = A^2 * (X^2*(X*D F+F))
    linear_combination X * e
  have c := congrArg (PowerSeries.coeff (n+2)) l
  change PowerSeries.coeff (n+2) (PowerSeries.X * PowerSeries.derivative ℤ F) =
    PowerSeries.coeff (n+2) (PowerSeries.C (a^2) * (PowerSeries.X^2*(E+F))) at c
  rw [euler_coeff, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul, map_add] at c
  change _ = a^2*(PowerSeries.coeff n (PowerSeries.X*PowerSeries.derivative ℤ F) +
      PowerSeries.coeff n F) at c
  rw [euler_coeff] at c
  push_cast at c
  linear_combination c

private lemma survival_target_recurrence (k n : ℕ) :
    ((2*n:ℕ)+2 : ℤ)*(survivalTarget k (n+1) : ℕ) =
      ((2:ℤ)^(2*k+1))^2*((2*n:ℕ)+1 : ℤ)*(survivalTarget k n : ℕ) := by
  have h := Nat.succ_mul_centralBinom_succ n
  have hz : ((n:ℤ)+1)*(n+1).centralBinom =
      2*(2*(n:ℤ)+1)*n.centralBinom := by exact_mod_cast h
  have hp : ((2:ℤ)^(2*k+1))^2 = 4*4^(2*k) := by
    calc
      _ = ((2:ℤ)^2)^(2*k+1) := by rw [←pow_mul,←pow_mul,Nat.mul_comm (2*k+1)]
      _ = _ := by norm_num [pow_succ]; ring
  rw [hp]
  simp only [survivalTarget, Nat.mul_succ, pow_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  linear_combination 2*(4:ℤ)^(2*k*n)*(4:ℤ)^(2*k) * hz

/-- Both enumerations from Nagy's thesis, on finite sets of actual walks:
(b) survival after n periods and (a) first failure in period n+1. -/
theorem nagy_conjecture_2_20 (k : ℕ) :
    (∀ n, (alive k n).card = survivalTarget k n) ∧
    (∀ n, (firstFailure k n).card = failureTarget k n) := by
  have surv (n : ℕ) : (alive k n).card = survivalTarget k n := by
    induction n with
    | zero =>
      change ({()} : Finset Unit).card = survivalTarget k 0
      simp [survivalTarget]
    | succ n ih =>
      have h := central_recurrence _ _ (odd_moment_square k) (2*n)
      rw [show 2*n+2=2*(n+1) by omega, ←survival_coefficient, ←survival_coefficient, ih] at h
      have ht := survival_target_recurrence k n
      have hc := h.trans ht.symm
      have nz : ((2*n:ℕ):ℤ)+2 ≠ 0 := by positivity
      exact_mod_cast mul_left_cancel₀ nz hc
  exact ⟨surv, (conjecture_parts_equivalent k).mp surv⟩


/-- The middle cardinalities in the original displayed equations. The initial
part is an ordinary walk avoiding zero, or first returning in its final pair.
The remaining 4kn unit steps are completely free. -/
theorem source_displayed_equalities (k n : ℕ) :
    let a := ((firstFailure 0 n) ×ˢ (univ : Finset (FreeTail k (n+1)))).card
    let b := ((alive 0 n) ×ˢ (univ : Finset (FreeTail k n))).card
    ((firstFailure k n).card = a ∧ a = 4^(2*k*(n+1))*(2*catalan n)) ∧
    ((alive k n).card = b ∧ b = 4^(2*k*n)*n.centralBinom) := by
  simp only [card_product,card_univ,Fintype.card_prod,Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, ←mul_pow, (nagy_conjecture_2_20 _).1, (nagy_conjecture_2_20 _).2,
    survivalTarget, failureTarget]
  simp [mul_comm]


end FinalCount

end NagyOddPeriod

theorem OMA.solution : type_of% @OMA.S_nagy_odd_period_zero_avoidance.main := by
  exact NagyOddPeriod.source_displayed_equalities
