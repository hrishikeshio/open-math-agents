import OMAStatements.S_bevan_cheon_kitaev_separated_rises_growth_rate
import Mathlib

/-!
# Conjecture 13 on permutations avoiding 12–34

Author: Hrishikesh Huilgolkar. Source: David Bevan, Gi-Sang Cheon and Sergey Kitaev,
European Journal of Combinatorics 126 (2025), article 104117, Conjecture 13.
https://doi.org/10.1016/j.ejc.2024.104117

This standalone file proves the limit for the actual permutation cardinalities.
The source paper's rank production, the continuous-uniform sampling model,
and the one-step integral comparisons are verified below. Conjecture 14 asks
for a finer equivalent and is not asserted here.
-/

/-!
# Two separated rises in an actual permutation

Hrishikesh Huilgolkar. The pattern, lowest-ascent-top statistic, and rank-production
rule are due to David Bevan, Gi-Sang Cheon and Sergey Kitaev, Section 3 of
https://doi.org/10.1016/j.ejc.2024.104117 . Ranks here start at zero.
-/

namespace SeparatedRises

open Finset

/-- In backwards reading order, a smaller earlier adjacent rise. -/
def low (b : ℕ) : List ℕ → Prop
  | x :: y :: w => (y < x ∧ x < b) ∨ low b (y :: w)
  | _ => False

/-- A later adjacent rise, with a strictly smaller earlier adjacent rise
in its *disjoint* suffix of the backwards word. -/
def bad : List ℕ → Prop
  | x :: y :: w => (y < x ∧ low y w) ∨ bad (y :: w)
  | _ => False

def backwards {n : ℕ} (p : Equiv.Perm (Fin n)) : List ℕ :=
  (List.ofFn (fun i => (p i).val)).reverse

def Avoids {n : ℕ} (p : Equiv.Perm (Fin n)) : Prop := ¬bad (backwards p)

noncomputable def count (n : ℕ) : ℕ := Nat.card {p : Equiv.Perm (Fin n) // Avoids p}

/-- The smallest top of an earlier rise, with a sentinel for no rise. -/
def top (d : ℕ) : List ℕ → ℕ
  | x :: y :: w => if y < x then min x (top d (y :: w)) else top d (y :: w)
  | _ => d

private theorem low_iff (d b : ℕ) (hb : b ≤ d) (w : List ℕ) :
    low b w ↔ top d w < b := by
  induction w using List.twoStepInduction with
  | nil => simp [low, top, Nat.not_lt_of_ge hb]
  | singleton => simp [low, top, Nat.not_lt_of_ge hb]
  | cons_cons x y w _ ih =>
    by_cases h : y < x <;> simp [low,top,h,ih]

private theorem low_self (y : ℕ) (w : List ℕ) : low y (y :: w) ↔ low y w := by
  cases w <;> simp [low]

def liftRank (j x : ℕ) := if x < j then x else x+1

private theorem lift_strict (j : ℕ) : StrictMono (liftRank j) := by
  intro a b ab
  dsimp [liftRank]
  split <;> split <;> omega

private theorem lift_min (j x y : ℕ) :
    liftRank j (min x y) = min (liftRank j x) (liftRank j y) :=
  (lift_strict j).monotone.map_min

private theorem low_map (j b : ℕ) (w : List ℕ) :
    low (liftRank j b) (w.map (liftRank j)) ↔ low b w := by
  induction w using List.twoStepInduction with
  | nil => simp [low]
  | singleton => simp [low]
  | cons_cons x y w _ ih =>
    simpa only [List.map_cons,low,(lift_strict j).lt_iff_lt] using
      (or_congr_right (a := y < x ∧ x < b) (ih y))

private theorem bad_map (j : ℕ) (w : List ℕ) :
    bad (w.map (liftRank j)) ↔ bad w := by
  induction w using List.twoStepInduction with
  | nil => simp [bad]
  | singleton => simp [bad]
  | cons_cons x y w _ ih =>
    simpa only [List.map_cons,bad,(lift_strict j).lt_iff_lt,low_map] using
      (or_congr_right (a := y < x ∧ low y w) (ih y))

private theorem top_map (j d : ℕ) (w : List ℕ) :
    top (liftRank j d) (w.map (liftRank j)) = liftRank j (top d w) := by
  induction w using List.twoStepInduction with
  | nil => rfl
  | singleton => rfl
  | cons_cons x y w _ ih =>
    simp only [List.map_cons, top,(lift_strict j).lt_iff_lt] at ih ⊢
    split <;> simp_all [lift_min]

def canAppend (k s j : ℕ) : Prop := s ≤ k ∨ j ≤ s
instance (k s j : ℕ) : Decidable (canAppend k s j) := by unfold canAppend; infer_instance

def nextTop (k s j : ℕ) := if s < j then min j (liftRank j k) else liftRank j k

theorem step {n j : ℕ} (hj : j ≤ n) (w : List ℕ) (hw : ∀ a ∈ w, a < n) :
    let s := w.headD n
    let k := top n w
    let w' := j :: w.map (liftRank j)
    (¬bad w' ↔ ¬bad w ∧ canAppend k s j) ∧ top (n+1) w' = nextTop k s j := by
  dsimp only
  have hn : liftRank j n = n+1 := if_neg (by omega)
  cases w with
  | nil => simp [top,bad,nextTop,canAppend,liftRank,show ¬n<j by omega]
  | cons y w =>
    have hy := hw y (by simp)
    have up : liftRank j y < j ↔ y < j := by unfold liftRank; split <;> omega
    have hl := low_map j y w
    have hb := bad_map j (y::w)
    have ht := top_map j n (y::w)
    have hl' := (low_self y w).symm.trans (low_iff n y (by omega) (y::w))
    simp only [List.map_cons,List.headD_cons,hn] at hb ht ⊢
    constructor
    · change ¬ ((liftRank j y < j ∧ low (liftRank j y) (List.map (liftRank j) w)) ∨
          bad (liftRank j y :: List.map (liftRank j) w)) ↔ _
      rw [up,hl,hl',hb]
      unfold canAppend
      simp only [not_or,not_and_or,not_lt]
      tauto
    · change (if liftRank j y < j then min j (top (n+1) _) else top (n+1) _) = _
      simp only [up,ht,nextTop]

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

private noncomputable def appendEquiv (n : ℕ) :
    (Equiv.Perm (Fin n) × Fin (n+1)) ≃ Equiv.Perm (Fin (n+1)) := by
  apply Equiv.ofBijective (fun pq => insertCard (Fin.last n) pq.2 pq.1)
  constructor
  · rintro ⟨p,i⟩ ⟨q,j⟩ eq
    have same := congrArg (fun t : Equiv.Perm (Fin (n+1)) => t (Fin.last n)) eq
    simp only [insertCard_at] at same
    subst j
    exact Prod.ext (insertCard_injective _ _ eq) rfl
  · intro q
    obtain ⟨p,hp,_⟩ := exists_unique_delete (Fin.last n) q
    exact ⟨(p,q (Fin.last n)),hp⟩

private theorem backwards_append {n : ℕ} (j : Fin (n+1)) (p : Equiv.Perm (Fin n)) :
    backwards (insertCard (Fin.last n) j p) = j.val :: (backwards p).map (liftRank j.val) := by
  unfold backwards
  rw [List.ofFn_succ',List.concat_eq_append,List.reverse_append]
  simp only [List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append,insertCard_at]
  congr 1
  rw [List.map_reverse,List.map_ofFn]
  congr 2
  funext x
  have hx := insertCard_other (Fin.last n) j p x
  rw [Fin.succAbove_last_apply] at hx
  rw [hx]
  unfold Fin.succAbove liftRank
  by_cases h : (p x).val < j.val <;> simp [Fin.lt_def,h]

private theorem backwards_lt {n : ℕ} (p : Equiv.Perm (Fin n)) : ∀ a ∈ backwards p, a<n := by
  intro a ha
  simp only [backwards,List.mem_reverse,List.mem_ofFn] at ha
  obtain ⟨i,rfl⟩ := ha
  exact (p i).isLt

/-- Rank-state production, evaluated against an arbitrary terminal weight.
The recurrence only refers to integer ranks. -/
def production : (n : ℕ) → (ℕ → ℕ → ℕ) → ℕ
  | 0,f => f 0 0
  | n+1,f => production n fun k s => ∑ j : Fin (n+1),
      if canAppend k s j.val then f (nextTop k s j.val) j.val else 0

noncomputable def weight {n : ℕ} (p : Equiv.Perm (Fin n)) (f : ℕ → ℕ → ℕ) : ℕ := by
  classical
  exact if Avoids p then f (top n (backwards p)) ((backwards p).headD n) else 0

theorem production_correct (n : ℕ) (f : ℕ → ℕ → ℕ) :
    production n f = ∑ p : Equiv.Perm (Fin n), weight p f := by
  classical
  induction n generalizing f with
  | zero => simp [production,weight,Avoids,backwards,bad,top]
  | succ n ih =>
    rw [production,ih,← Equiv.sum_comp (appendEquiv n) fun p => weight p f,
      Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro p _
    change weight p _ = ∑ j : Fin (n+1), weight (insertCard (Fin.last n) j p) f
    by_cases good : Avoids p
    · simp only [weight,if_pos good]
      apply Finset.sum_congr rfl
      intro j _
      have hs := step (show j.val≤n by omega) (backwards p) (backwards_lt p)
      dsimp only at hs
      simp only [Avoids,backwards_append,hs.1,List.headD_cons,hs.2,show ¬bad (backwards p) from good,
        not_false_eq_true,true_and]
    · rw [weight,if_neg good]
      symm
      apply Finset.sum_eq_zero
      intro j _
      have hs := step (show j.val≤n by omega) (backwards p) (backwards_lt p)
      dsimp only at hs
      simp [weight,Avoids,backwards_append,hs.1,show ¬¬bad (backwards p) from good]

/-- The exact rank recurrence counts the required actual permutations at every length. -/
theorem count_eq_production (n : ℕ) : count n = production n (fun _ _ => 1) := by
  classical
  rw [production_correct,count,Nat.card_eq_fintype_card,Fintype.card_subtype]
  simp [weight]


end SeparatedRises

/-!
# Uniform ranks and the two-rise probability

Hrishikesh Huilgolkar. We prove the equiprobability of the order chambers of
independent uniform points of the unit interval. Thus probabilities of rank
events for genuine continuous draws equal their permutation counts divided
by the factorial, for every sample size.
-/

namespace SeparatedRises.Uniform
noncomputable section
open MeasureTheory ProbabilityTheory Finset Set
open scoped unitInterval ENNReal

def chamber {n : ℕ} (p : Equiv.Perm (Fin n)) : Set (Fin n → I) :=
  {x | StrictMono (x ∘ p.symm)}

private lemma measurable_chamber {n : ℕ} (p : Equiv.Perm (Fin n)) :
    MeasurableSet (chamber p) := by
  have eq : chamber p = ⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i<j),
      {x : Fin n → I | x (p.symm i)<x (p.symm j)} := by
    ext x
    simp only [mem_iInter,mem_ofPred_eq,chamber]
    rfl
  rw [eq]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    measurableSet_lt (measurable_pi_apply _) (measurable_pi_apply _)

private lemma chambers_disjoint (n : ℕ) :
    Pairwise (fun p q : Equiv.Perm (Fin n) => Disjoint (chamber p) (chamber q)) := by
  intro p q hpq
  rw [Set.disjoint_left]
  intro x hx hy
  change StrictMono (x ∘ p.symm) at hx
  change StrictMono (x ∘ q.symm) at hy
  have hinj : Function.Injective x := by
    intro i j hij
    have e := hx.injective (a₁:=p i) (a₂:=p j) (by simpa using hij)
    exact p.injective e
  have eq := Tuple.unique_monotone hx.monotone hy.monotone
  apply hpq
  have hinv : p.symm=q.symm := Equiv.ext fun i => hinj (congrFun eq i)
  exact congrArg Equiv.symm hinv

private lemma all_chambers {n : ℕ} {x : Fin n → I} (hx : Function.Injective x) :
    x ∈ ⋃ p : Equiv.Perm (Fin n),chamber p := by
  apply mem_iUnion.mpr
  refine ⟨(Tuple.sort x).symm,?_⟩
  exact (Tuple.monotone_sort x).strictMono_of_injective (hx.comp (Tuple.sort x).injective)

private lemma ae_injective (n : ℕ) : ∀ᵐ x : Fin n → I, Function.Injective x := by
  let μ : Measure (Fin n → I) := volume
  have ind : iIndepFun (fun i (x : Fin n → I) => x i) μ :=
    iIndepFun_pi (μ:=fun _ : Fin n => volume) (X:=fun _ => id) (fun _ => aemeasurable_id)
  have pair (i j : Fin n) (hij : i≠j) : ∀ᵐ x : Fin n → I ∂μ, x i≠x j := by
    let f := fun x : Fin n → I => (x i,x j)
    let D : Set (I×I) := {v | v.1=v.2}
    have hd : MeasurableSet D := measurableSet_eq_fun measurable_fst measurable_snd
    have hmap : μ.map f = (volume : Measure I).prod volume := by
      have e := (ind.indepFun hij).map_prod_eq_prod_map_map
        (measurable_pi_apply i).aemeasurable (measurable_pi_apply j).aemeasurable
      exact e.trans (congrArg₂ Measure.prod ((measurePreserving_eval (fun _ : Fin n => volume) i).map_eq)
        ((measurePreserving_eval (fun _ : Fin n => volume) j).map_eq))
    have hz : (volume : Measure I).prod volume D=0 := by
      rw [Measure.prod_apply hd]
      have h (x : I) : Prod.mk x ⁻¹' D={x} := by ext y; exact eq_comm
      simp [h]
    rw [ae_iff]
    simp only [not_not]
    change μ (f ⁻¹' D)=0
    rw [←Measure.map_apply (show Measurable f by fun_prop) hd,hmap,hz]
  have all : ∀ᵐ x : Fin n → I ∂μ, ∀ i j : Fin n,i≠j → x i≠x j := by
    apply ae_all_iff.mpr
    intro i
    apply ae_all_iff.mpr
    intro j
    by_cases h : i=j
    · simp [h]
    · exact (pair i j h).mono fun x hx _ => hx
  filter_upwards [all] with x hx
  intro i j h
  by_contra hij
  exact hx i j hij h

private lemma same_volume {n : ℕ} (p : Equiv.Perm (Fin n)) :
    volume (chamber p) = volume (chamber (Equiv.refl (Fin n))) := by
  let F := MeasurableEquiv.piCongrLeft (fun _ : Fin n => I) p
  have e : chamber p = F ⁻¹' chamber (Equiv.refl (Fin n)) := by
    ext x
    have he : F x = x ∘ p.symm := by
      funext i
      obtain ⟨i,rfl⟩ := p.surjective i
      simp [F,MeasurableEquiv.piCongrLeft_apply_apply]
    simp [chamber,he]
  rw [e]
  exact (volume_measurePreserving_piCongrLeft (fun _ : Fin n => I) p).measure_preimage
    (measurable_chamber _).nullMeasurableSet

private theorem mass_total (n : ℕ) :
    (n.factorial : ℝ≥0∞) * volume (chamber (Equiv.refl (Fin n)))=1 := by
  have full : (⋃ p : Equiv.Perm (Fin n), chamber p) =ᵐ[volume] (univ : Set (Fin n → I)) := by
    filter_upwards [ae_injective n] with x hx
    exact propext ⟨fun _ => trivial,fun _ => all_chambers hx⟩
  have vol := measure_congr full
  rw [measure_iUnion (chambers_disjoint n) (fun p => measurable_chamber p),
    measure_univ,tsum_fintype] at vol
  simpa [same_volume,Fintype.card_perm,nsmul_eq_mul] using vol

noncomputable def event (n : ℕ) : Set (Fin n → I) :=
  ⋃ p : {p : Equiv.Perm (Fin n) // Avoids p}, chamber p.val

/-- Under independent uniform samples the chance of the avoiding rank event
equals the avoidance count divided by n factorial. -/
theorem event_probability (n : ℕ) :
    volume (event n) = (count n : ℝ≥0∞) / n.factorial := by
  classical
  have disj : Pairwise (fun p q : {p : Equiv.Perm (Fin n) // Avoids p} =>
      Disjoint (chamber p.val) (chamber q.val)) :=
    fun _ _ h => chambers_disjoint n (fun eq => h (Subtype.ext eq))
  have hp : (n.factorial:ℝ≥0∞)≠0 := by exact_mod_cast n.factorial_ne_zero
  have hm := mass_total n
  have hc : volume (chamber (Equiv.refl (Fin n)))=(n.factorial:ℝ≥0∞)⁻¹ := by
    apply ENNReal.eq_inv_of_mul_eq_one_left
    simpa [mul_comm] using hm
  rw [event,measure_iUnion disj (fun p => measurable_chamber _),tsum_fintype]
  simp [same_volume,hc,count,Nat.card_eq_fintype_card,nsmul_eq_mul,div_eq_mul_inv]

def lowIn {α : Type*} [LinearOrder α] (v : α) : List α → Prop
  | x :: y :: w => (y<x ∧ x<v) ∨ lowIn v (y::w)
  | _ => False

def badIn {α : Type*} [LinearOrder α] : List α → Prop
  | x :: y :: w => (y<x ∧ lowIn y w) ∨ badIn (y::w)
  | _ => False

private lemma low_transport {α β : Type*} [LinearOrder α] [LinearOrder β]
    (g : α → β) (hg : StrictMono g) (v : α) (w : List α) :
    lowIn (g v) (w.map g) ↔ lowIn v w := by
  induction w using List.twoStepInduction with
  | nil => rfl
  | singleton => rfl
  | cons_cons x y w _ ih =>
    simpa only [List.map_cons,lowIn,hg.lt_iff_lt] using
      (or_congr_right (a := y<x ∧ x<v) (ih y))

private lemma bad_transport {α β : Type*} [LinearOrder α] [LinearOrder β]
    (g : α → β) (hg : StrictMono g) (w : List α) :
    badIn (w.map g) ↔ badIn w := by
  induction w using List.twoStepInduction with
  | nil => rfl
  | singleton => rfl
  | cons_cons x y w _ ih =>
    simpa only [List.map_cons,badIn,hg.lt_iff_lt,low_transport g hg] using
      (or_congr_right (a := y<x ∧ lowIn y w) (ih y))

private lemma low_nat (v : ℕ) (w : List ℕ) : lowIn v w ↔ low v w := by
  induction w using List.twoStepInduction with
  | nil => rfl
  | singleton => rfl
  | cons_cons x y w _ ih =>
    exact or_congr_right (a:=y<x ∧ x<v) (ih y)

private lemma bad_nat (w : List ℕ) : badIn w ↔ bad w := by
  induction w using List.twoStepInduction with
  | nil => rfl
  | singleton => rfl
  | cons_cons x y w _ ih =>
    exact or_congr (and_congr_right (fun _ => low_nat y w)) (ih y)

/-- Avoidance directly in the continuous observations, using two disjoint
adjacent rises, independently of the rank permutation. -/
def sampleAvoids {n : ℕ} (x : Fin n → I) : Prop := ¬badIn (List.ofFn x).reverse

private lemma chamber_avoidance {n : ℕ} (p : Equiv.Perm (Fin n)) (x : Fin n → I)
    (hx : x∈chamber p) : sampleAvoids x ↔ Avoids p := by
  let w := (List.ofFn (fun i => p i)).reverse
  have h1 := bad_transport (x ∘ p.symm) hx w
  have h2 := bad_transport (fun i : Fin n => i.val) Fin.val_strictMono w
  simp only [w,List.map_reverse,List.map_ofFn,Function.comp_assoc,Equiv.symm_comp_self,
    Function.comp_id] at h1 h2
  exact not_congr (h1.trans (h2.symm.trans (bad_nat _)))

/-- The probability of two-rise avoidance in n independent continuous uniform draws. -/
theorem continuous_avoidance_probability (n : ℕ) :
    volume {x : Fin n → I | sampleAvoids x} = (count n : ℝ≥0∞) / n.factorial := by
  rw [←event_probability]
  apply measure_congr
  filter_upwards [ae_injective n] with x hx
  apply propext
  obtain ⟨p,hp⟩ := mem_iUnion.mp (all_chambers hx)
  constructor
  · intro good
    exact mem_iUnion.mpr ⟨⟨p,(chamber_avoidance p x hp).mp good⟩,hp⟩
  · intro good
    obtain ⟨q,hq⟩ := mem_iUnion.mp good
    exact (chamber_avoidance q.val x hq).mpr q.property


/-- Lowest upper endpoint of any rise, defaulting to the upper end of the
unit interval when no adjacent rise has occurred. -/
def threshold : List I → I
  | x :: y :: w => if y<x then min x (threshold (y::w)) else threshold (y::w)
  | _ => 1

def update (t y x : I) := if y<x then min x t else t
def allowed (t y x : I) := y≤t ∨ x≤y
instance (t y x : I) : Decidable (allowed t y x) := by unfold allowed; infer_instance

def run (t y : I) : List I → Prop
  | [] => True
  | x::w => allowed t y x ∧ run (update t y x) x w

private lemma small_iff (b : I) (w : List I) : lowIn b w ↔ threshold w<b := by
  induction w using List.twoStepInduction with
  | nil => simpa [lowIn,threshold] using (show b≤1 from b.property.2)
  | singleton => simpa [lowIn,threshold] using (show b≤1 from b.property.2)
  | cons_cons x y w _ ih =>
    by_cases h : y<x <;> simp [lowIn,threshold,h,ih]

private lemma history_step (x : I) (w : List I) :
    (¬badIn (x::w) ↔ ¬badIn w ∧ allowed (threshold w) (w.headD 1) x) ∧
    threshold (x::w)=update (threshold w) (w.headD 1) x := by
  cases w with
  | nil =>
    simp [badIn,threshold,allowed,update]
    exact le_of_lt
  | cons y w =>
    have e : lowIn y (y::w) ↔ lowIn y w := by cases w <;> simp [lowIn]
    have ht := e.symm.trans (small_iff y (y::w))
    simp only [badIn,List.headD_cons,threshold,update,allowed,ht,not_or,not_and_or,not_lt]
    tauto

private lemma history_complete (w hist : List I) :
    ¬badIn (w.reverse++hist) ↔ ¬badIn hist ∧ run (threshold hist) (hist.headD 1) w := by
  induction w generalizing hist with
  | nil => simp [run]
  | cons x w ih =>
    simp only [List.reverse_cons,List.append_assoc,List.cons_append,List.nil_append,
      ih,run,(history_step x hist).1,(history_step x hist).2,List.headD_cons,and_assoc]

def continuation (n : ℕ) (t y : I) : ℝ≥0∞ :=
  volume {x : Fin n → I | run t y (List.ofFn x)}

theorem count_by_continuation (n : ℕ) :
    continuation n 1 1 = (count n : ℝ≥0∞)/n.factorial := by
  rw [←continuous_avoidance_probability,continuation]
  congr 1
  ext x
  have h := history_complete (List.ofFn x) []
  change run 1 1 (List.ofFn x) ↔ ¬badIn (List.ofFn x).reverse
  simpa only [List.append_nil,badIn,not_false_eq_true,true_and,threshold,List.headD_nil] using h.symm

private lemma measurable_run_list {Ω : Type*} [MeasurableSpace Ω] (w : List (Ω → I))
    (hw : ∀ f ∈ w,Measurable f) {t y : Ω → I} (ht : Measurable t) (hy : Measurable y) :
    MeasurableSet {s | run (t s) (y s) (w.map (fun f => f s))} := by
  induction w generalizing t y with
  | nil => simp [run]
  | cons x w ih =>
    have hx := hw x (by simp)
    have ha : MeasurableSet {s | allowed (t s) (y s) (x s)} :=
      (measurableSet_le (α:=I) hy ht).union (measurableSet_le (α:=I) hx hy)
    have hu : Measurable (fun s => update (t s) (y s) (x s)) :=
      (hx.min ht).ite (measurableSet_lt hy hx) ht
    exact ha.inter (ih (fun f hf => hw f (by simp [hf])) hu hx)

private lemma measurable_run_fn {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (X : Fin n → Ω → I) (hX : ∀i,Measurable (X i)) {t y : Ω → I}
    (ht : Measurable t) (hy : Measurable y) :
    MeasurableSet {s | run (t s) (y s) (List.ofFn (fun i => X i s))} := by
  have e := measurable_run_list (List.ofFn X)
    (by intro f hf; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hf; exact hX i) ht hy
  simpa [List.map_ofFn,Function.comp_def] using e

@[simp] theorem continuation_zero (t y : I) : continuation 0 t y=1 := by
  simp [continuation,run]

/-- Conditioning on the next independent sample gives the exact one-dimensional
integral recurrence, including the case where the last value is the threshold. -/
theorem continuation_succ (n : ℕ) (t y : I) :
    continuation (n+1) t y =
      ∫⁻ x : I, if allowed t y x then continuation n (update t y x) x else 0 := by
  let D : Set (I × (Fin n → I)) := {v | allowed t y v.1 ∧
      run (update t y v.1) v.1 (List.ofFn v.2)}
  have hD : MeasurableSet D := by
    have ha : MeasurableSet {v : I × (Fin n → I) | allowed t y v.1} :=
      (measurableSet_le (α:=I) measurable_const measurable_const).union
        (measurableSet_le (α:=I) measurable_fst measurable_const)
    apply ha.inter
    apply measurable_run_fn (fun (i : Fin n) (v : I × (Fin n → I)) => v.2 i)
      (fun i => (measurable_pi_apply i).comp measurable_snd) _ measurable_fst
    exact (measurable_fst.min measurable_const).ite (measurableSet_lt measurable_const measurable_fst) measurable_const
  let F := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => I) (0 : Fin (n+1))
  have h : {x : Fin (n+1) → I | run t y (List.ofFn x)} = F ⁻¹' D := by
    ext x
    simp only [List.ofFn_succ,run,Set.mem_ofPred_eq,Set.mem_preimage,D,F]
    change (allowed t y (x 0) ∧ run (update t y (x 0)) (x 0) _) ↔
      (allowed t y (x 0) ∧ run (update t y (x 0)) (x 0) (List.ofFn (fun i => x ((0 : Fin (n+1)).succAbove i))))
    simp [Fin.zero_succAbove]
  rw [continuation,h,(volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => I) 0).measure_preimage
    hD.nullMeasurableSet]
  change (volume : Measure I).prod volume D = _
  rw [Measure.prod_apply hD]
  apply lintegral_congr
  intro x
  by_cases hx : allowed t y x <;> simp [D,continuation,hx]

end
end SeparatedRises.Uniform

/-! # Integral bounds for the lowest-ascent-top transfer operator

Hrishikesh Huilgolkar. The test function charges strictly decreasing threshold
resets by an exponential weight. Its fixed-threshold part integrates explicitly.
-/

noncomputable section
namespace SeparatedRises.Direct
open MeasureTheory Set
open SeparatedRises.Uniform
open scoped unitInterval ENNReal

def band (c r : ℝ) (s : Set I) (x : I) : ℝ≥0∞ :=
  s.indicator (fun u : I => ENNReal.ofReal (c*Real.exp (r*(u:ℝ)))) x

private lemma measurable_band (c r : ℝ) {s : Set I} (hs : MeasurableSet s) :
    Measurable (band c r s) :=
  Measurable.indicator (by fun_prop) hs

private lemma band_Ioc {r c : ℝ} (hr : 0<r) (hc : 0≤c) (a b : I) (hab : a≤b) :
    ∫⁻ x : I,band c r (Ioc a b) x =
    ENNReal.ofReal (c*((Real.exp (r*b)-Real.exp (r*a))/r)) := by
  unfold band
  rw [lintegral_indicator measurableSet_Ioc,unitInterval.volume_def,
    setLIntegral_subtype measurableSet_Icc (Ioc a b) (fun u : ℝ => ENNReal.ofReal (c*Real.exp (r*u))),
    image_subtype_val_Ioc]
  have inte : IntervalIntegrable (fun x : ℝ => c*Real.exp (r*x)) volume (a:ℝ) (b:ℝ) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [←ofReal_integral_eq_lintegral_ofReal ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp inte)
    (Filter.Eventually.of_forall (fun x => mul_nonneg hc (Real.exp_pos _).le)),
    ←intervalIntegral.integral_of_le (show (a:ℝ)≤(b:ℝ) from hab),intervalIntegral.integral_const_mul]
  congr 2
  have prim : ∫ x in (a:ℝ)..(b:ℝ),Real.exp (r*x) =
      Real.exp (r*b)/r-Real.exp (r*a)/r := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun x : ℝ => Real.exp (r*x)/r)
    · intro x _
      have hd := (((hasDerivAt_id x).const_mul r).exp.div_const r)
      simpa [hr.ne',div_eq_mul_inv,mul_assoc] using hd
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
  rw [prim]
  ring

private lemma band_Iic {r c : ℝ} (hr : 0<r) (hc : 0≤c) (b : I) :
    ∫⁻ x : I,band c r (Iic b) x = ENNReal.ofReal (c*((Real.exp (r*b)-1)/r)) := by
  have e : (∫⁻ x : I,band c r (Iic b) x) = ∫⁻ x : I,band c r (Ioc 0 b) x := by
    apply lintegral_congr_ae
    have hn : ∀ᵐ x : I, x≠0 := by rw [ae_iff]; simp
    filter_upwards [hn] with x hx
    have x0 : (0:I)<x := lt_of_le_of_ne (show (0:I)≤x from x.property.1) hx.symm
    simp [band,Set.indicator,Set.mem_Ioc,x0]
  rw [e,band_Ioc hr hc 0 b (show (0:I)≤b from b.property.1)]
  simp

def F (r : ℝ) (t y : I) : ℝ :=
  if y≤t then Real.exp (r*(1-(t:ℝ))) * Real.exp (r*(y:ℝ)) else Real.exp (r*(y:ℝ))

def gap (r : ℝ) (t : I) : ℝ :=
  Real.exp (r*(t:ℝ)) + Real.exp (r*(1-(t:ℝ))) - Real.exp r

def stableKernel (c r : ℝ) (t y : I) (x : I) : ℝ≥0∞ :=
  band (c*Real.exp (r*(1-(t:ℝ)))) r (Iic (min t y)) x +
  band c r (Ioc t (if y≤t then 1 else y)) x

private lemma stable_measurable (c r : ℝ) (t y : I) : Measurable (stableKernel c r t y) :=
  (measurable_band _ _ measurableSet_Iic).add (measurable_band _ _ measurableSet_Ioc)

theorem stable_integral {r c : ℝ} (hr : 0<r) (hc : 0≤c) (t y : I) :
    ∫⁻ x : I,stableKernel c r t y x =
      ENNReal.ofReal (c*(F r t y-gap r t)/r) := by
  unfold stableKernel
  rw [lintegral_add_left (measurable_band _ _ measurableSet_Iic),band_Iic hr (by positivity)]
  have e : Real.exp (r*(1-(t:ℝ)))*Real.exp (r*(t:ℝ)) = Real.exp r := by
    rw [←Real.exp_add]
    ring_nf
  have h0 (u : I) : 0≤ Real.exp (r*(u:ℝ))-1 := by
    have h := Real.one_le_exp (show 0≤r*(u:ℝ) from mul_nonneg hr.le u.2.1)
    linarith
  by_cases h : y≤t
  · rw [if_pos h,min_eq_right h,band_Ioc hr hc t 1 (show t≤1 from t.2.2)]
    rw [←ENNReal.ofReal_add (mul_nonneg (by positivity) (div_nonneg (h0 _) hr.le))]
    · congr 1
      simp only [F,if_pos h,gap,show ((1:I):ℝ)=1 from rfl,mul_one]
      field_simp
      ring
    · apply mul_nonneg hc
      apply div_nonneg _ hr.le
      exact sub_nonneg.mpr (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left t.2.2 hr.le))
  · have ty := le_of_lt (lt_of_not_ge h)
    rw [if_neg h,min_eq_left ty,band_Ioc hr hc t y ty]
    rw [←ENNReal.ofReal_add (mul_nonneg (by positivity) (div_nonneg (h0 _) hr.le))]
    · congr 1
      simp only [F,if_neg h,gap]
      field_simp
      linear_combination c*e
    · exact mul_nonneg hc (div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (show (t:ℝ)≤(y:ℝ) from ty) hr.le))) hr.le)

def stable (t y x : I) : Prop :=
  (x≤t ∧ x≤y) ∨ (t<x ∧ (y≤t ∨ x≤y))
instance (t y x : I) : Decidable (stable t y x) := by unfold stable; infer_instance

private lemma stable_value (c r : ℝ) (t y x : I) :
    stableKernel c r t y x = if stable t y x then ENNReal.ofReal (c*F r t x) else 0 := by
  have xo : x≤1 := x.2.2
  have hh : x ∈ Ioc t (if y≤t then (1:I) else y) ↔ t<x ∧ (y≤t ∨ x≤y) := by
    by_cases h : y≤t <;> simp [h,xo]
  have hl : x ∈ Iic (min t y) ↔ x≤t ∧ x≤y := by simp [Set.mem_Iic]
  by_cases h : x≤t
  · have hn := not_lt.mpr h
    by_cases h' : x≤y <;> simp only [stableKernel,stable,band,Set.indicator,hl,hh,F,
      h,h',hn,true_and,false_and,or_false,if_false,if_true,add_zero,mul_assoc]
  · have ht := lt_of_not_ge h
    by_cases h' : y≤t ∨ x≤y <;> simp only [stableKernel,stable,band,Set.indicator,hl,hh,F,
      h,h',ht,true_and,false_and,false_or,if_false,if_true,zero_add]

def V (k r : ℝ) (t y : I) := Real.exp (k*(t:ℝ))*F r t y

private lemma F_self (r : ℝ) (x : I) : F r x x = Real.exp r := by
  simp only [F,le_refl,if_true,←Real.exp_add]
  congr 1
  ring

private lemma one_le_F {r : ℝ} (hr : 0≤r) (t y : I) : 1≤F r t y := by
  unfold F
  have hy := Real.one_le_exp (mul_nonneg hr y.2.1)
  have ht := Real.one_le_exp (mul_nonneg hr (sub_nonneg.mpr t.2.2))
  split <;> nlinarith

private lemma F_le_exp {r : ℝ} (hr : 0≤r) (t y : I) : F r t y≤Real.exp r := by
  unfold F
  split_ifs with h
  · rw [←Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hr (sub_nonneg.mpr (show (y:ℝ)≤(t:ℝ) from h))])
  · exact Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hr (sub_nonneg.mpr y.2.2)])

private lemma reset_value (k r : ℝ) (t y x : I) :
    (if allowed t y x then ENNReal.ofReal (V k r (update t y x) x) else 0) =
       stableKernel (Real.exp (k*t)) r t y x + band (Real.exp r) k (Ioc y t) x := by
  rw [stable_value]
  by_cases xy : x≤y
  · have hs : stable t y x := by
      by_cases hx : x≤t
      · exact Or.inl ⟨hx,xy⟩
      · exact Or.inr ⟨lt_of_not_ge hx,Or.inr xy⟩
    simp [allowed,xy,update,not_lt.mpr xy,hs,band,Set.indicator,V]
  · have yx := lt_of_not_ge xy
    by_cases xt : x≤t
    · have yt := yx.le.trans xt
      simp [allowed,yt,update,xy,yx,stable,not_lt.mpr xt,band,Set.indicator,
        xt,V,F_self,mul_comm]
    · have tx := lt_of_not_ge xt
      by_cases yt : y≤t <;> simp [allowed,xy,yx,yt,update,min_eq_right tx.le,stable,xt,tx,
        band,Set.indicator,V]

private lemma minGap (r : ℝ) (t : I) :
    2*Real.exp (r/2)-Real.exp r ≤ gap r t := by
  let a := Real.exp (r*(t:ℝ))
  let d := Real.exp (r*(1-(t:ℝ)))
  let m := Real.exp (r/2)
  have h1 : a*d=Real.exp r := by dsimp [a,d]; rw [←Real.exp_add]; congr 1; ring
  have h2 : m*m=Real.exp r := by dsimp [m]; rw [←Real.exp_add]; congr 1; ring
  have ap : 0<a := Real.exp_pos _
  change 2*m-Real.exp r ≤ a+d-Real.exp r
  have hn : 0≤a*(a+d-2*m) := by nlinarith [sq_nonneg (a-m)]
  have := (mul_nonneg_iff_of_pos_left ap).mp hn
  linarith

private theorem upper_step {r : ℝ} (hr : 0<r) {k : ℝ} (hk : 0<k)
    (hcost : r*Real.exp r/k ≤ 2*Real.exp (r/2)-Real.exp r) (t y : I) :
    (∫⁻ x : I,if allowed t y x then ENNReal.ofReal (V k r (update t y x) x) else 0) ≤
      ENNReal.ofReal (V k r t y / r) := by
  simp_rw [reset_value]
  rw [lintegral_add_left (stable_measurable _ _ _ _),stable_integral hr (Real.exp_pos _).le]
  have reset_le : (∫⁻ x : I,band (Real.exp r) k (Ioc y t) x) ≤
      ENNReal.ofReal (Real.exp r*Real.exp (k*(t:ℝ))/k) := by
    by_cases h : y≤t
    · rw [band_Ioc hk (Real.exp_pos _).le y t h]
      apply ENNReal.ofReal_le_ofReal
      calc
        _ = Real.exp r * (Real.exp (k*(t:ℝ))-Real.exp (k*(y:ℝ))) / k := by ring
        _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (sub_le_self _ (Real.exp_pos _).le) (Real.exp_pos _).le) hk.le
    · simp [Ioc_eq_empty (not_lt.mpr (le_of_lt (lt_of_not_ge h))),band]
  apply le_trans (add_le_add_right reset_le _)
  have n0 : 0≤Real.exp (k*(t:ℝ))*(F r t y-gap r t)/r := by
    apply div_nonneg _ hr.le
    apply mul_nonneg (Real.exp_pos _).le
    apply sub_nonneg.mpr
    have e : Real.exp (r*(t:ℝ))≤Real.exp r := Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hr.le (sub_nonneg.mpr t.2.2)])
    have e' : Real.exp (r*(1-(t:ℝ)))≤Real.exp r :=
      Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hr.le t.2.1])
    simp only [F,gap]
    split_ifs with h
    · nlinarith [Real.one_le_exp (mul_nonneg hr.le y.2.1), Real.exp_pos (r*(1-(t:ℝ))),
        mul_nonneg (Real.exp_pos (r*(1-(t:ℝ)))).le (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hr.le y.2.1)))]
    · have ty : (t:ℝ)≤(y:ℝ) := le_of_lt (lt_of_not_ge h)
      linarith [Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ty hr.le)]
  rw [←ENNReal.ofReal_add n0 (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hbudget := hcost.trans (minGap r t)
  have he := mul_le_mul_of_nonneg_left hbudget (Real.exp_pos (k*(t:ℝ))).le
  unfold V
  apply (le_div_iff₀ hr).mpr
  calc
    _ = Real.exp (k*(t:ℝ))*(F r t y-gap r t) + Real.exp (k*(t:ℝ))*(r*Real.exp r/k) := by
      field_simp
    _ ≤ _ := by linarith

private lemma continuation_upper {r k : ℝ} (hr : 0<r) (hk : 0<k)
    (hcost : r*Real.exp r/k ≤ 2*Real.exp (r/2)-Real.exp r) (n : ℕ) (t y : I) :
    continuation n t y ≤ ENNReal.ofReal ((r⁻¹)^n * V k r t y) := by
  induction n generalizing t y with
  | zero =>
    rw [continuation_zero,pow_zero,one_mul,←ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    exact one_le_mul_of_one_le_of_one_le (Real.one_le_exp (mul_nonneg hk.le t.2.1)) (one_le_F hr.le _ _)
  | succ n ih =>
    let c := (r⁻¹)^n
    let S := fun x : I => if allowed t y x then ENNReal.ofReal (V k r (update t y x) x) else 0
    have hc : 0≤c := pow_nonneg (inv_nonneg.mpr hr.le) _
    rw [continuation_succ]
    calc
      _ ≤ ∫⁻ x : I, ENNReal.ofReal c*S x := by
        apply lintegral_mono
        intro x
        by_cases hx : allowed t y x
        · simpa only [S,if_pos hx,←ENNReal.ofReal_mul hc] using ih (update t y x) x
        · simp [hx,S]
      _ = ENNReal.ofReal c * ∫⁻ x : I,S x := lintegral_const_mul' _ _ (by simp)
      _ ≤ ENNReal.ofReal c * ENNReal.ofReal (V k r t y/r) :=
        mul_le_mul_of_nonneg_left (upper_step hr hk hcost t y) (by positivity)
      _ = _ := by rw [←ENNReal.ofReal_mul hc]; congr 1; dsimp [c]; rw [pow_succ]; ring

def R := Real.log 4
def half : I := ⟨1/2,by constructor <;> norm_num⟩

private lemma R_pos : 0<R := Real.log_pos (by norm_num)

private lemma gap_half : gap R half=0 := by
  have ee := Real.exp_log (show 0<(4:ℝ) by norm_num)
  have e : Real.exp (R/2)*Real.exp (R/2)=4 := by
    rw [←Real.exp_add,show R/2+R/2=R by ring]; exact ee
  have h : Real.exp (R/2)=2 := by nlinarith [Real.exp_pos (R/2)]
  unfold gap
  change Real.exp (R*(1/2))+Real.exp (R*(1-1/2))-Real.exp R=0
  rw [show (1-(1:ℝ)/2)=1/2 by norm_num,show R*(1/2)=R/2 by ring,h]
  change 2+2-Real.exp (Real.log 4)=0
  linarith

private lemma allowed_and_stays {s t y x : I} (h : s≤t) (hs : stable s y x) :
    allowed t y x ∧ s≤update t y x := by
  rcases hs with ⟨_,xy⟩|⟨sx,hy|xy⟩
  · exact ⟨Or.inr xy,by simp [update,not_lt.mpr xy,h]⟩
  · exact ⟨Or.inl (hy.trans h),by unfold update; split; exact le_min sx.le h; exact h⟩
  · exact ⟨Or.inr xy,by simp [update,not_lt.mpr xy,h]⟩

private lemma continuation_lower (n : ℕ) (t y : I) (ht : half≤t) :
    ENNReal.ofReal ((R⁻¹)^n / Real.exp R * F R half y) ≤ continuation n t y := by
  induction n generalizing t y with
  | zero =>
    rw [continuation_zero,pow_zero,←ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = F R half y / Real.exp R := by ring
      _ ≤ 1 := (div_le_one (Real.exp_pos _)).mpr (F_le_exp R_pos.le _ _)
  | succ n ih =>
    let c := (R⁻¹)^n / Real.exp R
    have hc : 0≤c := div_nonneg (pow_nonneg (inv_nonneg.mpr R_pos.le) _) (Real.exp_pos _).le
    rw [continuation_succ]
    calc
      _ = ∫⁻ x : I,stableKernel c R half y x := by
        rw [stable_integral R_pos hc,gap_half,sub_zero]
        congr 1
        dsimp [c]
        rw [pow_succ]
        ring
      _ ≤ _ := by
        apply lintegral_mono
        intro x
        rw [stable_value]
        by_cases h : stable half y x
        · obtain ⟨ha,hu⟩ := allowed_and_stays ht h
          simpa [h,ha,c] using ih _ x hu
        · simp [h]

def normalized (n : ℕ) : ℝ := (count n:ℝ)/n.factorial

private lemma initial_mass (n : ℕ) : (continuation n 1 1).toReal = normalized n := by
  rw [count_by_continuation,ENNReal.toReal_div,ENNReal.toReal_natCast,ENNReal.toReal_natCast,normalized]

/-- A uniform lower bound for the actual avoidance probabilities. -/
theorem finite_lower (n : ℕ) : R⁻¹^n ≤ normalized n := by
  have h := continuation_lower n 1 1 (show half≤1 from half.2.2)
  have he : F R half 1 = Real.exp R := by
    have hh : ¬(1:I)≤half := by change ¬(1:ℝ)≤1/2; norm_num
    simp [F,hh]
  rw [he,div_mul_cancel₀ _ (Real.exp_pos _).ne'] at h
  rw [←initial_mass]
  have hf : continuation n 1 1 ≠ ∞ := by unfold continuation; exact measure_ne_top _ _
  simpa only [ENNReal.toReal_ofReal (pow_nonneg (inv_nonneg.mpr R_pos.le) n)] using ENNReal.toReal_mono hf h

theorem finite_upper {r : ℝ} (hr : 0<r) (hR : r<R) :
    ∃ C : ℝ,0<C ∧ ∀ n,normalized n ≤ r⁻¹^n*C := by
  let δ := 2*Real.exp (r/2)-Real.exp r
  have he : Real.exp r < 4 := (Real.lt_log_iff_exp_lt (by norm_num)).mp hR
  have e : Real.exp (r/2)*Real.exp (r/2)=Real.exp r := by rw [←Real.exp_add]; congr 1; ring
  have hd : 0<δ := by
    have p := Real.exp_pos (r/2)
    have q : Real.exp (r/2)<2 := by nlinarith
    dsimp [δ]
    nlinarith [mul_pos p (sub_pos.mpr q)]
  let k := r*Real.exp r/δ
  have hk : 0<k := div_pos (mul_pos hr (Real.exp_pos _)) hd
  have hc : r*Real.exp r/k = δ := by dsimp [k]; field_simp
  let C := V k r 1 1
  have hC : 0<C := mul_pos (Real.exp_pos _) (lt_of_lt_of_le zero_lt_one (one_le_F hr.le _ _))
  refine ⟨C,hC,fun n => ?_⟩
  have h := continuation_upper hr hk hc.le n 1 1
  rw [←initial_mass]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg (inv_nonneg.mpr hr.le) _) hC.le))

/-- Bevan–Cheon–Kitaev, Conjecture 13. The exponential growth rate of the
number of actual 12–34-avoiding permutations after division by n factorial. -/
theorem bevan_cheon_kitaev_conjecture_13 :
    Filter.Tendsto (fun n : ℕ => ((count n:ℝ)/n.factorial)^((n:ℝ)⁻¹)) Filter.atTop
      (nhds (Real.log 4)⁻¹) := by
  change Filter.Tendsto (fun n : ℕ => (normalized n)^((n:ℝ)⁻¹)) Filter.atTop (nhds R⁻¹)
  apply tendsto_order.mpr
  constructor
  · intro x hx
    filter_upwards [Filter.eventually_ne_atTop 0] with n hn
    have he := Real.rpow_le_rpow (pow_nonneg (inv_nonneg.mpr R_pos.le) n) (finite_lower n)
      (show 0≤(n:ℝ)⁻¹ by positivity)
    rw [Real.pow_rpow_inv_natCast (inv_nonneg.mpr R_pos.le) hn] at he
    exact hx.trans_le he
  · intro x hx
    have px := lt_trans (inv_pos.mpr R_pos) hx
    obtain ⟨r,hrx,hrR⟩ := exists_between ((inv_lt_comm₀ px R_pos).mpr hx)
    have pr := (inv_pos.mpr px).trans hrx
    obtain ⟨C,hC,hu⟩ := finite_upper pr hrR
    have hq : r⁻¹/x<1 := (div_lt_one px).mpr ((inv_lt_comm₀ pr px).mpr hrx)
    have hconv : Filter.Tendsto (fun n : ℕ => (r⁻¹/x)^n*C) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (inv_nonneg.mpr pr.le) px.le) hq).mul_const C
    filter_upwards [hconv.eventually (Iio_mem_nhds zero_lt_one),Filter.eventually_ne_atTop 0] with n h hn
    change (r⁻¹/x)^n*C<1 at h
    rw [div_pow,div_mul_eq_mul_div,(div_lt_one (pow_pos px n))] at h
    have he := Real.rpow_lt_rpow (show 0≤normalized n from
      (pow_nonneg (inv_nonneg.mpr R_pos.le) n).trans (finite_lower n)) ((hu n).trans_lt h)
      (show 0<(n:ℝ)⁻¹ by positivity)
    rwa [Real.pow_rpow_inv_natCast px.le hn] at he

end SeparatedRises.Direct


namespace SeparatedRises

/-- In the ordinary one-line word, the two selected increasing pairs have
no intervening positions inside each pair. The middle word can be empty. -/
def separatedOccurrence {n : ℕ} (p : Equiv.Perm (Fin n)) : Prop :=
  ∃ (l m r : List ℕ) (a b c d : ℕ),
    List.ofFn (fun i => (p i).val) = l ++ a :: b :: (m ++ c :: d :: r) ∧
    a < b ∧ b < c ∧ c < d

private def scan {α : Type*} (P : α → α → List α → Prop) : List α → Prop
  | a :: b :: l => P a b l ∨ scan P (b::l)
  | _ => False

private theorem scan_suffix {α : Type*} (P : α → α → List α → Prop) (l w : List α)
    (a b : α) (h : P a b w) : scan P (l++a::b::w) := by
  induction l with
  | nil => exact Or.inl h
  | cons x l ih => cases l <;> exact Or.inr ih

private theorem scan_iff {α : Type*} (P : α → α → List α → Prop) (w : List α) :
    scan P w ↔ ∃ l a b r, w=l++a::b::r ∧ P a b r := by
  constructor
  · intro h
    induction w using List.twoStepInduction with
    | nil => exact False.elim h
    | singleton => exact False.elim h
    | cons_cons a b w _ ih =>
      rcases h with h|h
      · exact ⟨[],a,b,w,rfl,h⟩
      · obtain ⟨l,x,y,r,eq,hy⟩ := ih b h
        exact ⟨a::l,x,y,r,congrArg (List.cons a) eq,hy⟩
  · rintro ⟨l,a,b,r,rfl,h⟩
    exact scan_suffix P l r a b h

private lemma low_scan (u : ℕ) (w : List ℕ) :
    low u w ↔ scan (fun a b _ => b<a ∧ a<u) w := by
  induction w using List.twoStepInduction with
  | nil => rfl
  | singleton => rfl
  | cons_cons a b w _ ih => exact or_congr_right (a:=b<a ∧ a<u) (ih b)

private lemma bad_scan (w : List ℕ) :
    bad w ↔ scan (fun a b r => b<a ∧ low b r) w := by
  induction w using List.twoStepInduction with
  | nil => rfl
  | singleton => rfl
  | cons_cons a b w _ ih => exact or_congr_right (a:=b<a ∧ low b w) (ih b)

theorem avoids_iff_no_occurrence {n : ℕ} (p : Equiv.Perm (Fin n)) :
    Avoids p ↔ ¬separatedOccurrence p := by
  unfold Avoids
  apply not_congr
  rw [bad_scan,scan_iff]
  constructor
  · rintro ⟨q,d,c,s,hq,hcd,hl⟩
    rw [low_scan,scan_iff] at hl
    obtain ⟨m,b,a,r,hs,hab,hbc⟩ := hl
    refine ⟨r.reverse,m.reverse,q.reverse,a,b,c,d,?_,hab,hbc,hcd⟩
    have eq := congrArg List.reverse (hq.trans (by rw [hs]))
    simpa [backwards,List.append_assoc] using eq
  · rintro ⟨l,m,r,a,b,c,d,eq,hab,hbc,hcd⟩
    refine ⟨r.reverse,d,c,m.reverse++b::a::l.reverse,?_,hcd,?_⟩
    · unfold backwards
      rw [eq]
      simp [List.append_assoc]
    · rw [low_scan,scan_iff]
      exact ⟨m.reverse,b,a,l.reverse,rfl,hab,hbc⟩

theorem explicit_growth :
    Filter.Tendsto (fun n : ℕ =>
      ((Nat.card {p : Equiv.Perm (Fin n) // ¬separatedOccurrence p} : ℝ) /
        n.factorial)^((n:ℝ)⁻¹))
    Filter.atTop (nhds (Real.log 4)⁻¹) := by
  have h (n : ℕ) : Nat.card {p : Equiv.Perm (Fin n) // ¬separatedOccurrence p} = count n :=
    Nat.card_congr (Equiv.subtypeEquivRight fun p => (avoids_iff_no_occurrence p).symm)
  simpa only [h] using Direct.bevan_cheon_kitaev_conjecture_13

end SeparatedRises

theorem OMA.solution : type_of% @OMA.S_bevan_cheon_kitaev_separated_rises_growth_rate.main := SeparatedRises.explicit_growth
