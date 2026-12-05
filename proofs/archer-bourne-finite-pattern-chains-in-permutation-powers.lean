import OMAStatements.S_archer_bourne_finite_pattern_chains_in_permutation_powers
import Mathlib

/-! # Counting arbitrary finite pattern-and-power chains in 312/321-avoiding permutations. Hrishikesh Huilgolkar, with AI assistance. The first two sections adapt Apache-2.0 code from the-omega-institute/trureturing, commit 7b64cef0618d670686d1dcafdc47236cb7a8b312. Source paths and changelog are documented alongside the modular release in THIRD-PARTY.md. Original geometry and decomposition are credited there. -/

section

-- Adapted from the-omega-institute/trureturing (Apache-2.0), commit
-- 7b64cef0618d670686d1dcafdc47236cb7a8b312. See THIRD-PARTY.md.
/- GID: D5/S3/ConceptDynamics/PatternAvoidance/RotationSumPowerPatternAvoidance
   generality: G
   mirror-B: D5/B/S3/ConceptDynamics/PatternAvoidance/RotationSumPowerPatternAvoidance
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Powered rotation sums avoid 2143 iff at most one block stays nonidentity. -/


open scoped BigOperators


namespace D5.S3.ConceptDynamics.PatternAvoidance.RotationSumPowerPatternAvoidance

abbrev Position (d : List Nat) :=
  Sigma fun i : Fin d.length => Fin (d.get i)

def rotVal (m r x : Nat) : Nat :=
  (x + r % m) % m

private lemma rotVal_lt {m r x : Nat} (hm : 0 < m) : rotVal m r x < m := by
  exact Nat.mod_lt _ hm

lemma rotVal_eq_of_lt_cut {m r x : Nat} (hm : 0 < m) (_hx : x < m)
    (hcut : x < m - r % m) : rotVal m r x = x + r % m := by
  unfold rotVal
  rw [Nat.mod_eq_of_lt]
  have hk := Nat.mod_lt r hm
  omega

lemma rotVal_eq_of_cut_le {m r x : Nat} (hm : 0 < m) (hx : x < m)
    (hcut : m - r % m <= x) : rotVal m r x = x + r % m - m := by
  unfold rotVal
  have hk := Nat.mod_lt r hm
  have hge : m <= x + r % m := by omega
  rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt]
  omega


def Before {d : List Nat} (p q : Position d) : Prop :=
  p.1.val < q.1.val ∨ (p.1.val = q.1.val ∧ p.2.val < q.2.val)

def rotationSumPower (d : List Nat) (r : Nat) (p : Position d) : Position d :=
  ⟨p.1, ⟨rotVal (d.get p.1) r p.2.val,
    rotVal_lt (Nat.zero_lt_of_lt p.2.isLt)⟩⟩


private lemma rotVal_add (m r s x : Nat) :
    rotVal m (r + s) x = rotVal m r (rotVal m s x) := by
  unfold rotVal
  calc
    (x + (r + s) % m) % m = (x + (r + s)) % m := Nat.add_mod_mod x (r + s) m
    _ = (x + s + r) % m := by rw [Nat.add_comm r s, ← Nat.add_assoc]
    _ = ((x + s) % m + r) % m := (Nat.mod_add_mod (x + s) m r).symm
    _ = ((x + s % m) % m + r) % m := by rw [Nat.add_mod_mod]
    _ = ((x + s % m) % m + r % m) % m :=
      (Nat.add_mod_mod ((x + s % m) % m) r m).symm

private lemma rotationSumPower_add (d : List Nat) (r s : Nat) (p : Position d) :
    rotationSumPower d (r + s) p =
      rotationSumPower d r (rotationSumPower d s p) := by
  rcases p with ⟨i, x⟩
  change (⟨i, ⟨rotVal (d.get i) (r + s) x.val, _⟩⟩ : Position d) =
    ⟨i, ⟨rotVal (d.get i) r (rotVal (d.get i) s x.val), _⟩⟩
  refine Sigma.ext rfl (heq_of_eq ?_)
  apply Fin.ext
  exact rotVal_add (d.get i) r s x.val

/-- The direct sum of the cyclic rotations `epsilon_m = (2, 3, ..., m, 1)`, flattened
to the canonical finite interval. -/
def rotationSumPerm (d : List Nat) :
    Equiv.Perm (Fin (∑ i : Fin d.length, d.get i)) :=
  let e := @finSigmaFinEquiv d.length (fun i => d.get i)
  (e.symm.trans (Equiv.Perm.sigmaCongrRight fun i => finRotate (d.get i))).trans e

private lemma taggedRotation_apply (d : List Nat) (p : Position d) :
    (Equiv.Perm.sigmaCongrRight fun i => finRotate (d.get i)) p =
      rotationSumPower d 1 p := by
  rcases p with ⟨i, x⟩
  change (⟨i, finRotate (d.get i) x⟩ : Position d) =
    ⟨i, ⟨rotVal (d.get i) 1 x.val, rotVal_lt (Nat.zero_lt_of_lt x.isLt)⟩⟩
  refine Sigma.ext rfl (heq_of_eq ?_)
  apply Fin.ext
  simp [rotVal, finRotate_apply, Fin.add_def]

private lemma rotationSumPerm_apply_flatten (d : List Nat) (p : Position d) :
    rotationSumPerm d ((@finSigmaFinEquiv d.length (fun i => d.get i)) p) =
      (@finSigmaFinEquiv d.length (fun i => d.get i)) (rotationSumPower d 1 p) := by
  simp only [rotationSumPerm, Equiv.trans_apply, Equiv.symm_apply_apply]
  exact congrArg _ (taggedRotation_apply d p)

lemma rotationSumPerm_pow_apply_flatten (d : List Nat) (r : Nat) (p : Position d) :
    (rotationSumPerm d ^ r) ((@finSigmaFinEquiv d.length (fun i => d.get i)) p) =
      (@finSigmaFinEquiv d.length (fun i => d.get i)) (rotationSumPower d r p) := by
  induction r with
  | zero =>
      rcases p with ⟨i, x⟩
      simp only [pow_zero, Equiv.Perm.one_apply]
      apply congrArg (@finSigmaFinEquiv d.length (fun i => d.get i))
      change (⟨i, x⟩ : Position d) =
        ⟨i, ⟨rotVal (d.get i) 0 x.val, rotVal_lt (Nat.zero_lt_of_lt x.isLt)⟩⟩
      refine Sigma.ext rfl (heq_of_eq ?_)
      apply Fin.ext
      simp only [rotVal, Nat.zero_mod, Nat.add_zero]
      exact (Nat.mod_eq_of_lt x.isLt).symm
  | succ r ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, rotationSumPerm_apply_flatten]
      apply congrArg _
      calc
        rotationSumPower d 1 (rotationSumPower d r p) =
            rotationSumPower d (1 + r) p := (rotationSumPower_add d 1 r p).symm
        _ = rotationSumPower d r.succ p := by rw [Nat.one_add]

private def blockOffset (d : List Nat) (k : Nat) : Nat :=
  ∑ x ∈ Finset.range k, d.getD x 0

private lemma finSigmaFinEquiv_val (d : List Nat) (p : Position d) :
    ((@finSigmaFinEquiv d.length (fun i => d.get i)) p : Nat) =
      blockOffset d p.1.val + p.2.val := by
  rw [finSigmaFinEquiv_apply]
  simp only [blockOffset]
  rw [← Fin.sum_univ_eq_sum_range (fun x => d.getD x 0) p.1.val]
  congr 1
  apply Finset.sum_congr rfl
  intro k _hk
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (k.isLt.trans p.1.isLt)]
  simp only [Option.getD_some, List.get_eq_getElem]
  rfl

private lemma blockOffset_succ (d : List Nat) (k : Nat) :
    blockOffset d (k + 1) = blockOffset d k + d.getD k 0 := by
  simp [blockOffset, Finset.sum_range_succ]

private lemma blockOffset_add_block_le {d : List Nat} {i j : Fin d.length}
    (hij : i.val < j.val) :
    blockOffset d i.val + d.get i ≤ blockOffset d j.val := by
  have hi : d.getD i.val 0 = d.get i := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.isLt]
    simp [List.get_eq_getElem]
  have hfirst : blockOffset d i.val + d.get i = blockOffset d (i.val + 1) := by
    rw [blockOffset_succ, hi]
  have hle : i.val + 1 ≤ j.val := by omega
  have hs := Finset.sum_range_add_sum_Ico (fun x => d.getD x 0) hle
  change blockOffset d (i.val + 1) +
    (∑ k ∈ Finset.Ico (i.val + 1) j.val, d.getD k 0) = blockOffset d j.val at hs
  rw [hfirst, ← hs]
  exact Nat.le_add_right _ _

lemma before_iff_fin_lt {d : List Nat} (p q : Position d) :
    Before p q ↔
      (@finSigmaFinEquiv d.length (fun i => d.get i)) p <
        (@finSigmaFinEquiv d.length (fun i => d.get i)) q := by
  rcases p with ⟨i, x⟩
  rcases q with ⟨j, y⟩
  change (i.val < j.val ∨ (i.val = j.val ∧ x.val < y.val)) ↔ _
  rw [Fin.lt_def, finSigmaFinEquiv_val, finSigmaFinEquiv_val]
  dsimp only
  constructor
  · rintro (hij | ⟨hij, hxy⟩)
    · have hbound := blockOffset_add_block_le hij
      have hxLt : x.val < d.get i := x.isLt
      omega
    · have hidx : i = j := Fin.ext hij
      subst j
      omega
  · intro hlt
    by_cases hij : i.val < j.val
    · exact Or.inl hij
    by_cases hji : j.val < i.val
    · have hbound := blockOffset_add_block_le hji
      have hyLt : y.val < d.get j := y.isLt
      omega
    · right
      have hidx : i = j := Fin.ext (by omega)
      subst j
      exact ⟨rfl, by omega⟩


end D5.S3.ConceptDynamics.PatternAvoidance.RotationSumPowerPatternAvoidance

end

section

-- Adapted from the-omega-institute/trureturing, Apache-2.0, commit
-- 7b64cef0618d670686d1dcafdc47236cb7a8b312. See THIRD-PARTY.md.
/- GID: D5/S3/ConceptDynamics/PatternAvoidance/ArcherBourneDecomposition
   generality: G
   mirror-B: D5/B/S3/ConceptDynamics/PatternAvoidance/ArcherBourneDecomposition
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The 312/321 avoiders are exactly the rotation sums indexed by compositions. -/


open scoped BigOperators


namespace D5.S1.Words.Patterns.DerangementRatioNonconvergence
/-- Pattern containment preserves the relative order of values at embedded positions. -/
def Contains {k n : ℕ} (σ : Equiv.Perm (Fin k)) (π : Equiv.Perm (Fin n)) : Prop :=
  ∃ f : Fin k ↪o Fin n, ∀ i j, σ i < σ j ↔ π (f i) < π (f j)
end D5.S1.Words.Patterns.DerangementRatioNonconvergence

namespace D5.S3.ConceptDynamics.PatternAvoidance.ArcherBourneDecomposition

open D5.S1.Words.Patterns.DerangementRatioNonconvergence
open D5.S3.ConceptDynamics.PatternAvoidance.RotationSumPowerPatternAvoidance

/-- The permutation pattern `312`, in zero-based value notation `[2, 0, 1]`. -/
noncomputable def pattern312 : Equiv.Perm (Fin 3) :=
  Equiv.ofBijective (fun i : Fin 3 => ![2, 0, 1] i) (by decide)

/-- The permutation pattern `321`, in zero-based value notation `[2, 1, 0]`. -/
noncomputable def pattern321 : Equiv.Perm (Fin 3) :=
  Equiv.ofBijective (fun i : Fin 3 => ![2, 1, 0] i) (by decide)

/-- Avoidance of `312`, specialized from the frozen generic pattern-containment predicate. -/
def Avoids312 {n : Nat} (pi : Equiv.Perm (Fin n)) : Prop := ¬Contains pattern312 pi

/-- Avoidance of `321`, specialized from the frozen generic pattern-containment predicate. -/
def Avoids321 {n : Nat} (pi : Equiv.Perm (Fin n)) : Prop := ¬Contains pattern321 pi

private lemma contains312_iff {n : Nat} (pi : Equiv.Perm (Fin n)) :
    Contains pattern312 pi <->
      exists a b c, a < b /\ b < c /\ pi b < pi c /\ pi c < pi a := by
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨f 0, f 1, f 2, f.strictMono (by decide), f.strictMono (by decide), ?_, ?_⟩
    · exact (hf 1 2).mp (by decide)
    · exact (hf 2 0).mp (by decide)
  · rintro ⟨a, b, c, hab, hbc, hbcv, hcav⟩
    refine ⟨OrderEmbedding.ofStrictMono ![a, b, c] (by
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        simp_all only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero,
          Fin.reduceFinMk, Matrix.cons_val] <;> omega), ?_⟩
    intro i j
    change pattern312 i < pattern312 j <->
      pi (![a, b, c] i) < pi (![a, b, c] j)
    fin_cases i <;> fin_cases j <;>
      simp [pattern312] <;> omega

private lemma contains321_iff {n : Nat} (pi : Equiv.Perm (Fin n)) :
    Contains pattern321 pi <->
      exists a b c, a < b /\ b < c /\ pi c < pi b /\ pi b < pi a := by
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨f 0, f 1, f 2, f.strictMono (by decide), f.strictMono (by decide), ?_, ?_⟩
    · exact (hf 2 1).mp (by decide)
    · exact (hf 1 0).mp (by decide)
  · rintro ⟨a, b, c, hab, hbc, hcbv, hbav⟩
    refine ⟨OrderEmbedding.ofStrictMono ![a, b, c] (by
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        simp_all only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero,
          Fin.reduceFinMk, Matrix.cons_val] <;> omega), ?_⟩
    intro i j
    change pattern321 i < pattern321 j <->
      pi (![a, b, c] i) < pi (![a, b, c] j)
    fin_cases i <;> fin_cases j <;>
      simp [pattern321] <;> omega

private abbrev Position (d : List Nat) := Sigma fun i : Fin d.length => Fin (d.get i)

private abbrev Before {d : List Nat} : Position d → Position d → Prop :=
  Sigma.Lex (fun i j : Fin d.length => i < j) (fun _ x y => x < y)

private def taggedRotate (d : List Nat) (p : Position d) : Position d :=
  ⟨p.1, ⟨(p.2.val + 1) % d.get p.1, by
    exact Nat.mod_lt _ (Nat.zero_lt_of_lt p.2.isLt)⟩⟩

private lemma before_block_le {d : List Nat} {p q : Position d} (h : Before p q) :
    p.1.val ≤ q.1.val := by
  rcases h with ⟨_, _, hij⟩ | ⟨_, _, _⟩
  · exact Nat.le_of_lt hij
  · exact Nat.le_refl _

private lemma before_same_block {d : List Nat} {i : Fin d.length}
    {x y : Fin (d.get i)} (h : Before (⟨i, x⟩ : Position d) ⟨i, y⟩) : x < y := by
  rcases h with ⟨_, _, hii⟩ | ⟨_, _, hxy⟩
  · exact (lt_irrefl _ hii).elim
  · exact hxy

private lemma descent_same_block {d : List Nat} {p q : Position d}
    (hpq : Before p q)
    (hdesc : Before (taggedRotate d q) (taggedRotate d p)) :
    p.1 = q.1 := by
  apply Fin.ext
  have h₁ := before_block_le hpq
  have h₂ := before_block_le hdesc
  change q.1.val ≤ p.1.val at h₂
  omega

private lemma taggedRotate_apply (d : List Nat) (p : Position d) :
    (Equiv.Perm.sigmaCongrRight fun i => finRotate (d.get i)) p = taggedRotate d p := by
  rcases p with ⟨i, x⟩
  change (⟨i, finRotate (d.get i) x⟩ : Position d) =
    ⟨i, ⟨(x.val + 1) % d.get i, _⟩⟩
  refine Sigma.ext rfl (heq_of_eq ?_)
  apply Fin.ext
  simp [finRotate_apply, Fin.add_def]

private lemma rotationSumPerm_apply_tagged (d : List Nat) (p : Position d) :
    rotationSumPerm d ((@finSigmaFinEquiv d.length (fun i => d.get i)) p) =
      (@finSigmaFinEquiv d.length (fun i => d.get i)) (taggedRotate d p) := by
  simp only [rotationSumPerm, Equiv.trans_apply, Equiv.symm_apply_apply]
  exact congrArg _ (taggedRotate_apply d p)

private def TaggedContains312 (d : List Nat) : Prop :=
  ∃ a b c,
    Before a b ∧ Before b c ∧
    Before (taggedRotate d b) (taggedRotate d c) ∧
    Before (taggedRotate d c) (taggedRotate d a)

private def TaggedContains321 (d : List Nat) : Prop :=
  ∃ a b c,
    Before a b ∧ Before b c ∧
    Before (taggedRotate d c) (taggedRotate d b) ∧
    Before (taggedRotate d b) (taggedRotate d a)

private def blockOffset (d : List Nat) (k : Nat) : Nat :=
  ∑ x ∈ Finset.range k, d.getD x 0

private lemma blockOffset_succ (d : List Nat) (k : Nat) :
    blockOffset d (k + 1) = blockOffset d k + d.getD k 0 := by
  simp [blockOffset, Finset.sum_range_succ]

private lemma finSigmaFinEquiv_val (d : List Nat) (p : Position d) :
    ((@finSigmaFinEquiv d.length (fun i => d.get i)) p : Nat) =
      blockOffset d p.1.val + p.2.val := by
  rw [finSigmaFinEquiv_apply]
  simp only [blockOffset]
  rw [← Fin.sum_univ_eq_sum_range (fun x => d.getD x 0) p.1.val]
  congr 1
  apply Finset.sum_congr rfl
  intro k _hk
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (k.isLt.trans p.1.isLt)]
  simp only [Option.getD_some, List.get_eq_getElem]
  rfl

private lemma blockOffset_add_block_le {d : List Nat} {i j : Fin d.length}
    (hij : i.val < j.val) :
    blockOffset d i.val + d.get i ≤ blockOffset d j.val := by
  have hi : d.getD i.val 0 = d.get i := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.isLt]
    simp [List.get_eq_getElem]
  have hfirst : blockOffset d i.val + d.get i = blockOffset d (i.val + 1) := by
    rw [blockOffset_succ, hi]
  have hle : i.val + 1 ≤ j.val := by omega
  have hs := Finset.sum_range_add_sum_Ico (fun x => d.getD x 0) hle
  change blockOffset d (i.val + 1) +
    (∑ k ∈ Finset.Ico (i.val + 1) j.val, d.getD k 0) = blockOffset d j.val at hs
  rw [hfirst, ← hs]
  exact Nat.le_add_right _ _

private lemma before_iff_fin_lt {d : List Nat} (p q : Position d) :
    Before p q ↔
      (@finSigmaFinEquiv d.length (fun i => d.get i)) p <
        (@finSigmaFinEquiv d.length (fun i => d.get i)) q := by
  rcases p with ⟨i, x⟩
  rcases q with ⟨j, y⟩
  change Sigma.Lex (fun i j : Fin d.length => i < j)
      (fun i (x y : Fin (d.get i)) => x < y)
      ⟨i, x⟩ ⟨j, y⟩ ↔ _
  change _ ↔
    ((@finSigmaFinEquiv d.length (fun i => d.get i)) ⟨i, x⟩ : Nat) <
      ((@finSigmaFinEquiv d.length (fun i => d.get i)) ⟨j, y⟩ : Nat)
  rw [finSigmaFinEquiv_val, finSigmaFinEquiv_val]
  simp only [Fin.lt_def]
  constructor
  · intro h
    rcases h with ⟨x, y, hij⟩ | ⟨x, y, hxy⟩
    · have hbound := blockOffset_add_block_le hij
      have hxLt : x.val < d.get _ := x.isLt
      omega
    · omega
  · intro hlt
    by_cases hij : i < j
    · exact Sigma.Lex.left _ _ hij
    by_cases hji : j < i
    · have hbound := blockOffset_add_block_le hji
      have hyLt : y.val < d.get j := y.isLt
      omega
    · have hidx : i = j := Fin.ext (by omega)
      subst j
      exact Sigma.Lex.right _ _ (by omega)

private lemma contains312_iff_tagged {d : List Nat} :
    Contains pattern312 (rotationSumPerm d) ↔ TaggedContains312 d := by
  rw [contains312_iff]
  let flatten := @finSigmaFinEquiv d.length (fun i => d.get i)
  constructor
  · rintro ⟨a, b, c, hab, hbc, hbcv, hcav⟩
    let pa := flatten.symm a
    let pb := flatten.symm b
    let pc := flatten.symm c
    refine ⟨pa, pb, pc, ?_, ?_, ?_, ?_⟩
    · apply (before_iff_fin_lt pa pb).mpr
      simpa [pa, pb, flatten] using hab
    · apply (before_iff_fin_lt pb pc).mpr
      simpa [pb, pc, flatten] using hbc
    · apply (before_iff_fin_lt (taggedRotate d pb) (taggedRotate d pc)).mpr
      rw [← rotationSumPerm_apply_tagged, ← rotationSumPerm_apply_tagged]
      simpa [pa, pb, pc, flatten] using hbcv
    · apply (before_iff_fin_lt (taggedRotate d pc) (taggedRotate d pa)).mpr
      rw [← rotationSumPerm_apply_tagged, ← rotationSumPerm_apply_tagged]
      simpa [pa, pb, pc, flatten] using hcav
  · rintro ⟨a, b, c, hab, hbc, hbcv, hcav⟩
    refine ⟨flatten a, flatten b, flatten c, ?_, ?_, ?_, ?_⟩
    · exact (before_iff_fin_lt a b).mp hab
    · exact (before_iff_fin_lt b c).mp hbc
    · rw [rotationSumPerm_apply_tagged, rotationSumPerm_apply_tagged]
      exact (before_iff_fin_lt (taggedRotate d b) (taggedRotate d c)).mp hbcv
    · rw [rotationSumPerm_apply_tagged, rotationSumPerm_apply_tagged]
      exact (before_iff_fin_lt (taggedRotate d c) (taggedRotate d a)).mp hcav

private lemma contains321_iff_tagged {d : List Nat} :
    Contains pattern321 (rotationSumPerm d) ↔ TaggedContains321 d := by
  rw [contains321_iff]
  let flatten := @finSigmaFinEquiv d.length (fun i => d.get i)
  constructor
  · rintro ⟨a, b, c, hab, hbc, hcbv, hbav⟩
    let pa := flatten.symm a
    let pb := flatten.symm b
    let pc := flatten.symm c
    refine ⟨pa, pb, pc, ?_, ?_, ?_, ?_⟩
    · apply (before_iff_fin_lt pa pb).mpr
      simpa [pa, pb, flatten] using hab
    · apply (before_iff_fin_lt pb pc).mpr
      simpa [pb, pc, flatten] using hbc
    · apply (before_iff_fin_lt (taggedRotate d pc) (taggedRotate d pb)).mpr
      rw [← rotationSumPerm_apply_tagged, ← rotationSumPerm_apply_tagged]
      simpa [pa, pb, pc, flatten] using hcbv
    · apply (before_iff_fin_lt (taggedRotate d pb) (taggedRotate d pa)).mpr
      rw [← rotationSumPerm_apply_tagged, ← rotationSumPerm_apply_tagged]
      simpa [pa, pb, pc, flatten] using hbav
  · rintro ⟨a, b, c, hab, hbc, hcbv, hbav⟩
    refine ⟨flatten a, flatten b, flatten c, ?_, ?_, ?_, ?_⟩
    · exact (before_iff_fin_lt a b).mp hab
    · exact (before_iff_fin_lt b c).mp hbc
    · rw [rotationSumPerm_apply_tagged, rotationSumPerm_apply_tagged]
      exact (before_iff_fin_lt (taggedRotate d c) (taggedRotate d b)).mp hcbv
    · rw [rotationSumPerm_apply_tagged, rotationSumPerm_apply_tagged]
      exact (before_iff_fin_lt (taggedRotate d b) (taggedRotate d a)).mp hbav

private lemma no312_mod_succ {m : Nat} (_hm : 0 < m)
    {x y z : Nat} (hx : x < m) (hy : y < m) (hz : z < m)
    (hxy : x < y) (hyz : y < z)
    (hyzv : (y + 1) % m < (z + 1) % m)
    (hxzv : (z + 1) % m < (x + 1) % m) : False := by
  have hxle : x + 1 ≤ m := by omega
  by_cases hxc : x + 1 < m
  · have hxm : (x + 1) % m = x + 1 := Nat.mod_eq_of_lt hxc
    by_cases hzc : z + 1 < m
    · have hzm : (z + 1) % m = z + 1 := Nat.mod_eq_of_lt hzc
      omega
    · have hzeq : z + 1 = m := by omega
      have hzm : (z + 1) % m = 0 := by simp [hzeq]
      omega
  · have hxeq : x + 1 = m := by omega
    omega

private lemma no321_mod_succ {m : Nat} (_hm : 0 < m)
    {x y z : Nat} (hx : x < m) (hy : y < m) (hz : z < m)
    (hxy : x < y) (hyz : y < z)
    (hyxv : (y + 1) % m < (x + 1) % m)
    (_hzyv : (z + 1) % m < (y + 1) % m) : False := by
  have hxle : x + 1 ≤ m := by omega
  by_cases hxc : x + 1 < m
  · have hxm : (x + 1) % m = x + 1 := Nat.mod_eq_of_lt hxc
    by_cases hyc : y + 1 < m
    · have hym : (y + 1) % m = y + 1 := Nat.mod_eq_of_lt hyc
      omega
    · have hyeq : y + 1 = m := by omega
      have hym : (y + 1) % m = 0 := by simp [hyeq]
      omega
  · have hxeq : x + 1 = m := by omega
    omega

private lemma tagged_no_312 {d : List Nat} (hpos : ∀ i : Fin d.length, 0 < d.get i) :
    ¬TaggedContains312 d := by
  rintro ⟨a, b, c, hab, hbc, hbcv, hcav⟩
  have hac : Before a c := _root_.trans hab hbc
  have hac_same : a.1 = c.1 := descent_same_block hac hcav
  have hab_same : a.1 = b.1 := by
    apply Fin.ext
    have h₁ := before_block_le hab
    have h₂ := before_block_le hbc
    have hEq := congrArg Fin.val hac_same
    omega
  rcases a with ⟨i, x⟩
  rcases b with ⟨j, y⟩
  rcases c with ⟨k, z⟩
  have hij : i = j := Fin.ext (congrArg Fin.val hab_same)
  have hik : i = k := Fin.ext (congrArg Fin.val hac_same)
  subst j
  subst k
  have hxy : x.val < y.val := by simpa only [Fin.lt_def] using before_same_block hab
  have hyz : y.val < z.val := by simpa only [Fin.lt_def] using before_same_block hbc
  have hyzv : (y.val + 1) % d.get i < (z.val + 1) % d.get i := by
    simpa only [Fin.lt_def] using before_same_block hbcv
  have hxzv : (z.val + 1) % d.get i < (x.val + 1) % d.get i := by
    simpa only [Fin.lt_def] using before_same_block hcav
  exact no312_mod_succ (hpos i) x.isLt y.isLt z.isLt hxy hyz hyzv hxzv

private lemma tagged_no_321 {d : List Nat} (hpos : ∀ i : Fin d.length, 0 < d.get i) :
    ¬TaggedContains321 d := by
  rintro ⟨a, b, c, hab, hbc, hcbv, hbav⟩
  have hab_same : a.1 = b.1 := descent_same_block hab hbav
  have hbc_same : b.1 = c.1 := descent_same_block hbc hcbv
  rcases a with ⟨i, x⟩
  rcases b with ⟨j, y⟩
  rcases c with ⟨k, z⟩
  have hij : i = j := Fin.ext (congrArg Fin.val hab_same)
  have hjk : j = k := Fin.ext (congrArg Fin.val hbc_same)
  subst j
  subst k
  have hxy : x.val < y.val := by simpa only [Fin.lt_def] using before_same_block hab
  have hyz : y.val < z.val := by simpa only [Fin.lt_def] using before_same_block hbc
  have hyxv : (y.val + 1) % d.get i < (x.val + 1) % d.get i := by
    simpa only [Fin.lt_def] using before_same_block hbav
  have hzyv : (z.val + 1) % d.get i < (y.val + 1) % d.get i := by
    simpa only [Fin.lt_def] using before_same_block hcbv
  exact no321_mod_succ (hpos i) x.isLt y.isLt z.isLt hxy hyz hyxv hzyv

/-- Every positive direct sum of cyclic rotations avoids both `312` and `321`. -/
theorem rotationSumPerm_avoids_312_321
    {d : List Nat} (hpos : ∀ i : Fin d.length, 0 < d.get i) :
    Avoids312 (rotationSumPerm d) ∧ Avoids321 (rotationSumPerm d) := by
  constructor
  · rw [Avoids312, contains312_iff_tagged]
    exact tagged_no_312 hpos
  · rw [Avoids321, contains321_iff_tagged]
    exact tagged_no_321 hpos

theorem composition_index_sum {n : Nat} (c : Composition n) :
    (∑ i : Fin c.blocks.length, c.blocks.get i) = n := by
  change (∑ i : Fin c.length, c.blocksFun i) = n
  exact c.sum_blocksFun

/-- The frozen list-level rotation sum, transported along a composition's sum equation. -/
def rotationSumComposition {n : Nat} (c : Composition n) : Equiv.Perm (Fin n) :=
  (finCongr (composition_index_sum c)).permCongr (rotationSumPerm c.blocks)

private lemma contains_finCongr_permCongr_iff {k m n : Nat} (h : m = n)
    (sigma : Equiv.Perm (Fin k)) (pi : Equiv.Perm (Fin m)) :
    Contains sigma ((finCongr h).permCongr pi) ↔ Contains sigma pi := by
  subst n
  have hpi : (finCongr rfl).permCongr pi = pi := by
    ext x
    rfl
  rw [hpi]

private lemma contains_rotationSumComposition_iff {k n : Nat}
    (sigma : Equiv.Perm (Fin k)) (c : Composition n) :
    Contains sigma (rotationSumComposition c) ↔ Contains sigma (rotationSumPerm c.blocks) := by
  exact contains_finCongr_permCongr_iff (composition_index_sum c) sigma _

/-- Every composition indexes a permutation avoiding both `312` and `321`. -/
theorem rotationSumComposition_avoids_312_321 {n : Nat} (c : Composition n) :
    Avoids312 (rotationSumComposition c) ∧ Avoids321 (rotationSumComposition c) := by
  have hpos : ∀ i : Fin c.blocks.length, 0 < c.blocks.get i :=
    fun i => c.blocks_pos (List.get_mem c.blocks i)
  have h := rotationSumPerm_avoids_312_321 hpos
  simpa only [Avoids312, Avoids321, contains_rotationSumComposition_iff] using h

private lemma blockOffset_eq_sizeUpTo {n : Nat} (c : Composition n) (k : Nat)
    (hk : k ≤ c.length) : blockOffset c.blocks k = c.sizeUpTo k := by
  induction k with
  | zero => simp [blockOffset, Composition.sizeUpTo]
  | succ k ih =>
      have hklt : k < c.length := by omega
      rw [blockOffset_succ, c.sizeUpTo_succ hklt, ih hklt.le]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hklt]
      simp only [Option.getD_some]

private lemma composition_flatten_eq_blocksFinEquiv {n : Nat} (c : Composition n) :
    (@finSigmaFinEquiv c.blocks.length (fun i => c.blocks.get i)).trans
      (finCongr (composition_index_sum c)) = c.blocksFinEquiv := by
  apply Equiv.ext
  intro p
  apply Fin.ext
  simp only [Equiv.trans_apply, finCongr_apply, Fin.val_cast,
    Composition.blocksFinEquiv]
  rw [finSigmaFinEquiv_apply]
  congr 1
  rw [← blockOffset_eq_sizeUpTo c p.1.val p.1.isLt.le]
  simp only [blockOffset]
  rw [← Fin.sum_univ_eq_sum_range (fun x => c.blocks.getD x 0) p.1.val]
  apply Finset.sum_congr rfl
  intro k _hk
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (k.isLt.trans p.1.isLt)]
  simp only [Option.getD_some, List.get_eq_getElem]
  rfl

private lemma rotationSumComposition_eq_blocksFinEquiv {n : Nat} (c : Composition n) :
    rotationSumComposition c =
      (c.blocksFinEquiv.symm.trans
        (Equiv.Perm.sigmaCongrRight fun i => finRotate (c.blocksFun i))).trans
        c.blocksFinEquiv := by
  let flatten := @finSigmaFinEquiv c.blocks.length (fun i => c.blocks.get i)
  let cast := finCongr (composition_index_sum c)
  let rotate := Equiv.Perm.sigmaCongrRight fun i => finRotate (c.blocks.get i)
  have he : flatten.trans cast = c.blocksFinEquiv :=
    composition_flatten_eq_blocksFinEquiv c
  have htransport : rotationSumComposition c = (flatten.trans cast).permCongr rotate := by
    ext x
    rfl
  calc
    rotationSumComposition c = (flatten.trans cast).permCongr rotate := htransport
    _ = c.blocksFinEquiv.permCongr rotate := congrArg (fun e => e.permCongr rotate) he
    _ = _ := rfl

private lemma rotationSumComposition_apply_blocksFinEquiv {n : Nat} (c : Composition n)
    (p : Sigma fun i : Fin c.length => Fin (c.blocksFun i)) :
    rotationSumComposition c (c.blocksFinEquiv p) =
      c.blocksFinEquiv ⟨p.1, finRotate (c.blocksFun p.1) p.2⟩ := by
  rw [rotationSumComposition_eq_blocksFinEquiv]
  simp

private lemma blocksFinEquiv_val {n : Nat} (c : Composition n)
    (p : Sigma fun i : Fin c.length => Fin (c.blocksFun i)) :
    (c.blocksFinEquiv p).val = c.sizeUpTo p.1.val + p.2.val := by
  exact c.coe_embedding p.1 p.2

private lemma prefix_lt_suffix {n : Nat} [NeZero n]
    {pi : Equiv.Perm (Fin n)} {z a b : Fin n}
    (hz : pi z = 0) (h312 : Avoids312 pi) (ha : a ≤ z) (hb : z < b) :
    pi a < pi b := by
  have hpb_ne : pi b ≠ 0 := by
    intro hpb
    have hbz : b = z := pi.injective (hpb.trans hz.symm)
    exact hb.ne hbz.symm
  rcases ha.eq_or_lt with rfl | haz
  · rw [hz]
    exact Fin.pos_iff_ne_zero.mpr hpb_ne
  · by_contra hnot
    have hp_ne : pi b ≠ pi a := by
      intro hp
      have hba : b = a := pi.injective hp
      subst b
      exact (not_lt_of_ge ha) hb
    have hba : pi b < pi a := lt_of_le_of_ne (not_lt.mp hnot) hp_ne
    have hzb : pi z < pi b := by
      rw [hz]
      exact Fin.pos_iff_ne_zero.mpr hpb_ne
    exact h312 ((contains312_iff pi).mpr ⟨a, z, b, haz, hb, hzb, hba⟩)

private lemma prefix_maps_prefix {n : Nat} [NeZero n]
    {pi : Equiv.Perm (Fin n)} {z a : Fin n}
    (hz : pi z = 0) (h312 : Avoids312 pi) (ha : a ≤ z) :
    pi a ≤ z := by
  classical
  let s : Finset (Fin n) := Finset.Iic z
  by_contra hnot
  have hza : z < pi a := lt_of_not_ge hnot
  have hmem : pi a ∈ s.image pi := by
    apply Finset.mem_image.mpr
    exact ⟨a, by simpa [s], rfl⟩
  have hnot_image_subset : ¬s.image pi ⊆ s := by
    intro hsub
    have := hsub hmem
    exact (not_le_of_gt hza) (by simpa [s] using this)
  have hcard : (s.image pi).card = s.card := Finset.card_image_of_injective s pi.injective
  have hnot_subset_image : ¬s ⊆ s.image pi := by
    intro hsub
    have heq : s = s.image pi :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hcard])
    apply hnot_image_subset
    rw [← heq]
  obtain ⟨x, hxs, hxnot⟩ := Finset.not_subset.mp hnot_subset_image
  obtain ⟨b, rfl⟩ := pi.surjective x
  have hzb : z < b := by
    by_contra hb
    apply hxnot
    exact Finset.mem_image.mpr ⟨b, by simpa [s] using not_lt.mp hb, rfl⟩
  have hab := prefix_lt_suffix hz h312 ha hzb
  have hpbz : pi b ≤ z := by simpa [s] using hxs
  exact (not_lt_of_ge hpbz) (hza.trans hab)

private lemma prefix_strictMono {n : Nat} [NeZero n]
    {pi : Equiv.Perm (Fin n)} {z a b : Fin n}
    (hz : pi z = 0) (h321 : Avoids321 pi) (_ha : a < z) (hb : b < z) (hab : a < b) :
    pi a < pi b := by
  by_contra hnot
  have hp_ne : pi b ≠ pi a := by
    intro hp
    exact hab.ne (pi.injective hp).symm
  have hba : pi b < pi a := lt_of_le_of_ne (not_lt.mp hnot) hp_ne
  have hpb_ne : pi b ≠ 0 := by
    intro hpb
    exact hb.ne (pi.injective (hpb.trans hz.symm))
  have hzb : pi z < pi b := by
    rw [hz]
    exact Fin.pos_iff_ne_zero.mpr hpb_ne
  exact h321 ((contains321_iff pi).mpr ⟨a, b, z, hab, hb, hzb, hba⟩)

private lemma prefix_apply {n : Nat} [NeZero n]
    {pi : Equiv.Perm (Fin n)} {z a : Fin n}
    (hz : pi z = 0) (h312 : Avoids312 pi) (h321 : Avoids321 pi) (ha : a < z) :
    (pi a).val = a.val + 1 := by
  let pos : Fin z.val → Fin n := fun i => ⟨i.val, i.isLt.trans z.isLt⟩
  have pos_lt (i : Fin z.val) : pos i < z := by
    exact i.isLt
  have image_ne_zero (i : Fin z.val) : pi (pos i) ≠ 0 := by
    intro hi
    exact (pos_lt i).ne (pi.injective (hi.trans hz.symm))
  let g : Fin z.val → Fin z.val := fun i =>
    ⟨(pi (pos i)).val - 1, by
      have hmap := prefix_maps_prefix hz h312 (pos_lt i).le
      have hpos := Fin.pos_iff_ne_zero.mpr (image_ne_zero i)
      have hmap' : (pi (pos i)).val ≤ z.val := hmap
      have hpos' : 0 < (pi (pos i)).val := hpos
      omega⟩
  have hg : StrictMono g := by
    intro i j hij
    have hpi := prefix_strictMono hz h321 (pos_lt i) (pos_lt j) hij
    have hi := Fin.pos_iff_ne_zero.mpr (image_ne_zero i)
    have hj := Fin.pos_iff_ne_zero.mpr (image_ne_zero j)
    exact show (pi (pos i)).val - 1 < (pi (pos j)).val - 1 by omega
  let i : Fin z.val := ⟨a.val, ha⟩
  have hfix := congrArg Fin.val (hg.apply_eq (x := i))
  have hpositive := Fin.pos_iff_ne_zero.mpr (image_ne_zero i)
  dsimp only [g] at hfix
  have hpos_i : pos i = a := by
    apply Fin.ext
    rfl
  rw [hpos_i] at hfix hpositive
  change (pi a).val = a.val + 1
  change 0 < (pi a).val at hpositive
  change (pi a).val - 1 = a.val at hfix
  omega

private def tailEquiv {n : Nat} (z : Fin n) :
    Fin (n - (z.val + 1)) ≃ {x : Fin n // z < x} where
  toFun i := ⟨⟨z.val + 1 + i.val, by
    have hz := z.isLt
    have hi := i.isLt
    omega⟩, by
      change z.val < z.val + 1 + i.val
      omega⟩
  invFun x := ⟨x.val.val - (z.val + 1), by
    have hz := z.isLt
    have hx := x.val.isLt
    have hzx : z.val < x.val.val := x.property
    omega⟩
  left_inv i := by
    apply Fin.ext
    dsimp
    omega
  right_inv x := by
    apply Subtype.ext
    apply Fin.ext
    dsimp
    have hzx : z.val < x.val.val := x.property
    omega

private lemma tailEquiv_strictMono {n : Nat} (z : Fin n) :
    StrictMono (fun i => (tailEquiv z i).val) := by
  intro i j hij
  change z.val + 1 + i.val < z.val + 1 + j.val
  exact Nat.add_lt_add_left hij _

private lemma suffix_maps_suffix {n : Nat} [NeZero n]
    {pi : Equiv.Perm (Fin n)} {z x : Fin n}
    (hz : pi z = 0) (h312 : Avoids312 pi) (hx : z < x) :
    z < pi x := by
  classical
  by_contra hnot
  let s : Finset (Fin n) := Finset.Iic z
  have hmaps : ∀ y ∈ s, pi y ∈ s := by
    intro y hy
    have hyz : y ≤ z := by simpa [s] using hy
    simpa [s] using prefix_maps_prefix hz h312 hyz
  have hsymm : pi.symm (pi x) ∈ s :=
    Equiv.Perm.perm_symm_on_of_perm_on_finset hmaps (by
      simpa [s] using not_lt.mp hnot)
  rw [pi.symm_apply_apply] at hsymm
  exact (not_le_of_gt hx) (by simpa [s] using hsymm)

private def suffixPerm {n : Nat} (pi : Equiv.Perm (Fin n)) (z : Fin n)
    (htail : ∀ x, z < x → z < pi x) : Equiv.Perm (Fin (n - (z.val + 1))) :=
  (tailEquiv z).permCongr.symm (pi.subtypePermOfFintype htail)

private lemma suffixPerm_apply {n : Nat} (pi : Equiv.Perm (Fin n)) (z : Fin n)
    (htail : ∀ x, z < x → z < pi x) (i : Fin (n - (z.val + 1))) :
    pi (tailEquiv z i).val = (tailEquiv z (suffixPerm pi z htail i)).val := by
  have hsubtype :
      (pi.subtypePermOfFintype htail) (tailEquiv z i) =
        tailEquiv z (suffixPerm pi z htail i) := by
    change (pi.subtypePermOfFintype htail) (tailEquiv z i) =
      tailEquiv z ((tailEquiv z).permCongr.symm
        (pi.subtypePermOfFintype htail) i)
    rw [Equiv.permCongr_symm_apply, Equiv.apply_symm_apply]
  exact congrArg Subtype.val hsubtype

private lemma suffix_avoids312 {n : Nat} [NeZero n]
    {pi : Equiv.Perm (Fin n)} {z : Fin n}
    (hz : pi z = 0) (h312 : Avoids312 pi) :
    Avoids312 (suffixPerm pi z (fun _x hx => suffix_maps_suffix hz h312 hx)) := by
  intro hcontains
  let htail : ∀ x, z < x → z < pi x := fun x hx => suffix_maps_suffix hz h312 hx
  let rho := suffixPerm pi z htail
  change Contains pattern312 rho at hcontains
  rcases (contains312_iff rho).mp hcontains with ⟨a, b, c, hab, hbc, hbcv, hcav⟩
  apply h312
  apply (contains312_iff pi).mpr
  refine ⟨(tailEquiv z a).val, (tailEquiv z b).val, (tailEquiv z c).val,
    tailEquiv_strictMono z hab, tailEquiv_strictMono z hbc, ?_, ?_⟩
  · rw [suffixPerm_apply pi z htail, suffixPerm_apply pi z htail]
    exact tailEquiv_strictMono z hbcv
  · rw [suffixPerm_apply pi z htail, suffixPerm_apply pi z htail]
    exact tailEquiv_strictMono z hcav

private lemma suffix_avoids321 {n : Nat} [NeZero n]
    {pi : Equiv.Perm (Fin n)} {z : Fin n}
    (hz : pi z = 0) (h312 : Avoids312 pi) (h321 : Avoids321 pi) :
    Avoids321 (suffixPerm pi z (fun _x hx => suffix_maps_suffix hz h312 hx)) := by
  intro hcontains
  let htail : ∀ x, z < x → z < pi x := fun x hx => suffix_maps_suffix hz h312 hx
  let rho := suffixPerm pi z htail
  change Contains pattern321 rho at hcontains
  rcases (contains321_iff rho).mp hcontains with ⟨a, b, c, hab, hbc, hcbv, hbav⟩
  apply h321
  apply (contains321_iff pi).mpr
  refine ⟨(tailEquiv z a).val, (tailEquiv z b).val, (tailEquiv z c).val,
    tailEquiv_strictMono z hab, tailEquiv_strictMono z hbc, ?_, ?_⟩
  · rw [suffixPerm_apply pi z htail, suffixPerm_apply pi z htail]
    exact tailEquiv_strictMono z hcbv
  · rw [suffixPerm_apply pi z htail, suffixPerm_apply pi z htail]
    exact tailEquiv_strictMono z hbav

private theorem exists_rotationSumComposition_of_avoids :
    ∀ {n : Nat} (pi : Equiv.Perm (Fin n)),
      Avoids312 pi → Avoids321 pi →
        ∃ c : Composition n, pi = rotationSumComposition c := by
  intro n pi h312 h321
  induction n using Nat.strong_induction_on with
  | h n ih =>
      by_cases hn : n = 0
      · subst n
        exact ⟨Composition.ones 0, Subsingleton.elim _ _⟩
      · let : NeZero n := ⟨hn⟩
        let z : Fin n := pi.symm 0
        have hz : pi z = 0 := pi.apply_symm_apply 0
        let r := z.val + 1
        let m := n - r
        have hr_pos : 0 < r := by simp [r]
        have hr_le : r ≤ n := by
          dsimp [r]
          omega
        have hm_lt : m < n := by
          dsimp [m]
          omega
        let htail : ∀ x, z < x → z < pi x :=
          fun x hx => suffix_maps_suffix hz h312 hx
        let rho : Equiv.Perm (Fin m) := suffixPerm pi z htail
        have hrho312 : Avoids312 rho := by
          exact suffix_avoids312 hz h312
        have hrho321 : Avoids321 rho := by
          exact suffix_avoids321 hz h312 h321
        obtain ⟨c, hc⟩ := ih m hm_lt rho hrho312 hrho321
        have hsum : r + m = n := by
          dsimp [m]
          omega
        let d : Composition n :=
          (Composition.append (Composition.single r hr_pos) c).cast hsum
        refine ⟨d, ?_⟩
        ext x
        by_cases hx : x ≤ z
        · let i0 : Fin d.length := ⟨0, by
            exact Composition.length_pos_of_pos d (Nat.pos_of_ne_zero hn)⟩
          have hx_lt_r : x.val < r := by
            dsimp [r]
            exact Nat.lt_succ_iff.mpr hx
          let j : Fin (d.blocksFun i0) := ⟨x.val, by
            simpa [d, i0, Composition.blocksFun, Composition.cast,
              Composition.append, Composition.single] using hx_lt_r⟩
          let p : Sigma fun i : Fin d.length => Fin (d.blocksFun i) := ⟨i0, j⟩
          have hpx : d.blocksFinEquiv p = x := by
            apply Fin.ext
            rw [blocksFinEquiv_val]
            simp [d, p, i0, j,
              Composition.sizeUpTo, Composition.cast, Composition.append,
              Composition.single]
          have hsize0 : d.sizeUpTo i0.val = 0 := by
            simp [d, i0, Composition.sizeUpTo, Composition.cast,
              Composition.append, Composition.single]
          have hblock0 : d.blocksFun i0 = r := by
            rfl
          have hrotate0 :
              (finRotate (d.blocksFun i0) j).val = (x.val + 1) % r := by
            rw [finRotate_apply]
            simp [Fin.add_def, j, hblock0]
          have hrot := rotationSumComposition_apply_blocksFinEquiv d p
          calc
            (pi x).val =
                (d.blocksFinEquiv
                  ⟨p.1, finRotate (d.blocksFun p.1) p.2⟩).val := by
              rw [blocksFinEquiv_val]
              change (pi x).val = d.sizeUpTo i0.val +
                (finRotate (d.blocksFun i0) j).val
              rw [hsize0, zero_add, hrotate0]
              by_cases hxz : x = z
              · rw [hxz, hz]
                simp [r]
              · have hxz_lt : x < z := lt_of_le_of_ne hx hxz
                have hpref := prefix_apply hz h312 h321 hxz_lt
                rw [Nat.mod_eq_of_lt]
                · exact hpref
                · dsimp [r]
                  omega
            _ = (rotationSumComposition d (d.blocksFinEquiv p)).val :=
              congrArg Fin.val hrot.symm
            _ = (rotationSumComposition d x).val := by rw [hpx]
        · have hxz : z < x := lt_of_not_ge hx
          let y : Fin m := (tailEquiv z).symm ⟨x, hxz⟩
          let q : Sigma fun i : Fin c.length => Fin (c.blocksFun i) :=
            c.blocksFinEquiv.symm y
          have hdlen : d.length = c.length + 1 := by
            change (r :: c.blocks).length = c.blocks.length + 1
            simp
          let iq : Fin d.length := ⟨q.1.val + 1, by
            rw [hdlen]
            omega⟩
          let jq : Fin (d.blocksFun iq) := ⟨q.2.val, by
            simp_all [d, iq, q, Composition.blocksFun, Composition.cast,
              Composition.append, Composition.single]⟩
          let p : Sigma fun i : Fin d.length => Fin (d.blocksFun i) := ⟨iq, jq⟩
          have hsize_iq : d.sizeUpTo iq.val = r + c.sizeUpTo q.1.val := by
            simp [d, iq, q, Composition.sizeUpTo, Composition.cast,
              Composition.append, Composition.single]
          have hblock_iq : d.blocksFun iq = c.blocksFun q.1 := by
            simp [d, iq, q, Composition.blocksFun, Composition.cast,
              Composition.append, Composition.single]
          have hrotate_iq :
              (finRotate (d.blocksFun iq) jq).val =
                (finRotate (c.blocksFun q.1) q.2).val := by
            simp only [finRotate_apply]
            simp [Fin.add_def, jq, hblock_iq]
          have hqy : c.blocksFinEquiv q = y := c.blocksFinEquiv.apply_symm_apply y
          have hpx : d.blocksFinEquiv p = x := by
            apply Fin.ext
            have hqy_val := congrArg Fin.val hqy
            rw [blocksFinEquiv_val]
            rw [blocksFinEquiv_val] at hqy_val
            change d.sizeUpTo iq.val + jq.val = x.val
            rw [hsize_iq]
            have hy_val : y.val = x.val - r := by
              rfl
            have hjq : jq.val = q.2.val := rfl
            rw [hjq, Nat.add_assoc, hqy_val, hy_val]
            dsimp [r] at hxz ⊢
            omega
          have hc_apply : rho y = rotationSumComposition c y :=
            congrArg (fun e : Equiv.Perm (Fin m) => e y) hc
          have hrho := suffixPerm_apply pi z htail y
          have hyx : (tailEquiv z y).val = x :=
            congrArg Subtype.val ((tailEquiv z).apply_symm_apply ⟨x, hxz⟩)
          have hpi_tail :
              pi x = (tailEquiv z (rotationSumComposition c y)).val := by
            rw [← hyx, ← hc_apply]
            exact hrho
          have hrot := rotationSumComposition_apply_blocksFinEquiv c q
          have hblock_tail :
              c.blocksFinEquiv ⟨q.1, finRotate (c.blocksFun q.1) q.2⟩ =
                rotationSumComposition c y := by
            rw [← hrot, hqy]
          have hrot_global := rotationSumComposition_apply_blocksFinEquiv d p
          calc
            (pi x).val = (tailEquiv z (rotationSumComposition c y)).val.val :=
              congrArg Fin.val hpi_tail
            _ = (d.blocksFinEquiv
                  ⟨p.1, finRotate (d.blocksFun p.1) p.2⟩).val := by
              rw [blocksFinEquiv_val]
              have hblock_tail_val := congrArg Fin.val hblock_tail
              rw [blocksFinEquiv_val] at hblock_tail_val
              change (tailEquiv z (rotationSumComposition c y)).val.val =
                d.sizeUpTo iq.val + (finRotate (d.blocksFun iq) jq).val
              rw [hsize_iq, hrotate_iq]
              dsimp [tailEquiv, r]
              simpa [Nat.add_assoc] using
                congrArg (fun v => z.val + 1 + v) hblock_tail_val.symm
            _ = (rotationSumComposition d (d.blocksFinEquiv p)).val :=
              congrArg Fin.val hrot_global.symm
            _ = (rotationSumComposition d x).val := by rw [hpx]

private lemma finRotate_le_iff_last {m : Nat} (j : Fin m) :
    (finRotate m j).val ≤ j.val ↔ j.val + 1 = m := by
  obtain ⟨m, rfl⟩ :=
    Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_lt_of_lt j.isLt))
  have hrotate := lt_finRotate_iff_ne_last j
  constructor
  · intro hle
    have hnot : ¬j < finRotate (m + 1) j := not_lt.mpr hle
    have hlast : j = Fin.last m :=
      not_ne_iff.mp ((not_congr hrotate).mp hnot)
    have hval := congrArg Fin.val hlast
    simpa using hval
  · intro hval
    have hlast : j = Fin.last m := by
      apply Fin.ext
      simpa using hval
    have hnot : ¬j < finRotate (m + 1) j :=
      (not_congr hrotate).mpr (not_ne_iff.mpr hlast)
    exact not_lt.mp hnot

private lemma rotationSumComposition_le_iff_last {n : Nat} (c : Composition n)
    (p : Sigma fun i : Fin c.length => Fin (c.blocksFun i)) :
    rotationSumComposition c (c.blocksFinEquiv p) ≤ c.blocksFinEquiv p ↔
      p.2.val + 1 = c.blocksFun p.1 := by
  rw [rotationSumComposition_apply_blocksFinEquiv]
  rw [Fin.le_iff_val_le_val, blocksFinEquiv_val, blocksFinEquiv_val]
  change c.sizeUpTo p.1.val + (finRotate (c.blocksFun p.1) p.2).val ≤
      c.sizeUpTo p.1.val + p.2.val ↔ _
  rw [Nat.add_le_add_iff_left, finRotate_le_iff_last]

private lemma mem_boundaries_iff_zero_or_rotation_le {n : Nat} (c : Composition n)
    (j : Fin (n + 1)) :
    j ∈ c.boundaries ↔
      j = 0 ∨ ∃ x : Fin n, x.val + 1 = j.val ∧ rotationSumComposition c x ≤ x := by
  constructor
  · intro hj
    rcases c.toCompositionAsSet.mem_boundaries_iff_exists_blocks_sum_take_eq.mp hj with
      ⟨i, hi, hsum⟩
    rw [c.toCompositionAsSet.card_boundaries_eq_succ_length,
      c.toCompositionAsSet_length] at hi
    cases i with
    | zero =>
        left
        apply Fin.ext
        simpa using hsum.symm
    | succ k =>
        right
        have hk : k < c.length := by omega
        let bi : Fin c.length := ⟨k, hk⟩
        have hbpos : 0 < c.blocksFun bi := c.one_le_blocksFun bi
        let last : Fin (c.blocksFun bi) := ⟨c.blocksFun bi - 1, by omega⟩
        let p : Sigma fun i : Fin c.length => Fin (c.blocksFun i) := ⟨bi, last⟩
        let x : Fin n := c.blocksFinEquiv p
        refine ⟨x, ?_, ?_⟩
        · have hstep := c.sizeUpTo_succ hk
          change c.sizeUpTo (k + 1) = c.sizeUpTo k + c.blocksFun bi at hstep
          have hxval :
              x.val = c.sizeUpTo k + (c.blocksFun bi - 1) := by
            dsimp [x]
            rw [blocksFinEquiv_val]
          rw [Composition.toCompositionAsSet_blocks] at hsum
          change c.sizeUpTo (k + 1) = j.val at hsum
          omega
        · exact (rotationSumComposition_le_iff_last c p).mpr (by
            dsimp [p, last]
            omega)
  · rintro (rfl | ⟨x, hxj, hfall⟩)
    · exact c.toCompositionAsSet.zero_mem
    · let p : Sigma fun i : Fin c.length => Fin (c.blocksFun i) :=
        c.blocksFinEquiv.symm x
      have hpx : c.blocksFinEquiv p = x := c.blocksFinEquiv.apply_symm_apply x
      have hfallp :
          rotationSumComposition c (c.blocksFinEquiv p) ≤ c.blocksFinEquiv p := by
        simpa [hpx] using hfall
      have hlast := (rotationSumComposition_le_iff_last c p).mp hfallp
      apply c.toCompositionAsSet.mem_boundaries_iff_exists_blocks_sum_take_eq.mpr
      refine ⟨p.1.val + 1, ?_, ?_⟩
      · rw [c.toCompositionAsSet.card_boundaries_eq_succ_length,
          c.toCompositionAsSet_length]
        omega
      · have hstep := c.sizeUpTo_succ p.1.isLt
        change c.sizeUpTo (p.1.val + 1) =
          c.sizeUpTo p.1.val + c.blocksFun p.1 at hstep
        have hpxval := congrArg Fin.val hpx
        rw [blocksFinEquiv_val] at hpxval
        rw [Composition.toCompositionAsSet_blocks]
        change c.sizeUpTo (p.1.val + 1) = j.val
        omega

/-- A permutation avoids `312` and `321` exactly when it is the rotation sum of a composition. -/
theorem avoids_312_321_iff_exists_rotationSumComposition {n : Nat}
    (pi : Equiv.Perm (Fin n)) :
    Avoids312 pi ∧ Avoids321 pi ↔
      ∃ c : Composition n, pi = rotationSumComposition c := by
  constructor
  · rintro ⟨h312, h321⟩
    exact exists_rotationSumComposition_of_avoids pi h312 h321
  · rintro ⟨c, rfl⟩
    exact rotationSumComposition_avoids_312_321 c

/-- Distinct compositions give distinct direct sums of cyclic rotations. -/
theorem rotationSumComposition_injective {n : Nat} :
    Function.Injective (@rotationSumComposition n) := by
  intro c₁ c₂ hperm
  apply (compositionEquiv n).injective
  apply CompositionAsSet.ext
  ext j
  change j ∈ c₁.boundaries ↔ j ∈ c₂.boundaries
  rw [mem_boundaries_iff_zero_or_rotation_le,
    mem_boundaries_iff_zero_or_rotation_le]
  constructor
  · rintro (hj | ⟨x, hxj, hx⟩)
    · exact Or.inl hj
    · exact Or.inr ⟨x, hxj, by simpa [hperm] using hx⟩
  · rintro (hj | ⟨x, hxj, hx⟩)
    · exact Or.inl hj
    · exact Or.inr ⟨x, hxj, by simpa [hperm] using hx⟩

end D5.S3.ConceptDynamics.PatternAvoidance.ArcherBourneDecomposition

end

section

/-! Finite test states for arbitrary classical permutation patterns.
Hrishikesh Huilgolkar. -/

namespace PatternChains

/-- The two strict comparisons on the dots of a permutation diagram. -/
structure Diagram where
  Point : Type
  pos : Point → Point → Prop
  val : Point → Point → Prop

def sided {X Y : Type} (reverse : Bool) (p : X → X → Prop) (q : Y → Y → Prop) :
    X ⊕ Y → X ⊕ Y → Prop
  | .inl x, .inl y => p x y
  | .inr x, .inr y => q x y
  | .inl _, .inr _ => reverse = false
  | .inr _, .inl _ => reverse = true

def stack (reverse : Bool) (a b : Diagram) : Diagram :=
  ⟨a.Point ⊕ b.Point, sided false a.pos b.pos, sided reverse a.val b.val⟩

def run (n : ℕ) : Diagram := ⟨Fin n, (· < ·), (· < ·)⟩

variable {m : ℕ} (σ : Equiv.Perm (Fin m))

def Fits (D : Diagram) (S : Finset (Fin m)) : Prop :=
  ∃ f : S → D.Point, ∀ i j : S, (i.val < j.val ↔ D.pos (f i) (f j)) ∧
    (σ i.val < σ j.val ↔ D.val (f i) (f j))

abbrev Profile (m : ℕ) := Finset (Finset (Fin m))

noncomputable def profile (D : Diagram) : Profile m := by
  classical exact Finset.univ.filter (Fits σ D)

@[simp] theorem mem_profile (D : Diagram) (S : Finset (Fin m)) : S ∈ profile σ D ↔ Fits σ D S := by
  classical simp [profile]

def apart (rev : Bool) (L R : Finset (Fin m)) : Prop :=
  ∀ i ∈ L, ∀ j ∈ R, i < j ∧ (if rev then σ j < σ i else σ i < σ j)

instance (rev : Bool) (L R : Finset (Fin m)) : Decidable (apart σ rev L R) := by
  unfold apart; infer_instance

def merge (rev : Bool) (a b : Profile m) : Profile m :=
  Finset.univ.filter fun S => ∃ L ∈ a, ∃ R ∈ b, S = L ∪ R ∧ apart σ rev L R

/-- Disjoint summands realize a subpattern precisely by partitioning its
positions and checking both cross-summand order comparisons. -/
theorem fits_stack (rev : Bool) (a b : Diagram) (S : Finset (Fin m)) :
    Fits σ (stack rev a b) S ↔
    ∃ L R, S = L ∪ R ∧ apart σ rev L R ∧ Fits σ a L ∧ Fits σ b R := by
  classical
  constructor
  · rintro ⟨f, hf⟩
    let L := S.filter (fun i => ∃ (hi : i ∈ S) (x : a.Point), f ⟨i,hi⟩ = .inl x)
    let R := S.filter (fun i => ∃ (hi : i ∈ S) (y : b.Point), f ⟨i,hi⟩ = .inr y)
    have ls (i : L) : i.val ∈ S := (Finset.mem_filter.mp i.property).1
    have rs (i : R) : i.val ∈ S := (Finset.mem_filter.mp i.property).1
    have lx (i : L) : ∃ x, f ⟨i.val, ls i⟩ = .inl x := by
      obtain ⟨_, _, x, hx⟩ := Finset.mem_filter.mp i.property
      exact ⟨x,hx⟩
    have ry (i : R) : ∃ y, f ⟨i.val, rs i⟩ = .inr y := by
      obtain ⟨_, _, y, hy⟩ := Finset.mem_filter.mp i.property
      exact ⟨y,hy⟩
    refine ⟨L, R, ?_, ?_, ⟨fun i => (lx i).choose, ?_⟩, ⟨fun i => (ry i).choose, ?_⟩⟩
    · ext i
      constructor
      · intro hi
        cases h : f ⟨i,hi⟩ with
        | inl x => exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, hi, x, h⟩)
        | inr y => exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi, hi, y, h⟩)
      · intro h
        exact (Finset.mem_union.mp h).elim (fun hl => ls ⟨_,hl⟩) (fun hr => rs ⟨_,hr⟩)
    · intro i hi j hj
      let x : L := ⟨i,hi⟩
      let y : R := ⟨j,hj⟩
      have h₁ := hf ⟨i, ls x⟩ ⟨j, rs y⟩
      have h₂ := hf ⟨j, rs y⟩ ⟨i, ls x⟩
      rw [(lx x).choose_spec, (ry y).choose_spec] at h₁ h₂
      exact ⟨h₁.1.mpr rfl, by cases rev <;> first | exact h₁.2.mpr rfl | exact h₂.2.mpr rfl⟩
    · intro i j
      have h := hf ⟨_,ls i⟩ ⟨_,ls j⟩
      rw [(lx i).choose_spec, (lx j).choose_spec] at h
      exact h
    · intro i j
      have h := hf ⟨_,rs i⟩ ⟨_,rs j⟩
      rw [(ry i).choose_spec, (ry j).choose_spec] at h
      exact h
  · rintro ⟨L,R,rfl,hsep,⟨f,hf⟩,⟨g,hg⟩⟩
    let F (i : ↥(L ∪ R)) : a.Point ⊕ b.Point :=
      if h : i.val ∈ L then .inl (f ⟨_,h⟩) else .inr (g ⟨_,(Finset.mem_union.mp i.property).resolve_left h⟩)
    refine ⟨F, ?_⟩
    intro i j
    by_cases hi : i.val ∈ L <;> by_cases hj : j.val ∈ L
    · simpa only [F, dif_pos hi, dif_pos hj, stack, sided] using hf ⟨_,hi⟩ ⟨_,hj⟩
    · have hr := (Finset.mem_union.mp j.property).resolve_left hj
      obtain ⟨hp,hv⟩ := hsep _ hi _ hr
      cases rev <;> simp_all [F, stack, sided, lt_asymm]
    · have hr := (Finset.mem_union.mp i.property).resolve_left hi
      obtain ⟨hp,hv⟩ := hsep _ hj _ hr
      cases rev <;> simp_all [F, stack, sided, lt_asymm]
    · simpa only [F, dif_neg hi, dif_neg hj, stack, sided] using
        hg ⟨_, (Finset.mem_union.mp i.property).resolve_left hi⟩
           ⟨_, (Finset.mem_union.mp j.property).resolve_left hj⟩

theorem profile_stack (rev : Bool) (a b : Diagram) :
    profile σ (stack rev a b) = merge σ rev (profile σ a) (profile σ b) := by
  classical
  ext S
  simp only [mem_profile, fits_stack, merge, Finset.mem_filter, Finset.mem_univ, true_and]
  aesop

def increasingProfile (size : ℕ) : Profile m :=
  Finset.univ.filter fun S => S.card ≤ size ∧ ∀ i ∈ S, ∀ j ∈ S, i < j → σ i < σ j

theorem profile_run (size : ℕ) : profile σ (run size) = increasingProfile σ size := by
  classical
  ext S
  simp only [mem_profile, increasingProfile, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨f,hf⟩
    change S → Fin size at f
    have hm : StrictMono f := fun i j h => (hf i j).1.mp h
    refine ⟨by simpa using Fintype.card_le_of_injective f hm.injective, ?_⟩
    intro i hi j hj hij
    exact (hf ⟨i,hi⟩ ⟨j,hj⟩).2.mpr ((hf ⟨i,hi⟩ ⟨j,hj⟩).1.mp hij)
  · rintro ⟨hs,hm⟩
    let e : S ↪o Fin size := (S.orderIsoOfFin rfl).symm.toOrderEmbedding.trans (Fin.castLEOrderEmb hs)
    have hσ : StrictMono (fun i : S => σ i.val) := fun i j h => hm _ i.property _ j.property h
    exact ⟨e, fun i j => ⟨e.strictMono.lt_iff_lt.symm, hσ.lt_iff_lt.trans e.strictMono.lt_iff_lt.symm⟩⟩

theorem increasing_stable {a b : ℕ} (ha : m ≤ a) (hb : m ≤ b) :
    increasingProfile σ a = increasingProfile σ b := by
  ext S
  have h : S.card ≤ m := by simpa using Finset.card_le_univ S
  simp [increasingProfile, h.trans ha, h.trans hb]

/-- First d-r inputs give the high increasing run, the last r inputs the low run. -/
def rotation (d k : ℕ) := stack true (run (d - k % d)) (run (k % d))
def rotationProfile (d k : ℕ) := merge σ true (increasingProfile σ (d - k % d))
  (increasingProfile σ (k % d))

theorem profile_rotation (d k : ℕ) : profile σ (rotation d k) = rotationProfile σ d k := by
  rw [rotation, rotationProfile, profile_stack, profile_run, profile_run]

theorem rotationProfile_stable {k a b : ℕ} (hka : k < a) (hkb : k < b)
    (ha : k + m ≤ a) (hb : k + m ≤ b) :
    rotationProfile σ a k = rotationProfile σ b k := by
  unfold rotationProfile
  rw [Nat.mod_eq_of_lt hka, Nat.mod_eq_of_lt hkb, increasing_stable σ (a := a-k) (b := b-k)
    (by omega) (by omega)]

end PatternChains

end

section

/-! Compare the finite run profiles with actual powers of permutations.
The decomposition theorem used below is Archer and Bourne, Lemma 3.1,
formalized in trureturing. See THIRD-PARTY.md. -/

namespace PatternChains
open D5.S1.Words.Patterns.DerangementRatioNonconvergence
namespace Rot
export D5.S3.ConceptDynamics.PatternAvoidance.RotationSumPowerPatternAvoidance
  (rotVal rotVal_eq_of_lt_cut rotVal_eq_of_cut_le Position Before rotationSumPower
   before_iff_fin_lt rotationSumPerm rotationSumPerm_pow_apply_flatten)
end Rot
namespace AB
export D5.S3.ConceptDynamics.PatternAvoidance.ArcherBourneDecomposition
  (rotationSumComposition Avoids312 Avoids321 avoids_312_321_iff_exists_rotationSumComposition
   rotationSumComposition_injective composition_index_sum)
end AB

variable {m n : ℕ} (σ : Equiv.Perm (Fin m))

theorem profile_of_onto {A B : Diagram} (f : A.Point → B.Point) (surj : Function.Surjective f)
    (hp : ∀ x y, A.pos x y ↔ B.pos (f x) (f y))
    (hv : ∀ x y, A.val x y ↔ B.val (f x) (f y)) :
    profile σ A = profile σ B := by
  classical
  ext S
  simp only [mem_profile]
  constructor
  · rintro ⟨g,hg⟩
    exact ⟨fun i => f (g i), fun i j => ⟨(hg i j).1.trans (hp _ _), (hg i j).2.trans (hv _ _)⟩⟩
  · rintro ⟨g,hg⟩
    refine ⟨fun i => (surj (g i)).choose, fun i j => ?_⟩
    have h₁ := hp (surj (g i)).choose (surj (g j)).choose
    have h₂ := hv (surj (g i)).choose (surj (g j)).choose
    rw [(surj _).choose_spec, (surj _).choose_spec] at h₁ h₂
    exact ⟨(hg i j).1.trans h₁.symm, (hg i j).2.trans h₂.symm⟩

def permDiagram (π : Equiv.Perm (Fin n)) : Diagram := ⟨Fin n, (· < ·), fun i j => π i < π j⟩

theorem contains_iff_profile (π : Equiv.Perm (Fin n)) :
    Contains σ π ↔ Finset.univ ∈ profile σ (permDiagram π) := by
  rw [mem_profile]
  constructor
  · rintro ⟨f,hf⟩
    exact ⟨fun i => f i.val, fun i j => ⟨f.strictMono.lt_iff_lt.symm, hf _ _⟩⟩
  · rintro ⟨f,hf⟩
    let g (i : Fin m) : Fin n := f ⟨i, Finset.mem_univ _⟩
    have hg : StrictMono g := fun i j h => (hf ⟨i,by simp⟩ ⟨j,by simp⟩).1.mp h
    exact ⟨OrderEmbedding.ofStrictMono g hg, fun i j => (hf ⟨i,by simp⟩ ⟨j,by simp⟩).2⟩

def numericBlock (d k : ℕ) : Diagram :=
  ⟨Fin d, (· < ·), fun i j => Rot.rotVal d k i.val < Rot.rotVal d k j.val⟩

def inBlock (d k : ℕ) (hd : 0 < d) : (rotation d k).Point → Fin d
  | .inl i => ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le _ _)⟩
  | .inr j => ⟨d - k % d + j.val, by have := j.isLt; have := Nat.mod_lt k hd; omega⟩

theorem numeric_profile (d k : ℕ) (hd : 0 < d) :
    profile σ (numericBlock d k) = rotationProfile σ d k := by
  rw [← profile_rotation]
  symm
  apply profile_of_onto σ (inBlock d k hd)
  · intro x
    by_cases hx : x.val < d-k%d
    · exact ⟨.inl ⟨x.val,hx⟩, Fin.ext rfl⟩
    · have hl := Nat.mod_lt k hd
      have hu := x.isLt
      exact ⟨.inr ⟨x.val-(d-k%d), by omega⟩, Fin.ext (by dsimp [inBlock]; omega)⟩
  · intro x y
    cases x with
    | inl i => cases y with
      | inl j => rfl
      | inr j => change false = false ↔ i.val < d-k%d+j.val; have := i.isLt; exact iff_of_true rfl (by omega)
    | inr i => cases y with
      | inl j => change false = true ↔ d-k%d+i.val < j.val; have := j.isLt; simp only [Bool.false_eq_true, false_iff]; omega
      | inr j => change i.val < j.val ↔ d-k%d+i.val < d-k%d+j.val; omega
  · intro x y
    have hl := Nat.mod_lt k hd
    have low (i : Fin (d-k%d)) : Rot.rotVal d k i.val = i.val + k%d :=
      Rot.rotVal_eq_of_lt_cut hd (lt_of_lt_of_le i.isLt (Nat.sub_le _ _)) i.isLt
    have high (j : Fin (k%d)) : Rot.rotVal d k (d-k%d+j.val) = j.val := by
      have hj := j.isLt
      rw [Rot.rotVal_eq_of_cut_le hd (by omega) (by omega)]
      omega
    cases x with
    | inl i => cases y with
      | inl j => change i.val < j.val ↔ Rot.rotVal d k i.val < Rot.rotVal d k j.val; rw [low i,low j]; omega
      | inr j => change true = false ↔ Rot.rotVal d k i.val < Rot.rotVal d k (d-k%d+j.val); rw [low i,high j]; simp only [Bool.true_eq_false, false_iff]; have := j.isLt; omega
    | inr i => cases y with
      | inl j => change true = true ↔ Rot.rotVal d k (d-k%d+i.val) < Rot.rotVal d k j.val; rw [high i,low j]; have := i.isLt; exact iff_of_true rfl (by omega)
      | inr j => change i.val < j.val ↔ Rot.rotVal d k (d-k%d+i.val) < Rot.rotVal d k (d-k%d+j.val); rw [high i,high j]

def tagged (ds : List ℕ) (k : ℕ) : Diagram :=
  ⟨Rot.Position ds, Rot.Before,
    fun x y => Rot.Before (Rot.rotationSumPower ds k x) (Rot.rotationSumPower ds k y)⟩

def put (d : ℕ) (ds : List ℕ) : Fin d ⊕ Rot.Position ds → Rot.Position (d::ds)
  | .inl i => ⟨0,i⟩
  | .inr ⟨j,i⟩ => ⟨j.succ,i⟩

private theorem put_onto (d : ℕ) (ds : List ℕ) : Function.Surjective (put d ds) := by
  rintro ⟨j,i⟩
  refine Fin.cases (motive := fun j : Fin (ds.length+1) =>
    ∀ i : Fin ((d::ds).get j), ∃ x, put d ds x = ⟨j,i⟩)
    (fun i => ⟨.inl i,rfl⟩) (fun j i => ⟨.inr ⟨j,i⟩,rfl⟩) j i

theorem tagged_cons (d : ℕ) (ds : List ℕ) (k : ℕ) :
    profile σ (tagged (d::ds) k) =
      merge σ false (profile σ (numericBlock d k)) (profile σ (tagged ds k)) := by
  rw [← profile_stack]
  symm
  apply profile_of_onto σ (put d ds) (put_onto d ds)
  all_goals
    intro x y
    cases x with
    | inl i =>
      cases y with
      | inl j => simp [stack, tagged, Rot.Before, Rot.rotationSumPower, numericBlock, sided, put] <;> rfl
      | inr p => obtain ⟨j,z⟩ := p; simp [stack, tagged, Rot.Before, Rot.rotationSumPower, sided, put]
    | inr p =>
      obtain ⟨j,z⟩ := p
      cases y with
      | inl i => simp [stack, tagged, Rot.Before, Rot.rotationSumPower, sided, put]
      | inr p => obtain ⟨l,v⟩ := p; simp [stack, tagged, Rot.Before, Rot.rotationSumPower, sided, put]

def runBlocks (k : ℕ) (ds : List ℕ) : Profile m :=
  ds.foldr (fun d s => merge σ false (rotationProfile σ d k) s) (increasingProfile σ 0)

theorem profile_nil (k : ℕ) : profile σ (tagged [] k) = increasingProfile σ 0 := by
  rw [← profile_run]
  apply profile_of_onto σ (A := tagged [] k) (B := run 0) (fun p => Fin.elim0 p.1)
  · exact fun y => Fin.elim0 y
  all_goals exact fun x _ => Fin.elim0 x.1

theorem runBlocks_correct (k : ℕ) (ds : List ℕ) (hd : ∀ d ∈ ds, 0 < d) :
    profile σ (tagged ds k) = runBlocks σ k ds := by
  induction ds with
  | nil => exact profile_nil σ k
  | cons d ds ih =>
    simp only [runBlocks, List.foldr_cons]
    rw [tagged_cons, numeric_profile σ d k (hd _ (by simp)), ih (fun e he => hd _ (by simp [he]))]
    rfl

theorem flattened_profile (ds : List ℕ) (k : ℕ) :
    profile σ (tagged ds k) = profile σ (permDiagram (Rot.rotationSumPerm ds ^ k)) := by
  let E := @finSigmaFinEquiv ds.length (fun i => ds.get i)
  apply profile_of_onto σ E E.surjective
  · exact fun x y => Rot.before_iff_fin_lt x y
  · intro x y
    change Rot.Before (Rot.rotationSumPower ds k x) (Rot.rotationSumPower ds k y) ↔
      (Rot.rotationSumPerm ds ^ k) (E x) < (Rot.rotationSumPerm ds ^ k) (E y)
    dsimp only [E]
    rw [Rot.rotationSumPerm_pow_apply_flatten ds k x, Rot.rotationSumPerm_pow_apply_flatten ds k y]
    exact Rot.before_iff_fin_lt _ _

private theorem cast_pow {l n : ℕ} (h : l = n) (π : Equiv.Perm (Fin l)) (k : ℕ) :
    profile σ (permDiagram (((finCongr h).permCongr π)^k)) = profile σ (permDiagram (π^k)) := by
  subst n
  have hh : (finCongr rfl).permCongr π = π := by ext; rfl
  rw [hh]

theorem composition_contains (c : Composition n) (k : ℕ) :
    Contains σ (AB.rotationSumComposition c ^ k) ↔
      Finset.univ ∈ runBlocks σ k c.blocks := by
  rw [contains_iff_profile, AB.rotationSumComposition, cast_pow, ← flattened_profile,
    runBlocks_correct σ k _ (fun d hd => c.blocks_pos hd)]

end PatternChains

end

section

/-! Binary, size-by-size transitions for finite tests on compositions with
eventually constant part transitions. Hrishikesh Huilgolkar. -/

namespace PatternChains
namespace CompositionMachine

noncomputable def pool (n : ℕ) : Finset (List ℕ) := by
  classical exact Finset.univ.image (Composition.blocks (n := n))

@[simp] theorem mem_pool {n : ℕ} {ds : List ℕ} :
    ds ∈ pool n ↔ (∀ d ∈ ds, 0 < d) ∧ ds.sum = n := by
  classical
  constructor
  · rintro h
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp h
    exact ⟨fun _ h => c.blocks_pos h, c.blocks_sum⟩
  · rintro ⟨hp,hs⟩
    exact Finset.mem_image.mpr ⟨⟨ds,fun h => hp _ h,hs⟩,Finset.mem_univ _,rfl⟩

theorem pool_zero : pool 0 = {[]} := by
  ext ds
  cases ds with
  | nil => simp
  | cons a ds => simp [mem_pool]; omega

def bump : List ℕ → List ℕ
  | [] => []
  | d :: ds => (d+1) :: ds

private theorem bump_injective : Function.Injective bump := by
  rintro (_ | ⟨x,xs⟩) (_ | ⟨y,ys⟩) <;> simp [bump]

theorem pool_succ (n : ℕ) :
    pool (n+1) = (pool n).image (List.cons 1) ∪ ((pool n).erase []).image bump := by
  classical
  ext xs
  cases xs with
  | nil =>
    simp only [mem_pool, List.sum_nil, Nat.zero_ne_add_one, and_false, Finset.mem_union,
      Finset.mem_image, Finset.mem_erase, List.cons_ne_nil, and_false, exists_false, false_or]
    constructor
    · exact False.elim
    rintro ⟨s,⟨hne,_⟩,hb⟩
    cases s <;> simp_all [bump]
  | cons a xs =>
    constructor
    · intro hh
      obtain ⟨hp,h⟩ := mem_pool.mp hh
      have ha := hp a (by simp)
      have ht : ∀ x ∈ xs, 0 < x := fun x hx => hp x (by simp [hx])
      simp only [List.sum_cons] at h
      cases a with
      | zero => omega
      | succ a =>
        cases a with
        | zero => exact Finset.mem_union_left _ (Finset.mem_image.mpr
              ⟨xs,mem_pool.mpr ⟨ht,by omega⟩,rfl⟩)
        | succ a =>
          apply Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(a+1)::xs,?_,rfl⟩)
          exact Finset.mem_erase.mpr ⟨by simp,mem_pool.mpr ⟨by simpa using ht,by simp; omega⟩⟩
    · intro h
      rcases Finset.mem_union.mp h with hl | hr
      · obtain ⟨ys,hy,he⟩ := Finset.mem_image.mp hl
        rw [← he]
        obtain ⟨hp,hs⟩ := mem_pool.mp hy
        exact mem_pool.mpr ⟨by simpa using hp, by simp [hs, Nat.add_comm]⟩
      · obtain ⟨ys,hy,he⟩ := Finset.mem_image.mp hr
        obtain ⟨hne,hh⟩ := Finset.mem_erase.mp hy
        obtain ⟨hp,hs⟩ := mem_pool.mp hh
        cases ys with
        | nil => contradiction
        | cons y ys =>
          rw [← he]
          have ht : ∀ z ∈ ys, 0 < z := fun z hz => hp z (by simp [hz])
          simp only [List.sum_cons] at hs
          exact mem_pool.mpr ⟨by simpa [bump] using ht,by simp [bump]; omega⟩

theorem sum_pool_succ (n : ℕ) (f : List ℕ → ℕ) :
    ∑ ds ∈ pool (n+1), f ds =
    (∑ ds ∈ pool n, f (1::ds)) + ∑ ds ∈ (pool n).erase [], f (bump ds) := by
  classical
  rw [pool_succ, Finset.sum_union]
  · rw [Finset.sum_image (fun _ _ _ _ h => (List.cons.inj h).2),
      Finset.sum_image (fun _ _ _ _ h => bump_injective h)]
  · apply Finset.disjoint_left.mpr
    rintro x hx hy
    obtain ⟨ds, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨ys,hy,he⟩ := Finset.mem_image.mp hy
    obtain ⟨hne,hp⟩ := Finset.mem_erase.mp hy
    cases ys with
    | nil => contradiction
    | cons y ys =>
      have hh := (mem_pool.mp hp).1 y (by simp)
      have := (List.cons.inj he).1
      omega

def cap (D j : ℕ) : Fin (D+1) := ⟨min j D, by omega⟩

variable {P : Type*} {D : ℕ}
abbrev MachineState (P : Type*) (D : ℕ) := P × Fin (D+1)
variable (step : Fin (D+1) → P → P) (finish : P → Bool)

def read (s : P) (xs : List ℕ) : P := xs.foldl (fun s d => step (cap D d) s) s

def score (s : MachineState P D) : List ℕ → ℕ
  | [] => if s.2.val = 0 ∧ finish s.1 then 1 else 0
  | d::ds => if finish (read step (step (cap D (s.2.val+d)) s.1) ds) then 1 else 0

noncomputable def count (n : ℕ) (s : MachineState P D) := ∑ ds ∈ pool n, score step finish s ds

def close (s : MachineState P D) : MachineState P D :=
  (step (cap D (s.2.val+1)) s.1, cap D 0)

def extend (s : MachineState P D) : MachineState P D := (s.1, cap D (s.2.val+1))

theorem score_closed (s : P) (xs : List ℕ) :
    score step finish (s,cap D 0) xs = if finish (read step s xs) then 1 else 0 := by
  cases xs <;> simp [score, cap, read] <;> split <;> simp_all

theorem count_step (hD : 0 < D) (n : ℕ) (s : MachineState P D) :
    count step finish (n+1) s =
      count step finish n (close step s) + count step finish n (extend s) := by
  classical
  unfold count
  rw [sum_pool_succ]
  congr 1
  · apply Finset.sum_congr rfl
    intro ds _
    exact (score_closed step finish _ ds).symm
  · rw [← Finset.filter_ne', Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro ds _
    cases ds with
    | nil => simp [score, extend, cap, hD.ne']
    | cons d ds =>
      rw [if_pos (List.cons_ne_nil d ds)]
      simp only [bump, score, extend]
      have he : cap D (s.2.val + (d+1)) = cap D ((cap D (s.2.val+1)).val + d) := by
        apply Fin.ext
        simp only [cap]
        omega
      rw [he]
      split <;> simp_all

end CompositionMachine
end PatternChains

end

section

/-! A two-transition finite automaton has an explicit rational generating
series. Its denominator is a polynomial determinant with constant term one.
Hrishikesh Huilgolkar. -/

namespace PatternChains
namespace RationalTransfer

open Matrix
open scoped Polynomial PowerSeries Matrix
variable {S : Type*} [Fintype S] [DecidableEq S]

noncomputable def system (u v : S → S) : Matrix S S ℚ[X] := Matrix.of fun i j =>
  (if i = j then 1 else 0) - (if u i = j then Polynomial.X else 0) -
    (if v i = j then Polynomial.X else 0)

omit [Fintype S] in
theorem system_at_zero (u v : S → S) : (system u v).map (Polynomial.eval 0) = 1 := by
  ext i j
  by_cases h : i = j <;> by_cases h₁ : u i = j <;> by_cases h₂ : v i = j <;>
    simp_all [system, Matrix.map_apply, Matrix.one_apply]

theorem denominator_one (u v : S → S) : (system u v).det.eval 0 = 1 := by
  have h := (Polynomial.evalRingHom (0 : ℚ)).map_det (system u v)
  change (system u v).det.eval 0 = ((system u v).map (Polynomial.eval 0)).det at h
  rw [h, system_at_zero, Matrix.det_one]

def series (a : ℕ → S → ℕ) (s : S) : ℚ⟦X⟧ := PowerSeries.mk (fun i => (a i s : ℚ))

omit [Fintype S] [DecidableEq S] in
theorem equations (u v : S → S) (a : ℕ → S → ℕ)
    (rec : ∀ i s, a (i+1) s = a i (u s) + a i (v s)) (s : S) :
    series a s = PowerSeries.C (a 0 s : ℚ) +
      PowerSeries.X * series a (u s) + PowerSeries.X * series a (v s) := by
  ext i
  cases i with
  | zero => simp [series]
  | succ i =>
    simp only [map_add, series, PowerSeries.coeff_mk, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_C, Nat.succ_ne_zero, if_false, zero_add, rec, Nat.cast_add]

abbrev inc : ℚ[X] →+* ℚ⟦X⟧ := Polynomial.coeToPowerSeries.ringHom

noncomputable def initial (a : ℕ → S → ℕ) (s : S) : ℚ[X] := Polynomial.C (a 0 s : ℚ)

private theorem inc_ite (p : Prop) [Decidable p] (x : ℚ[X]) :
    inc (if p then x else 0) = if p then inc x else 0 := by split <;> simp

theorem matrix_equations (u v : S → S) (a : ℕ → S → ℕ)
    (rec : ∀ i s, a (i+1) s = a i (u s) + a i (v s)) :
    ((system u v).map inc) *ᵥ series a = fun i => inc (initial a i) := by
  funext i
  have h := equations u v a rec i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, system, Matrix.of_apply, map_sub, sub_mul,
    Finset.sum_sub_distrib, inc_ite, ite_mul, map_one, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
  simp only [initial, inc, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, Polynomial.coe_X]
  linear_combination h

/-- Explicit numerator and denominator for the ordinary generating series. -/
theorem determinant_formula (u v : S → S) (a : ℕ → S → ℕ)
    (rec : ∀ i s, a (i+1) s = a i (u s) + a i (v s)) (s : S) :
    inc (system u v).det * series a s =
      inc (((system u v).adjugate *ᵥ initial a) s) := by
  let M := system u v
  have h := matrix_equations u v a rec
  have hh := congrArg (fun z => ((M.map inc).adjugate *ᵥ z) s) h
  change (((M.map inc).adjugate) *ᵥ ((M.map inc) *ᵥ series a)) s =
    ((M.map inc).adjugate *ᵥ (inc ∘ initial a)) s at hh
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at hh
  change (M.map inc).det * series a s = _ at hh
  have hd : inc M.det = (M.map inc).det := inc.map_det M
  have hj : M.adjugate.map inc = (M.map inc).adjugate := inc.map_adjugate M
  rw [← hd, ← hj] at hh
  exact hh.trans (inc.map_mulVec M.adjugate (initial a) s).symm

end RationalTransfer
end PatternChains

end

section

/-! An effective rational generating series for arbitrary finite lists of
classical-pattern tests on positive powers of all 312/321-avoiding permutations.
Hrishikesh Huilgolkar. -/

namespace PatternChains
open D5.S1.Words.Patterns.DerangementRatioNonconvergence
open scoped BigOperators Matrix Polynomial PowerSeries

structure Test where
  length : ℕ
  power : ℕ
  pattern : Equiv.Perm (Fin length)

abbrev Tests (t : ℕ) := Fin t → Test
variable {t : ℕ} (T : Tests t)

def Passed {n : ℕ} (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ j, ¬ Contains (T j).pattern (π^(T j).power)

noncomputable def permutations (n : ℕ) : Finset (Equiv.Perm (Fin n)) := by
  classical exact Finset.univ.filter fun π => AB.Avoids312 π ∧ AB.Avoids321 π ∧ Passed T π

noncomputable def compositions (n : ℕ) : Finset (Composition n) := by
  classical exact Finset.univ.filter fun c => Passed T (AB.rotationSumComposition c)

theorem permutation_bijection (n : ℕ) : (permutations T n).card = (compositions T n).card := by
  classical
  have he : permutations T n = (compositions T n).image AB.rotationSumComposition := by
    ext π
    simp only [permutations, compositions, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨h₁,h₂,h⟩
      obtain ⟨c,rfl⟩ := (AB.avoids_312_321_iff_exists_rotationSumComposition π).mp ⟨h₁,h₂⟩
      exact ⟨c,h,rfl⟩
    · rintro ⟨c,h,rfl⟩
      obtain ⟨h₁,h₂⟩ := (AB.avoids_312_321_iff_exists_rotationSumComposition _).mpr ⟨c,rfl⟩
      exact ⟨h₁,h₂,h⟩
  rw [he, Finset.card_image_of_injective _ AB.rotationSumComposition_injective]

/-- A common saturation threshold. A sum makes it valid for the empty test family too. -/
def cutoff := 1 + ∑ j, ((T j).power + (T j).length)

private theorem below (j : Fin t) : (T j).power + (T j).length < cutoff T := by
  have h := Finset.single_le_sum (f := fun j : Fin t => (T j).power + (T j).length)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  unfold cutoff
  omega

abbrev Profiles := (j : Fin t) → Profile (T j).length
abbrev State := CompositionMachine.MachineState (Profiles T) (cutoff T)

def step (b : Fin (cutoff T + 1)) (s : Profiles T) : Profiles T := fun j =>
  merge (T j).pattern false (rotationProfile (T j).pattern b.val (T j).power) (s j)

def baseProfile : Profiles T := fun j => increasingProfile (T j).pattern 0

def finish (s : Profiles T) : Bool := decide (∀ j, Finset.univ ∉ s j)
def start : State T := (baseProfile T, CompositionMachine.cap (cutoff T) 0)

private theorem clipped (j : Fin t) (d : ℕ) :
    rotationProfile (T j).pattern (min d (cutoff T)) (T j).power =
      rotationProfile (T j).pattern d (T j).power := by
  rcases le_total d (cutoff T) with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h]
    have hh := below T j
    apply rotationProfile_stable <;> omega

theorem read_reverse (ds : List ℕ) (j : Fin t) :
    CompositionMachine.read (step T) (baseProfile T) ds.reverse j =
      runBlocks (T j).pattern (T j).power ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [CompositionMachine.read, List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change merge _ false (rotationProfile _ (min d (cutoff T)) _) _ =
      merge _ false (rotationProfile _ d _) _
    rw [clipped]
    exact congrArg (merge (T j).pattern false (rotationProfile (T j).pattern d (T j).power)) ih

private theorem word_pass {n : ℕ} (c : Composition n) :
    finish T (CompositionMachine.read (step T) (baseProfile T) c.blocks.reverse) = true ↔
      Passed T (AB.rotationSumComposition c) := by
  unfold finish Passed
  rw [decide_eq_true_iff]
  simp only [read_reverse, composition_contains]

noncomputable def machineCount := CompositionMachine.count (step T) (finish T)

theorem exact_count (n : ℕ) : (permutations T n).card = machineCount T n (start T) := by
  classical
  rw [permutation_bijection]
  let accepted (ds : List ℕ) := finish T (CompositionMachine.read (step T) (baseProfile T) ds)
  have he :
      (compositions T n).image (fun c => c.blocks.reverse) =
        (CompositionMachine.pool n).filter (fun ds => accepted ds = true) := by
    ext ds
    simp only [Finset.mem_image, compositions, Finset.mem_filter, Finset.mem_univ, true_and,
      CompositionMachine.mem_pool]
    constructor
    · rintro ⟨c,hc,rfl⟩
      exact ⟨⟨fun d hd => c.blocks_pos (List.mem_reverse.mp hd), by simp⟩, (word_pass T c).mpr hc⟩
    · rintro ⟨⟨hp,hs⟩,ha⟩
      let c : Composition n := ⟨ds.reverse,fun hx => hp _ (List.mem_reverse.mp hx), by simpa using hs⟩
      have hh : c.blocks.reverse = ds := List.reverse_reverse _
      exact ⟨c,(word_pass T c).mp (hh ▸ ha),hh⟩
  have inj : Function.Injective (fun c : Composition n => c.blocks.reverse) := by
    intro c b h
    have hh : c.blocks = b.blocks := by simpa using congrArg List.reverse h
    cases c; cases b; congr
  rw [← Finset.card_image_of_injective _ inj, he, Finset.card_filter]
  unfold machineCount CompositionMachine.count
  apply Finset.sum_congr rfl
  intro ds _
  exact (CompositionMachine.score_closed (step T) (finish T) (baseProfile T) ds).symm

def more (s : State T) := CompositionMachine.extend s
def cut (s : State T) := CompositionMachine.close (step T) s

theorem machine_recurrence (n : ℕ) (s : State T) :
    machineCount T (n+1) s = machineCount T n (cut T s) + machineCount T n (more T s) :=
  CompositionMachine.count_step _ _ (by unfold cutoff; omega) n s

noncomputable def denominator : ℚ[X] := (RationalTransfer.system (cut T) (more T)).det
noncomputable def numerator : ℚ[X] :=
  ((RationalTransfer.system (cut T) (more T)).adjugate *ᵥ RationalTransfer.initial (machineCount T))
    (start T)

noncomputable def generatingSeries : ℚ⟦X⟧ :=
  PowerSeries.mk (fun n => ((permutations T n).card : ℚ))

/-- Coefficients on the left count actual permutations of Fin n, with actual
permutation powers. The polynomials on the right come entirely from the fixed tests. -/
theorem finite_pattern_chain_enumeration :
    (denominator T).eval 0 = 1 ∧
    RationalTransfer.inc (denominator T) * generatingSeries T = RationalTransfer.inc (numerator T) := by
  refine ⟨RationalTransfer.denominator_one _ _, ?_⟩
  have hseries : generatingSeries T = RationalTransfer.series (machineCount T) (start T) := by
    ext n
    simp [generatingSeries, RationalTransfer.series, exact_count]
  rw [hseries]
  exact RationalTransfer.determinant_formula _ _ _ (machine_recurrence T) (start T)

/-- Constant-coefficient relation for the permutation counts. Its length is
independent of the permutation size and the leading coefficient is one. -/
theorem scalar_recurrence (n : ℕ) (hp : (numerator T).natDegree < n)
    (hq : (denominator T).natDegree ≤ n) :
    ∑ j ∈ Finset.range ((denominator T).natDegree + 1),
      (denominator T).coeff j * ((permutations T (n-j)).card : ℚ) = 0 := by
  have h := congrArg (PowerSeries.coeff n) (finite_pattern_chain_enumeration T).2
  change PowerSeries.coeff n ((denominator T : ℚ⟦X⟧) * generatingSeries T) =
    PowerSeries.coeff n (numerator T : ℚ⟦X⟧) at h
  simp only [PowerSeries.coeff_mul, Polynomial.coeff_coe, generatingSeries,
    PowerSeries.coeff_mk, Polynomial.coeff_eq_zero_of_natDegree_lt hp] at h
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  refine Eq.trans (Finset.sum_subset (Finset.range_mono (by omega : (denominator T).natDegree+1 ≤ n+1)) ?_) h
  intro j _ hj
  have hj' : (denominator T).natDegree < j := by simpa using hj
  simp [Polynomial.coeff_eq_zero_of_natDegree_lt hj']

end PatternChains


end

/-
# Prior work and source adaptations

Kassie Archer and Noel Bourne prove the rotation-sum decomposition for permutations avoiding 312 and 321 in Lemma 3.1 of [*Pattern avoidance in compositions and powers of permutations*](https://doi.org/10.46298/dmtcs.17199). Their Section 5 poses the higher-power and chain questions. [Section 5](https://arxiv.org/html/2505.05218v3#S5)

The trureturing project formalized the rotation-sum equivalence and previously solved the case of one 2143 restriction at an arbitrary positive power. The local package adapts excerpts of the Apache-2.0 Lean sources at commit `7b64cef0618d670686d1dcafdc47236cb7a8b312`. [Project exposition](https://the-omega-institute.github.io/trureturing-mdbook/Library/Dynamics/archer2026pattern.html) · [License](LICENSE-trureturing.txt)

- `UpstreamDecomposition.lean` adapts lines 1–920 of [ArcherBourneDecomposition.lean](https://github.com/the-omega-institute/trureturing/blob/7b64cef0618d670686d1dcafdc47236cb7a8b312/D5/S3/ConceptDynamics/PatternAvoidance/ArcherBourneDecomposition.lean). The local file uses flattened imports and makes `composition_index_sum` available to the new proof. It also includes the original definition of classical pattern containment from lines 36–38 of [DerangementRatioNonconvergence.lean](https://github.com/the-omega-institute/trureturing/blob/7b64cef0618d670686d1dcafdc47236cb7a8b312/D5/S1/Words/Patterns/DerangementRatioNonconvergence.lean).
- `UpstreamRotation.lean` adapts lines 1–44, 98–104, 213–239 and 246–347 of [RotationSumPowerPatternAvoidance.lean](https://github.com/the-omega-institute/trureturing/blob/7b64cef0618d670686d1dcafdc47236cb7a8b312/D5/S3/ConceptDynamics/PatternAvoidance/RotationSumPowerPatternAvoidance.lean). The local copy uses flattened imports and exposes the tagged positions, order, rotation map, and blockwise lemmas needed to connect the new finite-state computation to permutation powers.

The remaining five Lean modules implement the arbitrary-family argument in this package. Mathlib and its transitive packages retain their respective licenses.


                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright 2026 The Omega Institute

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/

theorem OMA.solution : type_of% @OMA.S_archer_bourne_finite_pattern_chains_in_permutation_powers.main := by
  intro t k e σ _
  let T : PatternChains.Tests t := fun i => ⟨k i,e i,σ i⟩
  have equalSets (n : ℕ) :
      OMA.S_archer_bourne_finite_pattern_chains_in_permutation_powers.choices k e σ n =
        PatternChains.permutations T n := by
    classical
    ext p
    simp only [OMA.S_archer_bourne_finite_pattern_chains_in_permutation_powers.choices,
      PatternChains.permutations, Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  have h := PatternChains.finite_pattern_chain_enumeration T
  refine ⟨PatternChains.denominator T, PatternChains.numerator T, h.1, ?_⟩
  simp_rw [equalSets]
  exact h.2
