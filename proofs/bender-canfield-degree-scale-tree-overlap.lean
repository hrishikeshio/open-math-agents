import OMAStatements.S_bender_canfield_degree_scale_tree_overlap
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Tactic

/-! Single-file version of collection item 33.
Hrishikesh Huilgolkar. The original question and earlier work are credited in the accompanying README. -/

/-! ## BernoulliPGF -/
section

/-! # A real-variable estimate for Poisson-binomial generating functions -/
noncomputable section
namespace CayleyOverlap
open Finset
open scoped BigOperators

private theorem prod_deficit {ι : Type*} (s : Finset ι) (v : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ v i) (h1 : ∀ i ∈ s, v i ≤ 1) :
    1 - ∏ i ∈ s, v i ≤ ∑ i ∈ s, (1-v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    have he := ih (fun i hi => h0 i (mem_insert_of_mem hi)) (fun i hi => h1 i (mem_insert_of_mem hi))
    have hp : ∏ i ∈ s, v i ≤ 1 :=
      Finset.prod_le_one (fun i hi => h0 i (mem_insert_of_mem hi)) (fun i hi => h1 i (mem_insert_of_mem hi))
    have hv := h1 j (mem_insert_self ..)
    rw [prod_insert hj, sum_insert hj]
    nlinarith [mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr hp)]

theorem pgf_product_estimate {ι : Type*} [Fintype ι] (p : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    0 ≤ Real.exp (-(a * ∑ i, p i)) - ∏ i, (1-a*p i) ∧
      Real.exp (-(a * ∑ i, p i)) - ∏ i, (1-a*p i) ≤
          Real.exp (-(a * ∑ i, p i)) * a^2 * ∑ i, (p i)^2 := by
  classical
  let x := fun i => a*p i
  let v := fun i => (1-x i)*Real.exp (x i)
  have x0 (i) : 0 ≤ x i := mul_nonneg ha (hp i)
  have x1 (i) : x i ≤ 1 := by dsimp [x]; nlinarith [mul_le_mul_of_nonneg_left (hp1 i) ha]
  have v0 (i) : 0 ≤ v i := mul_nonneg (sub_nonneg.mpr (x1 i)) (Real.exp_pos _).le
  have v1 (i) : v i ≤ 1 := by
    exact (mul_le_mul_of_nonneg_right (Real.one_sub_le_exp_neg (x i)) (Real.exp_pos _).le).trans
      (by simp [← Real.exp_add])
  have vd (i) : 1-v i ≤ (x i)^2 := by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (x i)) (sub_nonneg.mpr (x1 i))
    dsimp [v]; nlinarith
  have ve : ∏ i, v i = (∏ i, (1-x i))*Real.exp (a*∑ i, p i) := by
    simp [v,x,Finset.prod_mul_distrib,Finset.mul_sum,Real.exp_sum]
  have id : Real.exp (-(a*∑ i, p i)) * (1-∏ i, v i) =
      Real.exp (-(a*∑ i, p i)) - ∏ i, (1-a*p i) := by
    rw [ve,mul_sub,mul_one, mul_left_comm, ← Real.exp_add]
    simp [x]
  rw [← id]
  constructor
  · exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (Finset.prod_le_one (fun i _ => v0 i) (fun i _ => v1 i)))
  · have h := (prod_deficit univ v (fun i _ => v0 i) (fun i _ => v1 i)).trans
          (Finset.sum_le_sum (fun i _ => vd i))
    calc
      _ ≤ Real.exp _ * ∑ i, (x i)^2 := mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
      _ = _ := by simp [x, mul_pow, ← Finset.mul_sum, mul_assoc]

end CayleyOverlap

end
end

/-! ## CoefficientLimit -/
section

/-! # Extracting moving coefficients from convergence of their generating functions -/
noncomputable section
namespace CayleyOverlap
open Filter
open scoped Topology BigOperators

private def tail (e : ℕ → ℕ → ℝ) (n k : ℕ) (z : ℝ) : ℝ := ∑' j, e n (j+k)*z^j

private theorem tail_summable (e : ℕ → ℕ → ℝ) (he : ∀ n j, |e n j| ≤ 1)
    (n k : ℕ) {z : ℝ} (hz : 0 < z) (hz1 : z ≤ 1/2) :
    Summable (fun j => e n (j+k)*z^j) := by
  apply (summable_geometric_of_lt_one hz.le (by linarith : z < 1)).of_norm_bounded
  intro j
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hz.le _)]
  exact mul_le_of_le_one_left (pow_nonneg hz.le _) (he n _)

private theorem abs_tail_le (e : ℕ → ℕ → ℝ) (he : ∀ n j, |e n j| ≤ 1)
    (n k : ℕ) {z : ℝ} (hz : 0 < z) (hz1 : z ≤ 1/2) :
    |tail e n k z| ≤ 2 := by
  have hs := tail_summable e he n k hz hz1
  have hzs := summable_geometric_of_lt_one hz.le (by linarith : z < 1)
  have h := norm_tsum_le_tsum_norm hs.norm
  rw [Real.norm_eq_abs] at h
  apply h.trans
  calc
    _ ≤ ∑' j : ℕ, z^j := by
      apply hs.norm.tsum_le_tsum _ hzs
      intro j
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hz.le _)]
      exact mul_le_of_le_one_left (pow_nonneg hz.le _) (he n _)
    _ ≤ 2 := by rw [tsum_geometric_of_lt_one hz.le (by linarith : z < 1)]; apply (inv_le_comm₀ (by linarith) (by norm_num)).mpr; norm_num; linarith

private theorem tail_eq (e : ℕ → ℕ → ℝ) (he : ∀ n j, |e n j| ≤ 1)
    (n k : ℕ) {z : ℝ} (hz : 0 < z) (hz1 : z ≤ 1/2) :
    tail e n k z = e n k + z * tail e n (k+1) z := by
  unfold tail
  rw [(tail_summable e he n k hz hz1).tsum_eq_zero_add, ← tsum_mul_left]
  simp only [zero_add,pow_zero,mul_one]
  congr 1
  apply tsum_congr; intro j
  rw [show j+1+k=j+(k+1) by omega,pow_succ]; ring

/-- For bounded coefficient differences, convergence at every sufficiently small real argument
implies convergence of every coefficient, even when both generating functions depend on n. -/
theorem coefficients_of_pgf (e : ℕ → ℕ → ℝ) (he : ∀ n j, |e n j| ≤ 1)
    (h : ∀ z : ℝ, 0 < z → z ≤ 1/2 →
      Tendsto (fun n => ∑' j, e n j*z^j) atTop (𝓝 0)) (k : ℕ) :
    Tendsto (fun n => e n k) atTop (𝓝 0) := by
  have step (j : ℕ) (hj : ∀ z : ℝ, 0 < z → z ≤ 1/2 →
      Tendsto (fun n => tail e n j z) atTop (𝓝 0)) : Tendsto (fun n => e n j) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let z := min (1/2 : ℝ) (ε/8)
    have hz : 0 < z := lt_min (by norm_num) (by positivity)
    have hz1 : z ≤ 1/2 := min_le_left _ _
    have hzε : z ≤ ε/8 := min_le_right _ _
    filter_upwards [Metric.tendsto_nhds.mp (hj z hz hz1) (ε/2) (by positivity)] with n hn
    rw [Real.dist_eq, sub_zero] at hn ⊢
    have hid := tail_eq e he n j hz hz1
    have hbound := abs_tail_le e he n (j+1) hz hz1
    have heq : e n j = tail e n j z - z * tail e n (j+1) z := by linarith
    rw [heq]
    calc
      _ ≤ |tail e n j z| + |z * tail e n (j+1) z| := abs_sub _ _
      _ < ε := by rw [abs_mul,abs_of_pos hz]; nlinarith [mul_le_mul_of_nonneg_left hbound hz.le]
  apply step
  induction k with
  | zero => simpa [tail] using h
  | succ k ih =>
    intro z hz hz1
    have hc := ((ih z hz hz1).sub (step k ih)).div_const z
    simp only [sub_zero,zero_div] at hc
    apply hc.congr'
    filter_upwards with n
    rw [tail_eq e he n k hz hz1]
    field_simp; ring
end CayleyOverlap

end
end

/-! ## RootedTreeDeterminant -/
section

/-! # Weighted spanning trees from a parent map

Hrishikesh Huilgolkar. The extra vertex `none` is the distinguished root.
A choice of one parent for each other vertex is a rooted labelled tree when
following the parent arrows terminates. Determinant multilinearity gives the
weighted generating polynomial without assuming the matrix-tree theorem.
-/

noncomputable section
namespace CayleyOverlap
open Matrix Finset
open scoped BigOperators Classical

variable {V : Type*}

def parentRel (f : V → Option V) (j i : V) : Prop := f i = some j
def Rooted (f : V → Option V) : Prop := ∀ i, Acc (parentRel f) i

private theorem acc_iff_parent (f : V → Option V) {i j : V} (h : f i = some j) :
    Acc (parentRel f) i ↔ Acc (parentRel f) j := by
  constructor
  · intro hi; exact hi.inv h
  · intro hj
    constructor
    intro k hk
    have hkj : some k = some j := hk.symm.trans h
    exact Option.some.inj hkj ▸ hj

private theorem no_self (f : V → Option V) {i : V} (hi : Acc (parentRel f) i) :
    f i ≠ some i := by
  induction hi with
  | intro i _ ih => exact fun h => ih i h h

variable [Fintype V] [DecidableEq V]

def incidenceRow (i : V) (p : Option V) (j : V) : ℝ :=
  (if i=j then 1 else 0) - (if p=some j then 1 else 0)

def parentMatrix (f : V → Option V) : Matrix V V ℝ := fun i => incidenceRow i (f i)

private theorem det_of_rooted {f : V → Option V} (hf : Rooted f) : (parentMatrix f).det = 1 := by
  classical
  rw [← det_transpose, det_apply']
  refine (sum_eq_single 1 ?_ ?_).trans ?_
  · intro σ _ hσ
    have hz : ∃ i, parentMatrix f i (σ i) = 0 := by
      by_contra! hn
      apply hσ
      apply Equiv.ext
      intro i
      change σ i = i
      induction hf i with
      | intro i _ ih =>
        by_contra hne
        have hij : i ≠ σ i := Ne.symm hne
        have hp : f i = some (σ i) := by
          by_contra hbad
          exact hn i (by simp [parentMatrix, incidenceRow, hij, hbad])
        exact hne (σ.injective (ih (σ i) hp))
    obtain ⟨i,hi⟩ := hz
    apply mul_eq_zero_of_right
    exact Finset.prod_eq_zero (Finset.mem_univ i) (f := fun j => (parentMatrix f).transpose (σ j) j) hi
  · simp
  · simp [parentMatrix, incidenceRow, no_self f (hf _)]

private theorem det_of_not_rooted {f : V → Option V} (hf : ¬Rooted f) : (parentMatrix f).det = 0 := by
  classical
  let v : V → ℝ := fun i => if Acc (parentRel f) i then 0 else 1
  apply exists_mulVec_eq_zero_iff.mp
  refine ⟨v, ?_, ?_⟩
  · obtain ⟨i,hi⟩ := not_forall.mp hf
    intro hz
    have he := congrFun hz i
    simp [v,hi] at he
  · ext i
    change (∑ j, ((if i=j then (1:ℝ) else 0) - (if f i=some j then 1 else 0))*v j) = 0
    simp_rw [sub_mul, ite_mul, one_mul, zero_mul]
    rw [sum_sub_distrib]
    simp only [sum_ite_eq, mem_univ, if_true]
    cases hi : f i with
    | none =>
      have ha : Acc (parentRel f) i := Acc.intro i fun j hj => by
        have : none = some j := hi.symm.trans hj
        contradiction
      simp [v,ha]
    | some k =>
      simp [v, acc_iff_parent f hi]

theorem parentMatrix_det (f : V → Option V) : (parentMatrix f).det =
    if Rooted f then 1 else 0 := by
  classical
  split_ifs with h
  · exact det_of_rooted h
  · exact det_of_not_rooted h

def reducedLaplacian (w : V → Option V → ℝ) : Matrix V V ℝ :=
  fun i => ∑ j : Option V, w i j • incidenceRow i j

/-- Weighted matrix-tree formula for an arbitrary root and arbitrary weights. -/
theorem weighted_matrix_tree (w : V → Option V → ℝ) :
    (reducedLaplacian w).det =
      ∑ f : V → Option V, if Rooted f then ∏ i, w i (f i) else 0 := by
  classical
  let D := (Matrix.detRowAlternating : (V → ℝ) [⋀^V]→ₗ[ℝ] ℝ).toMultilinearMap
  change D (fun i => ∑ j : Option V, w i j • incidenceRow i j) = _
  rw [D.map_sum]
  apply Finset.sum_congr rfl
  intro f _
  rw [D.map_smul_univ]
  change (∏ i, w i (f i)) * (parentMatrix f).det = _
  rw [parentMatrix_det]
  split_ifs <;> simp

end CayleyOverlap

end
end

/-! ## MarkedTree -/
section

/-! # The overlap polynomial for a fixed graph and a uniform labelled tree -/

noncomputable section
namespace CayleyOverlap
open Matrix Finset
open scoped Classical BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

def population (V : Type*) [Fintype V] : ℝ := Fintype.card V + 1

private def allOnes : Matrix V V ℝ := fun _ _ => 1
private def base : Matrix V V ℝ := population V • 1 - allOnes
private def embedding : Matrix (Option V) V ℝ
  | none, _ => -1
  | some i, j => if i=j then 1 else 0

private theorem gram_embedding :
    (embedding : Matrix (Option V) V ℝ).transpose * embedding = 1 + allOnes := by
  ext i j
  simp only [mul_apply, transpose_apply, Fintype.sum_option, embedding, Matrix.add_apply, allOnes,
    one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', mem_univ, if_true]
  split_ifs <;> norm_num

omit [DecidableEq V] in
private theorem ones_square : (allOnes : Matrix V V ℝ)*allOnes =
    (Fintype.card V : ℝ) • allOnes := by
  ext i j; simp [allOnes, mul_apply]

private theorem base_gram :
    (base : Matrix V V ℝ)*(1+allOnes) = population V • 1 := by
  rw [base, sub_mul, Matrix.smul_mul, one_mul, mul_add, mul_one, ones_square, smul_add,
    population, add_smul, one_smul]
  module

private theorem lap_row_sum (G : SimpleGraph (Option V)) [DecidableRel G.Adj] (i : Option V) :
    ∑ j, G.lapMatrix ℝ i j = 0 := by
  simpa [mulVec, dotProduct] using congrFun (G.lapMatrix_mulVec_const_eq_zero (R := ℝ)) i

private def minor (G : SimpleGraph (Option V)) [DecidableRel G.Adj] : Matrix V V ℝ :=
  (G.lapMatrix ℝ).submatrix some some

private theorem lap_as_extended_minor (G : SimpleGraph (Option V)) [DecidableRel G.Adj] :
    G.lapMatrix ℝ = embedding * minor G * embedding.transpose := by
  have hr (i : Option V) :
      G.lapMatrix ℝ i none = -(∑ j, G.lapMatrix ℝ i (some j)) := by
    have he := lap_row_sum G i; rw [Fintype.sum_option] at he; linarith
  have hc (j : Option V) :
      G.lapMatrix ℝ none j = -(∑ i, G.lapMatrix ℝ (some i) j) := by
    simpa only [(G.isSymm_lapMatrix ℝ).apply j] using hr j
  have hs (i j : V) : ((embedding : Matrix (Option V) V ℝ) * minor G) (some i) j = G.lapMatrix ℝ (some i) (some j) := by
    simp [mul_apply, embedding, minor, submatrix_apply, ite_mul]
  have hn (j : V) : ((embedding : Matrix (Option V) V ℝ) * minor G) none j = G.lapMatrix ℝ none (some j) := by
    rw [hc]
    simp [mul_apply, embedding, minor, submatrix_apply]
  ext i j
  cases i <;> cases j
  · rw [hr, mul_apply]; simp [transpose_apply, embedding, hn]
  · simp [mul_apply, transpose_apply, embedding, mul_ite]; exact hc _
  · rw [hr, mul_apply]; simp [transpose_apply, embedding, hs]
  · simp [mul_apply, transpose_apply, embedding, mul_ite]; rfl

private theorem base_eq : (reducedLaplacian (fun _ : V => fun _ => 1)) = base := by
  ext i j
  simp [reducedLaplacian, incidenceRow, base, allOnes, population, Matrix.one_apply,
    Finset.sum_sub_distrib]

private theorem marked_minor (G : SimpleGraph (Option V)) [DecidableRel G.Adj] :
    (reducedLaplacian (fun i j => if G.Adj (some i) j then 1 else 0)) = minor G := by
  ext i j
  simp only [reducedLaplacian, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, incidenceRow,
    mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, minor, submatrix_apply, SimpleGraph.lapMatrix,
    SimpleGraph.degMatrix, SimpleGraph.adjMatrix, Matrix.sub_apply, Matrix.diagonal_apply]
  split_ifs <;> simp_all [G.degree_eq_sum_if_adj]

def edgeWeight (G : SimpleGraph (Option V)) [DecidableRel G.Adj] (z : ℝ) (i : V) (p : Option V) : ℝ :=
  if G.Adj (some i) p then z else 1

private theorem weighted_minor (G : SimpleGraph (Option V)) [DecidableRel G.Adj] (z : ℝ) :
    reducedLaplacian (edgeWeight G z) = base + (z-1) • minor G := by
  rw [← base_eq, ← marked_minor]
  ext i j
  simp only [reducedLaplacian, Matrix.add_apply, Matrix.smul_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, one_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro k _
  by_cases h : G.Adj (some i) k <;> simp [edgeWeight,h]; ring

def overlap (G : SimpleGraph (Option V)) [DecidableRel G.Adj] (f : V → Option V) : ℕ :=
    (univ.filter (fun i => G.Adj (some i) (f i))).card

/-- These are all labelled trees on `Option V`, oriented toward the fixed vertex `none`.
The polynomial counts one marked edge for each child whose parent is adjacent in `G`. -/
def treePolynomial (G : SimpleGraph (Option V)) [DecidableRel G.Adj] (z : ℝ) : ℝ :=
    ∑ f : V → Option V, if Rooted f then z ^ overlap G f else 0

theorem treePolynomial_eq_det (G : SimpleGraph (Option V)) [DecidableRel G.Adj] (z : ℝ) :
    treePolynomial G z = (base + (z-1) • minor G).det := by
  rw [← weighted_minor G z, weighted_matrix_tree]
  unfold treePolynomial
  apply Finset.sum_congr rfl; intro f _
  split_ifs
  · simp [edgeWeight, overlap, Finset.prod_ite]
  · rfl

private def baseInverse : Matrix V V ℝ := (population V)⁻¹ • (1 + allOnes)

private theorem base_inv : (base : Matrix V V ℝ)*baseInverse = 1 := by
  rw [baseInverse, Matrix.mul_smul, base_gram, smul_smul, inv_mul_cancel₀, one_smul]
  unfold population; positivity

theorem normalized_treePolynomial (G : SimpleGraph (Option V)) [DecidableRel G.Adj] (z : ℝ) :
    treePolynomial G z / treePolynomial G 1 = (1 + ((z-1)/population V) • G.lapMatrix ℝ).det := by
  have hb0 := congrArg Matrix.det (base_inv (V:=V))
  rw [det_mul, det_one] at hb0
  have hb : (base : Matrix V V ℝ).det ≠ 0 := by intro h; rw [h,zero_mul] at hb0; norm_num at hb0
  have hi : (baseInverse : Matrix V V ℝ).det = (base : Matrix V V ℝ).det⁻¹ := by
    field_simp; linarith
  rw [treePolynomial_eq_det, treePolynomial_eq_det, sub_self, zero_smul, add_zero,
    div_eq_mul_inv, ← hi, ← det_mul, add_mul, base_inv, lap_as_extended_minor G]
  have he : ((z-1)/population V) • (embedding * minor G * embedding.transpose) =
      embedding * (((z-1)/population V) • (minor G * embedding.transpose)) := by
    rw [Matrix.mul_smul, Matrix.mul_assoc]
  rw [he, det_one_add_mul_comm embedding]
  apply congrArg Matrix.det
  congr 1
  rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc, gram_embedding,
    baseInverse, Matrix.mul_smul, smul_smul, div_eq_mul_inv]

theorem treePolynomial_one (G : SimpleGraph (Option V)) [DecidableRel G.Adj] [Nonempty V] :
    treePolynomial G 1 = population V ^ (Fintype.card V - 1) := by
  have hJ : (1 + (allOnes : Matrix V V ℝ)).det = population V := by
    have h : (allOnes : Matrix V V ℝ) =
        replicateCol Unit (fun _ : V => (1 : ℝ)) * replicateRow Unit (fun _ : V => (1 : ℝ)) := by
      ext i j; simp [allOnes, mul_apply]
    rw [h, det_one_add_replicateCol_mul_replicateRow]
    simp [dotProduct,population,add_comm]
  have hn : population V ≠ 0 := by unfold population; positivity
  have hh := congrArg Matrix.det (base_gram (V:=V))
  rw [det_mul, hJ, det_smul, det_one, mul_one] at hh
  rw [treePolynomial_eq_det, sub_self, zero_smul, add_zero]
  apply mul_right_cancel₀ hn
  rw [hh, ← pow_succ, Nat.sub_add_cancel (Fintype.card_pos : 0 < Fintype.card V)]

theorem treePolynomial_pos (G : SimpleGraph (Option V)) [DecidableRel G.Adj] {z : ℝ}
    (hz : 0 < z) : 0 < treePolynomial G z := by
  classical
  apply Finset.sum_pos'
  · intro f _; split_ifs <;> positivity
  · let f : V → Option V := fun _ => none
    have hf : Rooted f := fun i => Acc.intro i fun _ h => by cases h
    exact ⟨f, mem_univ _, by simp [hf, pow_pos hz]⟩

end CayleyOverlap

end
end

/-! ## TreeEncoding -/
section

/-! # Equivalence between the terminating parent maps and undirected labelled trees -/
noncomputable section
namespace CayleyOverlap
open SimpleGraph
open scoped Classical

variable {V : Type*}
private def arrow (f : V → Option V) : Option V → Option V → Prop
  | none, _ => False
  | some i, p => f i = p

private theorem no_reciprocal (f : V → Option V) (hf : Rooted f) (i j : V)
    (h : f i=some j) : f j ≠ some i := by
  intro hj
  have key (i : V) (a : Acc (parentRel f) i) : ∀ j, f i=some j → f j≠some i := by
    induction a with
    | intro i _ ih =>
      intro j hij hji
      exact ih j hij i hji hij
  exact key i (hf i) j h hj

def parentGraph (f : V → Option V) (hf : Rooted f) : SimpleGraph (Option V) where
  Adj x y := arrow f x y ∨ arrow f y x
  symm.symm _ _ := Or.symm
  loopless.irrefl x := by
    cases x with
    | none => simp [arrow]
    | some i => simpa [arrow] using (fun h => no_reciprocal f hf i i h h : f i ≠ some i)

private theorem own_edge (f : V → Option V) (hf : Rooted f) (i : V) :
    (parentGraph f hf).Adj (some i) (f i) := Or.inl rfl

private theorem graph_connected (f : V → Option V) (hf : Rooted f) : (parentGraph f hf).Connected := by
  apply (connected_iff_exists_forall_reachable _).mpr
  refine ⟨none, ?_⟩
  intro p
  cases p with
  | none => exact Reachable.refl _
  | some i =>
    induction hf i with
    | intro i _ ih =>
      have he := own_edge f hf i
      cases h : f i with
      | none => rw [h] at he; exact he.symm.reachable
      | some j => rw [h] at he; exact (ih j h).trans he.symm.reachable

private theorem parent_eq_of_le {f g : V → Option V} (hf : Rooted f) (hg : Rooted g)
    (hle : parentGraph f hf ≤ parentGraph g hg) : f = g := by
  funext i
  induction hf i with
  | intro i _ ih =>
    have he := hle (own_edge f hf i)
    change g i = f i ∨ arrow g (f i) (some i) at he
    rcases he with h | h
    · exact h.symm
    · cases hj : f i with
      | none => rw [hj] at h; contradiction
      | some j =>
        rw [hj] at h
        change g j = some i at h
        exact (no_reciprocal f hf i j hj ((ih j hj).trans h)).elim

private theorem spanning_parent (T : SimpleGraph (Option V)) (hc : T.Connected) :
    ∃ (f : V → Option V) (hf : Rooted f), parentGraph f hf ≤ T := by
  have step (i : V) : ∃ p, T.Adj (some i) p ∧ T.dist p none < T.dist (some i) none := by
    obtain ⟨w,hw⟩ := hc.exists_walk_length_eq_dist (some i) none
    have hnon : ¬ w.Nil := fun h => by cases h
    refine ⟨_, w.adj_snd hnon, ?_⟩
    have htail := w.length_tail_add_one hnon
    have hd := SimpleGraph.dist_le w.tail
    omega
  choose f hadj hdist using step
  have hf : Rooted f := by
    intro i
    generalize he : T.dist (some i) none = n
    induction n using Nat.strong_induction_on generalizing i with
    | h n ih =>
      constructor
      intro j hj
      have heq : f i = some j := hj
      have hlt := hdist i
      rw [heq,he] at hlt
      exact ih _ hlt j rfl
  refine ⟨f,hf,?_⟩
  have mono {x y : Option V} : arrow f x y → T.Adj x y := by
    cases x with
    | none => exact False.elim
    | some i => intro h; exact h ▸ hadj i
  intro x y he
  exact he.elim mono (fun hr => (mono hr).symm)

theorem parentGraph_isTree (f : V → Option V) (hf : Rooted f) : (parentGraph f hf).IsTree := by
  apply isTree_of_minimal_connected
  refine ⟨graph_connected f hf,?_⟩
  intro U hU hle
  obtain ⟨g,hg,hgU⟩ := spanning_parent U hU
  obtain rfl := parent_eq_of_le hg hf (hgU.trans hle)
  exact hgU

/-- Orienting edges toward the distinguished vertex none is a bijection; the vertex type need not
be finite for this combinatorial statement. -/
def rootedTreeEquiv : {f : V → Option V // Rooted f} ≃ {T : SimpleGraph (Option V) // T.IsTree} :=
  Equiv.ofBijective (fun f => ⟨parentGraph f.1 f.2, parentGraph_isTree f.1 f.2⟩) (by
    constructor
    · intro f g he
      apply Subtype.ext
      exact parent_eq_of_le f.2 g.2 (le_of_eq (congrArg Subtype.val he))
    · intro T
      obtain ⟨f,hf,hfT⟩ := spanning_parent T.1 T.2.connected
      refine ⟨⟨f,hf⟩,Subtype.ext (le_antisymm hfT ?_)⟩
      exact (isTree_iff_minimal_connected.mp T.2).2 (graph_connected f hf) hfT)

theorem parent_edges {V : Type*} [Fintype V] [DecidableEq V] (f : V → Option V) (hf : Rooted f)
    (G : SimpleGraph (Option V)) [DecidableRel G.Adj] :
    ((parentGraph f hf ⊓ G).edgeFinset).card =
      (Finset.univ.filter (fun i => G.Adj (some i) (f i))).card := by
  classical
  let e (i : V) := s(some i, f i)
  have inj : Function.Injective e := by
    intro i j h
    rcases Sym2.eq_iff.mp h with h | h
    · exact Option.some.inj h.1
    · exact (no_reciprocal f hf i j h.2 h.1.symm).elim
  have eqf : (parentGraph f hf ⊓ G).edgeFinset =
      (Finset.univ.filter (fun i => G.Adj (some i) (f i))).image e := by
    ext w; induction w using Sym2.inductionOn with
    | _ x y =>
      rw [mem_edgeFinset, mem_edgeSet]
      change ((arrow f x y ∨ arrow f y x) ∧ G.Adj x y) ↔ _
      simp only [Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
      constructor
      · rintro ⟨hl,ha⟩
        rcases hl with hl|hr
        · cases x with
          | none => contradiction
          | some i => exact ⟨i,hl ▸ ha,congrArg (fun v => s(some i,v)) hl⟩
        · cases y with
          | none => contradiction
          | some i => exact ⟨i,hr ▸ ha.symm,(congrArg (fun v => s(some i,v)) hr).trans Sym2.eq_swap⟩
      · rintro ⟨i,ha,eq⟩
        rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact ⟨Or.inl rfl,ha⟩
        · exact ⟨Or.inr rfl,ha.symm⟩
  rw [eqf, Finset.card_image_of_injective _ inj]

end CayleyOverlap

end
end

/-! ## GraphSpectrum -/
section

/-! # Spectral parameters and their degree moments -/
noncomputable section
namespace CayleyOverlap
open Matrix Finset Unitary
open scoped Classical BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

def param (G : SimpleGraph (Option V)) [DecidableRel G.Adj] (i : Option V) : ℝ :=
  (G.isHermitian_lapMatrix ℝ).eigenvalues i / population V

def mean (G : SimpleGraph (Option V)) [DecidableRel G.Adj] : ℝ :=
  (2 * (G.edgeFinset.card : ℝ)) / population V

private theorem det_conjugate {S : Type*} [Fintype S] [DecidableEq S]
    (u : unitary (Matrix S S ℝ)) (A : Matrix S S ℝ) :
    (conjStarAlgAut ℝ _ u A).det = A.det := by
  rw [conjStarAlgAut_apply, Matrix.det_mul_comm, ← Matrix.mul_assoc, coe_star_mul_self, one_mul]

private theorem trace_conjugate {S : Type*} [Fintype S] [DecidableEq S]
    (u : unitary (Matrix S S ℝ)) (A : Matrix S S ℝ) :
    (conjStarAlgAut ℝ _ u A).trace = A.trace := by
  rw [conjStarAlgAut_apply, trace_mul_cycle, coe_star_mul_self, one_mul]

theorem treePolynomial_prod (G : SimpleGraph (Option V)) [DecidableRel G.Adj] (z : ℝ) :
    treePolynomial G z / treePolynomial G 1 = ∏ i, (1 + (z-1)*param G i) := by
  rw [normalized_treePolynomial]
  let h := G.isHermitian_lapMatrix ℝ
  let U := conjStarAlgAut ℝ _ (star h.eigenvectorUnitary)
  rw [← det_conjugate (star h.eigenvectorUnitary)]
  change (U (1 + _)).det = _
  rw [map_add, map_one, map_smul]
  change (1 + _ • conjStarAlgAut ℝ _ (star h.eigenvectorUnitary) (G.lapMatrix ℝ)).det = _
  rw [h.conjStarAlgAut_star_eigenvectorUnitary, ← diagonal_one, ← diagonal_smul, diagonal_add,
    det_diagonal]
  apply Finset.prod_congr rfl; intro i _
  change 1 + ((z-1)/population V)*h.eigenvalues i = 1 + (z-1)*(h.eigenvalues i/population V)
  ring

theorem param_nonneg (G : SimpleGraph (Option V)) [DecidableRel G.Adj] (i : Option V) :
    0 ≤ param G i := by
  apply div_nonneg ((G.posSemidef_lapMatrix ℝ).eigenvalues_nonneg i)
  unfold population; positivity

theorem param_le_one (G : SimpleGraph (Option V)) [DecidableRel G.Adj] (i : Option V) :
    param G i ≤ 1 := by
  by_contra! hn
  have hp : 0 < param G i := by linarith
  let z := 1 - (param G i)⁻¹
  have hz : 0 < z := by dsimp [z]; exact sub_pos.mpr ((inv_lt_one₀ hp).mpr hn)
  have hprod := treePolynomial_prod G z
  have hzero : 1 + (z-1)*param G i = 0 := by dsimp [z]; field_simp; ring
  rw [Finset.prod_eq_zero (Finset.mem_univ i) hzero] at hprod
  exact (div_pos (treePolynomial_pos G hz) (treePolynomial_pos G one_pos)).ne' hprod

theorem sum_param (G : SimpleGraph (Option V)) [DecidableRel G.Adj] :
    ∑ i, param G i = mean G := by
  simp only [param, ← Finset.sum_div, mean]
  congr 1
  calc
    _ = (G.lapMatrix ℝ).trace := ((G.isHermitian_lapMatrix ℝ).trace_eq_sum_eigenvalues).symm
    (G.lapMatrix ℝ).trace = ∑ i, (G.degree i : ℝ) := by
      simp [Matrix.trace, SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix]
    _ = _ := by exact_mod_cast G.sum_degrees_eq_twice_card_edges

private theorem trace_square_spectral (G : SimpleGraph (Option V)) [DecidableRel G.Adj] :
    ((G.lapMatrix ℝ)^2).trace = ∑ i, ((G.isHermitian_lapMatrix ℝ).eigenvalues i)^2 := by
  let h := G.isHermitian_lapMatrix ℝ
  rw [← trace_conjugate (star h.eigenvectorUnitary), map_pow,
      h.conjStarAlgAut_star_eigenvectorUnitary, pow_two, diagonal_mul_diagonal, trace_diagonal]
  apply Finset.sum_congr rfl; intro i _; rw [pow_two]; rfl

private theorem trace_square_degrees (G : SimpleGraph (Option V)) [DecidableRel G.Adj] :
    ((G.lapMatrix ℝ)^2).trace = ∑ i, ((G.degree i : ℝ)^2 + G.degree i) := by
  rw [pow_two]
  apply Finset.sum_congr rfl; intro i _
  change (∑ j, G.lapMatrix ℝ i j * G.lapMatrix ℝ j i) = _
  rw [G.degree_eq_sum_if_adj (R:=ℝ) i]
  have term (j : Option V) : G.lapMatrix ℝ i j * G.lapMatrix ℝ j i =
      (if i=j then (G.degree i : ℝ)^2 else 0) + (if G.Adj i j then 1 else 0) := by
    by_cases h : i=j
    · subst j; simp [SimpleGraph.lapMatrix,SimpleGraph.degMatrix,SimpleGraph.adjMatrix,pow_two]
    · by_cases he : G.Adj i j <;>
        simp [SimpleGraph.lapMatrix,SimpleGraph.degMatrix,SimpleGraph.adjMatrix,
          h,Ne.symm h,he,G.adj_comm j i]
  simp_rw [term]
  rw [Finset.sum_add_distrib]
  simp [G.degree_eq_sum_if_adj (R:=ℝ) i]

theorem sum_param_sq (G : SimpleGraph (Option V)) [DecidableRel G.Adj] :
    ∑ i, (param G i)^2 = (∑ i, ((G.degree i : ℝ)^2 + G.degree i)) / (population V)^2 := by
  simp_rw [param, div_pow]
  rw [← Finset.sum_div, ← trace_square_degrees, trace_square_spectral]

theorem sum_param_sq_le (G : SimpleGraph (Option V)) [DecidableRel G.Adj] :
    ∑ i, (param G i)^2 ≤ ((G.maxDegree : ℝ)+1) / population V * mean G := by
  rw [sum_param_sq, mean]
  have hs : (∑ i, (G.degree i : ℝ)) = 2 * (G.edgeFinset.card : ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  rw [← hs]
  have hn : 0 < population V := by unfold population; positivity
  rw [div_mul_div_comm, ← pow_two]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum; intro i _
  have hd : (G.degree i : ℝ) ≤ G.maxDegree := by exact_mod_cast G.degree_le_maxDegree i
  nlinarith [mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (α:=ℝ) (G.degree i))]

end CayleyOverlap

end
end

/-! ## TreeProbability -/
section

noncomputable section
namespace CayleyOverlap
open Finset
open scoped Classical BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Number of trees having exactly k marked edges, divided by the number of all trees. -/
def treeMass (G : SimpleGraph (Option V)) [DecidableRel G.Adj] (k : ℕ) : ℝ :=
  (∑ f : V → Option V, if Rooted f ∧ k = overlap G f then (1:ℝ) else 0) / treePolynomial G 1

def poissonMass (m : ℝ) (k : ℕ) : ℝ := Real.exp (-m) * m^k / k.factorial

theorem treeMass_hasSum (G : SimpleGraph (Option V)) [DecidableRel G.Adj] (z : ℝ) :
    HasSum (fun k => treeMass G k * z^k) (treePolynomial G z/treePolynomial G 1) := by
  classical
  let N := range (Fintype.card V + 1)
  have ho (f : V → Option V) : overlap G f ∈ N := by
    apply mem_range.mpr
    exact Nat.lt_succ_of_le (Finset.card_filter_le .. |>.trans_eq (Finset.card_univ))
  have hs : HasSum (fun k => treeMass G k*z^k) (∑ k ∈ N, treeMass G k*z^k) :=
    hasSum_sum_of_ne_finset_zero fun k hk => by
      have hl (f) : k ≠ overlap G f := fun h => hk (h ▸ ho f)
      simp [treeMass,hl]
  convert hs using 1
  simp only [treeMass,div_mul_eq_mul_div, ← Finset.sum_div]
  congr 1
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro f _
  by_cases h : Rooted f <;> simp [h,ho f,ite_mul]

theorem poissonMass_hasSum (m z : ℝ) :
    HasSum (fun k => poissonMass m k*z^k) (Real.exp (-(1-z)*m)) := by
  convert! (NormedSpace.expSeries_div_hasSum_exp (m*z)).mul_left (Real.exp (-m)) using 1
  · ext k; simp [poissonMass,mul_pow]; ring
  · rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add]; congr 1; ring

theorem treeMass_mem (G : SimpleGraph (Option V)) [DecidableRel G.Adj] (k : ℕ) :
    0 ≤ treeMass G k ∧ treeMass G k ≤ 1 := by
  have hnon (j) : 0 ≤ treeMass G j := by
    apply div_nonneg _ (treePolynomial_pos G one_pos).le
    apply Finset.sum_nonneg; intro _ _; split_ifs <;> norm_num
  have hsum : HasSum (treeMass G) 1 := by
    simpa [div_self (treePolynomial_pos G one_pos).ne'] using treeMass_hasSum G 1
  refine ⟨hnon _, ?_⟩
  calc
    treeMass G k ≤ ∑' j, treeMass G j := hsum.summable.le_tsum k (fun i _ => hnon i)
    _ = _ := hsum.tsum_eq

theorem poissonMass_mem {m : ℝ} (hm : 0 ≤ m) (k : ℕ) :
    0 ≤ poissonMass m k ∧ poissonMass m k ≤ 1 := by
  have hn (j) : 0 ≤ poissonMass m j := by unfold poissonMass; positivity
  have hsum : HasSum (poissonMass m) 1 := by simpa using poissonMass_hasSum m 1
  refine ⟨hn _, ?_⟩
  calc
    poissonMass m k ≤ ∑' j, poissonMass m j := hsum.summable.le_tsum k (fun i _ => hn i)
    _ = _ := hsum.tsum_eq

theorem degree_pgf_bound (G : SimpleGraph (Option V)) [DecidableRel G.Adj]
    {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    |treePolynomial G z / treePolynomial G 1 - Real.exp (-(1-z)*mean G)| ≤
      (1-z)*(((G.maxDegree : ℝ)+1)/population V) := by
  let a := 1-z
  have ha : 0 ≤ a := sub_nonneg.mpr hz1
  have ha1 : a ≤ 1 := by dsimp [a]; linarith
  have hm : 0 ≤ mean G := by unfold mean population; positivity
  have hΔ : 0 ≤ ((G.maxDegree : ℝ)+1)/population V := by unfold population; positivity
  have h := pgf_product_estimate (param G) (param_nonneg G) (param_le_one G) ha ha1
  rw [sum_param] at h
  have hp : ∏ i, (1-a*param G i) = treePolynomial G z / treePolynomial G 1 := by
    rw [treePolynomial_prod]
    apply Finset.prod_congr rfl; intro i _; dsimp [a]; ring
  rw [hp] at h
  change |treePolynomial G z / treePolynomial G 1 - Real.exp (-a*mean G)| ≤ a*_
  simp only [neg_mul]
  rw [abs_sub_comm, abs_of_nonneg h.1]
  have hscale := mul_le_mul_of_nonneg_left (sum_param_sq_le G)
      (mul_nonneg (Real.exp_pos (-(a*mean G))).le (sq_nonneg a))
  have hμ : Real.exp (-(a*mean G))*(a*mean G) ≤ 1 := by
    rw [Real.exp_neg, inv_mul_le_one₀ (Real.exp_pos _)]
    linarith [Real.add_one_le_exp (a*mean G)]
  have hh := mul_le_mul_of_nonneg_right hμ (mul_nonneg ha hΔ)
  nlinarith only [h.2.trans hscale, hh]
end CayleyOverlap

end
end

/-! ## ZeroOverlap -/
section

noncomputable section
namespace CayleyOverlap
open Finset
open scoped Classical BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem factor_zero_upper {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    1-p ≤ Real.exp (-p-p^2/4) := by
  have h := Real.one_sub_le_exp_neg (p/2)
  have hsq := mul_self_le_mul_self (show 0 ≤ 1-p/2 by linarith) h
  rw [← Real.exp_add, show -(p/2) + -(p/2) = -p by ring] at hsq
  have hsmall : Real.exp (-p) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hbase : 1-p ≤ Real.exp (-p)*(1-p^2/4) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hsmall) (sq_nonneg p)]
  calc
    _ ≤ _ := hbase
    _ ≤ Real.exp (-p)*Real.exp (-(p^2/4)) :=
      mul_le_mul_of_nonneg_left (Real.one_sub_le_exp_neg _) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; rfl

theorem maxDegree_sq_le_sum_param_sq (G : SimpleGraph (Option V)) [DecidableRel G.Adj] :
    ((G.maxDegree : ℝ)/population V)^2 ≤ ∑ i, (param G i)^2 := by
  rw [sum_param_sq, div_pow]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  obtain ⟨i,hi⟩ := G.exists_maximal_degree_vertex
  rw [hi]
  calc
    (G.degree i : ℝ)^2 ≤ (G.degree i : ℝ)^2 + G.degree i := le_add_of_nonneg_right (Nat.cast_nonneg _)
    _ ≤ _ := Finset.single_le_sum (f:=fun j => (G.degree j : ℝ)^2 + G.degree j)
      (fun _ _ => by positivity) (mem_univ i)

theorem treeMass_zero (G : SimpleGraph (Option V)) [DecidableRel G.Adj] :
    treeMass G 0 = treePolynomial G 0/treePolynomial G 1 := by
  have h := (treeMass_hasSum G 0).tsum_eq
  simpa [zero_pow_eq] using h

theorem zero_degree_lower_bound (G : SimpleGraph (Option V)) [DecidableRel G.Adj] :
    Real.exp (-mean G) * (1-Real.exp (-((G.maxDegree : ℝ)/population V)^2/4)) ≤
      poissonMass (mean G) 0 - treeMass G 0 := by
  have h := Finset.prod_le_prod (s:=univ) (f:=fun i => 1-param G i)
    (g:=fun i => Real.exp (-param G i-(param G i)^2/4))
    (fun i _ => sub_nonneg.mpr (param_le_one G i))
    (fun i _ => factor_zero_upper (param_nonneg G i) (param_le_one G i))
  rw [← Real.exp_sum, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.sum_div,
    sum_param] at h
  have hzero : treeMass G 0 = ∏ i, (1-param G i) := by
    rw [treeMass_zero, treePolynomial_prod]; simp [sub_eq_add_neg]
  rw [← hzero] at h
  have he : treeMass G 0 ≤ Real.exp (-mean G)*Real.exp (-((G.maxDegree : ℝ)/population V)^2/4) := by
    rw [← Real.exp_add]
    apply h.trans (Real.exp_le_exp.mpr ?_)
    linarith [maxDegree_sq_le_sum_param_sq G]
  simp [poissonMass]
  linarith
end CayleyOverlap

end
end

/-! ## CayleyTreeOverlap -/
section

/-! # Bender and Canfield's degree question for overlap with a uniform labelled tree

Hrishikesh Huilgolkar. In the sequence below the graph at index n has n+1 vertices.
The original assertion concerns each fixed k and allows the Poisson mean to vary.
-/

noncomputable section
namespace CayleyOverlap
open Filter Finset
open scoped Topology BigOperators Classical

abbrev GraphSequence := (n : ℕ) → SimpleGraph (Option (Fin n))

def degreeRatio (G : GraphSequence) (n : ℕ) : ℝ := ((G n).maxDegree : ℝ) / population (Fin n)

/-- On every bounded-mean regime the maximum degree is a vanishing fraction of the vertex count. -/
def boundedMeanCriterion (G : GraphSequence) : Prop :=
  ∀ M ε : ℝ, 0 < ε → ∀ᶠ n in atTop, mean (G n) ≤ M → degreeRatio G n < ε

def pointwisePoisson (G : GraphSequence) : Prop :=
  ∀ k : ℕ, Tendsto (fun n => treeMass (G n) k - poissonMass (mean (G n)) k) atTop (𝓝 0)

private theorem inv_population_limit : Tendsto (fun n => 1 / population (Fin n)) atTop (𝓝 0) := by
  simpa [population] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))

private theorem pgf_nonnegative_error (G : GraphSequence) (n : ℕ) {z : ℝ} (hz : 0 ≤ z)
    (hz1 : z ≤ 1) : treePolynomial (G n) z/treePolynomial (G n) 1 ≤ Real.exp (-(1-z)*mean (G n)) := by
  have h := (pgf_product_estimate (param (G n)) (param_nonneg (G n)) (param_le_one (G n))
    (sub_nonneg.mpr hz1) (by linarith : 1-z ≤ 1)).1
  rw [sum_param] at h
  rw [treePolynomial_prod, neg_mul]
  apply le_trans _ (sub_nonneg.mp h)
  apply le_of_eq
  apply Finset.prod_congr rfl; intro i _; ring

theorem pointwise_of_boundedMeanCriterion (G : GraphSequence) (h : boundedMeanCriterion G) :
    pointwisePoisson G := by
  apply coefficients_of_pgf (fun n k => treeMass (G n) k - poissonMass (mean (G n)) k)
  · intro n k
    have h1 := treeMass_mem (G n) k
    have h2 := poissonMass_mem (m:=mean (G n)) (by unfold mean population; positivity) k
    rw [abs_le]; constructor <;> linarith
  · intro z hz hz1
    have ha : 0 < 1-z := by linarith
    have hb : 1-z ≤ 1 := by linarith
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let M := 2 / ((1-z)*ε)
    have hM : 0 < M := by dsimp [M]; positivity
    filter_upwards [h M (ε/2) (by positivity),
      Metric.tendsto_nhds.mp inv_population_limit (ε/2) (by positivity)] with n hd hi
    rw [Real.dist_eq,sub_zero] at hi ⊢
    rw [abs_of_nonneg (by unfold population; positivity : 0 ≤ 1/population (Fin n))] at hi
    have hpgf : (∑' j, (treeMass (G n) j - poissonMass (mean (G n)) j)*z^j) =
        treePolynomial (G n) z / treePolynomial (G n) 1 - Real.exp (-(1-z)*mean (G n)) := by
      simpa only [sub_mul] using ((treeMass_hasSum (G n) z).sub (poissonMass_hasSum (mean (G n)) z)).tsum_eq
    rw [hpgf]
    by_cases hm : mean (G n) ≤ M
    · apply (degree_pgf_bound (G n) hz.le (by linarith)).trans_lt
      have he : (((G n).maxDegree : ℝ)+1) / population (Fin n) =
          degreeRatio G n + 1/population (Fin n) := by rw [degreeRatio,add_div]
      rw [he]
      have hr : 0 ≤ degreeRatio G n := by unfold degreeRatio population; positivity
      have hi0 : 0 ≤ 1/population (Fin n) := by unfold population; positivity
      exact (mul_le_of_le_one_left (add_nonneg hr hi0) hb).trans_lt (by linarith [hd hm])
    · have hsmall : Real.exp (-(1-z)*mean (G n)) < ε := by
        have hm' : M < mean (G n) := lt_of_not_ge hm
        have hlt : 2 < (1-z)*mean (G n)*ε := by
          dsimp [M] at hm'
          have := (div_lt_iff₀ (mul_pos ha hε)).mp hm'
          nlinarith
        rw [neg_mul, Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) hε]
        rw [← one_div]
        apply (div_lt_iff₀ hε).mpr ?_ |>.trans_le (Real.add_one_le_exp _)
        nlinarith
      rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (pgf_nonnegative_error G n hz.le (by linarith)))]
      have ht := div_pos (treePolynomial_pos (G n) hz) (treePolynomial_pos (G n) one_pos)
      linarith

theorem boundedMeanCriterion_of_zero (G : GraphSequence)
    (h : Tendsto (fun n => treeMass (G n) 0-poissonMass (mean (G n)) 0) atTop (𝓝 0)) :
    boundedMeanCriterion G := by
  intro M ε hε
  let δ := Real.exp (-M) * (1-Real.exp (-ε^2/4))
  have hc : 0 < 1-Real.exp (-ε^2/4) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [sq_pos_of_pos hε]))
  have hδ : 0 < δ := mul_pos (Real.exp_pos _) hc
  filter_upwards [Metric.tendsto_nhds.mp h δ hδ] with n hn
  intro hm
  by_contra! hbad
  have hratio : ε^2 ≤ (degreeRatio G n)^2 := by nlinarith [sq_nonneg (degreeRatio G n-ε)]
  have hlow : δ ≤ poissonMass (mean (G n)) 0 - treeMass (G n) 0 := by
    apply le_trans _ (zero_degree_lower_bound (G n))
    apply mul_le_mul (Real.exp_le_exp.mpr (by linarith)) _ hc.le (Real.exp_pos _).le
    unfold degreeRatio at hratio
    have := Real.exp_le_exp.mpr (show -(((G n).maxDegree : ℝ)/population (Fin n))^2/4 ≤ -ε^2/4 by linarith)
    linarith
  rw [Real.dist_eq,sub_zero,abs_sub_comm] at hn
  linarith [le_abs_self (poissonMass (mean (G n)) 0-treeMass (G n) 0)]

theorem pointwisePoisson_iff (G : GraphSequence) : pointwisePoisson G ↔ boundedMeanCriterion G :=
  ⟨fun h => boundedMeanCriterion_of_zero G (h 0), pointwise_of_boundedMeanCriterion G⟩

/-- The original degree bound can be relaxed to every sublinear maximum degree. -/
theorem bender_canfield (G : GraphSequence)
    (hΔ : Tendsto (degreeRatio G) atTop (𝓝 0)) : pointwisePoisson G := by
  apply pointwise_of_boundedMeanCriterion
  intro M ε hε
  filter_upwards [Metric.tendsto_nhds.mp hΔ ε hε] with n hn
  intro _
  rw [Real.dist_eq,sub_zero] at hn
  exact (le_abs_self _).trans_lt hn

end CayleyOverlap

end
end

/-! ## BenderCanfield -/
section

/-! # The degree criterion stated directly in terms of undirected labelled trees -/
noncomputable section
namespace CayleyOverlap
open Filter Finset SimpleGraph
open scoped Classical BigOperators Topology

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Uniform counting measure on simple undirected trees. The mark count is the cardinality of
the common edge set. -/
def graphMass (G : SimpleGraph (Option V)) (k : ℕ) : ℝ :=
  (Nat.card {T : {S : SimpleGraph (Option V) // S.IsTree} //
    Nat.card (T.1 ⊓ G).edgeSet = k} : ℝ) / Nat.card {S : SimpleGraph (Option V) // S.IsTree}

theorem graphMass_eq_treeMass (G : SimpleGraph (Option V)) [DecidableRel G.Adj] (k : ℕ) :
    graphMass G k = treeMass G k := by
  classical
  let e := rootedTreeEquiv (V:=V)
  let h : ∀ f : {f : V → Option V // Rooted f}, k = overlap G f.1 ↔
      Nat.card ((e f).1 ⊓ G).edgeSet = k := by
    intro f
    rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
    change k = overlap G f.1 ↔ ((parentGraph f.1 f.2 ⊓ G).edgeFinset).card = k
    rw [parent_edges]; exact eq_comm
  let P : (V → Option V) → Prop := fun f => k = overlap G f
  let Q : {S : SimpleGraph (Option V) // S.IsTree} → Prop :=
    fun T => Nat.card (T.1 ⊓ G).edgeSet = k
  let e1 := (Equiv.subtypeSubtypeEquivSubtypeInter (Rooted (V:=V)) P).symm
  let e2 := Equiv.subtypeEquiv (p:=fun f => P f.1) (q:=Q) e h
  let en := e1.trans e2
  rw [graphMass,← Nat.card_congr en, ← Nat.card_congr e, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_subtype, Fintype.card_subtype, Finset.card_filter,
    Finset.card_filter]
  simp [treeMass,treePolynomial,P]

/-- Bender–Canfield's fixed-k statement, for trees represented as Mathlib undirected simple graphs. -/
theorem undirected_degree_criterion (G : GraphSequence) :
    (∀ k : ℕ, Tendsto (fun n => graphMass (G n) k - poissonMass (mean (G n)) k) atTop (𝓝 0)) ↔
      boundedMeanCriterion G := by
  simpa only [graphMass_eq_treeMass, pointwisePoisson] using pointwisePoisson_iff G

theorem sublinear_maximum_degree (G : GraphSequence)
    (hΔ : Tendsto (degreeRatio G) atTop (𝓝 0)) (k : ℕ) :
    Tendsto (fun n => graphMass (G n) k - poissonMass (mean (G n)) k) atTop (𝓝 0) := by
  simpa only [graphMass_eq_treeMass] using bender_canfield G hΔ k

end CayleyOverlap

end
end

/-! ## StarSharpness -/
section

noncomputable section
namespace CayleyOverlap
open Finset SimpleGraph Filter
open scoped Classical Topology BigOperators

private def starRel {n : ℕ} (s : Finset (Fin n)) : Option (Fin n) → Option (Fin n) → Prop
  | none, some i => i ∈ s
  | some i, none => i ∈ s
  | _, _ => False

private def starGraph {n : ℕ} (s : Finset (Fin n)) : SimpleGraph (Option (Fin n)) where
  Adj := starRel s
  symm.symm a b := by cases a <;> cases b <;> exact id
  loopless.irrefl x := by cases x <;> simp [starRel]

private theorem star_degree_root {n : ℕ} (s : Finset (Fin n)) :
    (starGraph s).degree none = s.card := by
  rw [show (starGraph s).degree none = (∑ j, if (starGraph s).Adj none j then 1 else 0) from
      (starGraph s).degree_eq_sum_if_adj (R:=ℕ) none, Fintype.sum_option]
  simp [starGraph,starRel]
  calc
    _ = ∑ i : Fin n, if i∈s then (1:ℕ) else 0 := by
      apply Finset.sum_congr rfl; intro i _; split <;> rename_i hi <;> simp [hi]
    _ = s.card := by simp

private theorem star_degree_leaf {n : ℕ} (s : Finset (Fin n)) (i : Fin n) :
    (starGraph s).degree (some i) = if i∈s then 1 else 0 := by
  rw [show (starGraph s).degree (some i) = (∑ j, if (starGraph s).Adj (some i) j then 1 else 0)
      from (starGraph s).degree_eq_sum_if_adj (R:=ℕ) (some i), Fintype.sum_option]
  simp [starGraph,starRel]; split <;> rename_i hi <;> simp [hi]

private theorem star_degree {n : ℕ} (s : Finset (Fin n)) : (starGraph s).maxDegree = s.card := by
  apply le_antisymm _ (star_degree_root s ▸ (starGraph s).degree_le_maxDegree none)
  apply (starGraph s).maxDegree_le_of_forall_degree_le
  rintro (_|i)
  · exact (star_degree_root s).le
  · rw [star_degree_leaf]; split_ifs with h
    · exact Finset.card_pos.mpr ⟨i,h⟩
    · omega

private theorem star_edges {n : ℕ} (s : Finset (Fin n)) : (starGraph s).edgeFinset.card=s.card := by
  have h := (starGraph s).sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_option,star_degree_root] at h
  simp [star_degree_leaf] at h
  omega

private def leaves (n d : ℕ) (hd : d ≤ n) : Finset (Fin n) :=
  Finset.univ.map (Fin.castLEEmb hd)

/-- At index n this is a single star with floor(n/m) leaves, all remaining vertices isolated. -/
def thinStars (m : ℕ) : GraphSequence := fun n => starGraph (leaves n (n/m) (Nat.div_le_self ..))

private theorem thinStars_ratio (n m : ℕ) :
    degreeRatio (thinStars m) n = ((n/m : ℕ):ℝ) / (n+1) := by
  unfold degreeRatio thinStars
  let s := leaves n (n/m) (Nat.div_le_self ..)
  have h : (starGraph s).maxDegree = n/m := by rw [star_degree]; simp [s,leaves]
  change (↑(starGraph s).maxDegree : ℝ)/population (Fin n) = _
  rw [h]; simp [population]

private theorem thinStars_mean (n m : ℕ) : mean (thinStars m n) ≤ 2 := by
  unfold mean thinStars
  let s := leaves n (n/m) (Nat.div_le_self ..)
  have h : (starGraph s).edgeFinset.card = n/m := by rw [star_edges]; simp [s,leaves]
  change 2*(↑(starGraph s).edgeFinset.card : ℝ)/population (Fin n) ≤ 2
  rw [h]; simp only [population,Fintype.card_fin]
  apply (div_le_iff₀ (by positivity)).mpr
  have : ((n/m : ℕ):ℝ) ≤ n := by exact_mod_cast Nat.div_le_self n m
  linarith

/-- No positive linear allowance on the maximum degree is sufficient, even for uniformly
bounded means and even if only overlap zero is tested. -/
theorem positive_linear_allowance_fails {α : ℝ} (hα : 0 < α) :
    ∃ G : GraphSequence, (∀ n, degreeRatio G n ≤ α) ∧ (∀ n, mean (G n) ≤ 2) ∧
      ¬ Tendsto (fun n => graphMass (G n) 0 - poissonMass (mean (G n)) 0) atTop (𝓝 0) := by
  obtain ⟨m, hm⟩ := exists_nat_gt (1/α)
  have hmR : 0 < (m:ℝ) := lt_trans (by positivity : 0 < 1/α) hm
  have hmN : 0 < m := by exact_mod_cast hmR
  refine ⟨thinStars m,?_,fun n => thinStars_mean n m,?_⟩
  · intro n
    rw [thinStars_ratio]
    have hdiv : ((n/m:ℕ):ℝ)*m ≤ n := by exact_mod_cast Nat.div_mul_le_self n m
    have hmα := (div_lt_iff₀ hα).mp hm
    apply le_trans _ ((div_le_iff₀ hmR).mpr (by linarith : 1 ≤ α*m) : 1/(m:ℝ) ≤ α)
    apply (div_le_div_iff₀ (by positivity) hmR).mpr; linarith
  · intro hlim
    simp only [graphMass_eq_treeMass] at hlim
    have hh := boundedMeanCriterion_of_zero (thinStars m) hlim 2 (1/(2*m)) (by positivity)
    obtain ⟨n,hn,hN⟩ := (hh.and (eventually_ge_atTop m)).exists
    specialize hn (thinStars_mean n m)
    rw [thinStars_ratio] at hn
    have hf := Nat.lt_mul_div_succ n hmN
    have hd : 1 ≤ n / m := (Nat.one_le_div_iff hmN).mpr hN
    have hni : n+1 ≤ (n/m)*(2*m) := by nlinarith [Nat.mul_le_mul_left m hd]
    have hcast : (n:ℝ)+1 ≤ ((n/m:ℕ):ℝ)*(2*m) := by exact_mod_cast hni
    have := (div_lt_div_iff₀ (by positivity : 0 < (n:ℝ)+1) (by positivity : 0 < 2*(m:ℝ))).mp hn
    linarith

end CayleyOverlap

end
end

theorem OMA.solution : type_of% @OMA.S_bender_canfield_degree_scale_tree_overlap.main := by
  exact ⟨CayleyOverlap.undirected_degree_criterion, fun _ hα => CayleyOverlap.positive_linear_allowance_fails hα⟩
