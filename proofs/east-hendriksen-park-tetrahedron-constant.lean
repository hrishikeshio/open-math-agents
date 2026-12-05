import OMAStatements.S_east_hendriksen_park_tetrahedron_constant
import Mathlib


/-!
# The labeled fixed-perimeter integer tetrahedron count

Hrishikesh Huilgolkar. The six coordinates correspond to the edges 01,
02, 03, 12, 13, and 23 in East, Hendriksen and Park's labeled form of
Conjecture 4.2. The three columns of a real matrix give the vectors from
vertex zero to the other vertices. Its nonzero determinant asserts that
the tetrahedron has positive three-dimensional volume.
-/

namespace TetrahedronGeometry
open Matrix Finset
open scoped MatrixOrder Matrix

abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ
abbrev Six := Fin 6 → ℝ
def sqColumn (M : Mat) (i : Fin 3) := ∑ k, (M k i)^2
def sqBetween (M : Mat) (i j : Fin 3) := ∑ k, (M k i-M k j)^2
def squaredEdges (M : Mat) : Six :=
  ![sqColumn M 0,sqColumn M 1,sqColumn M 2,sqBetween M 0 1,sqBetween M 0 2,sqBetween M 1 2]

noncomputable def fromSquared (a : Six) : Mat :=
  !![a 0,(a 0+a 1-a 3)/2,(a 0+a 2-a 4)/2;
     (a 0+a 1-a 3)/2,a 1,(a 1+a 2-a 5)/2;
     (a 0+a 2-a 4)/2,(a 1+a 2-a 5)/2,a 2]
def readGram (g : Mat) : Six :=
  ![g 0 0,g 1 1,g 2 2,g 0 0+g 1 1-2*g 0 1,g 0 0+g 2 2-2*g 0 2,g 1 1+g 2 2-2*g 1 2]

theorem read_fromSquared (a : Six) : readGram (fromSquared a)=a := by
  funext i
  fin_cases i <;> simp [readGram,fromSquared] <;> ring

theorem column_gram (M : Mat) : fromSquared (squaredEdges M)=M.transpose*M := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [fromSquared,squaredEdges,sqColumn,sqBetween,Matrix.mul_apply,Fin.sum_univ_three] <;> ring

/-- A realization by four affinely independent points in Euclidean 3-space
after translating the vertex labeled zero to the origin. -/
def Realizes (lengths : Six) : Prop :=
  (∀ i, 0 < lengths i) ∧ ∃ M : Mat, M.det ≠ 0 ∧ squaredEdges M = fun i => (lengths i)^2
noncomputable def gram (lengths : Six) := fromSquared (fun i => (lengths i)^2)

theorem realizes_iff_gram_posDef (lengths : Six) :
    Realizes lengths ↔ (∀ i, 0 < lengths i) ∧ (gram lengths).PosDef := by
  constructor
  · rintro ⟨hL,M,hd,hm⟩
    refine ⟨hL,?_⟩
    have he : gram lengths=M.transpose*M := by rw [gram,←hm,column_gram]
    rw [he]
    have ht : M.conjTranspose=M.transpose := by ext i j; simp
    rw [←ht]
    exact (Matrix.posSemidef_conjTranspose_mul_self M).posDef_iff_det_ne_zero.mpr
      (by rw [ht,Matrix.det_mul,Matrix.det_transpose]; exact mul_ne_zero hd hd)
  · rintro ⟨hL,hP⟩
    let g := gram lengths
    let M := CFC.sqrt g
    have hp : 0≤g := hP.posSemidef.nonneg
    have hsym : M.transpose=M := by
      have hh := (CFC.sqrt_nonneg g).posSemidef.isHermitian.eq
      have ht : (CFC.sqrt g).conjTranspose=(CFC.sqrt g).transpose := by ext i j; simp
      simpa only [ht,M] using hh
    have he : M.transpose*M=g := by rw [hsym]; exact CFC.sqrt_mul_sqrt_self g hp
    have hd : M.det ≠ 0 := by
      have hg : g.det≠0 := hP.posSemidef.posDef_iff_det_ne_zero.mp hP
      rw [←he,Matrix.det_mul,Matrix.det_transpose] at hg
      exact (mul_ne_zero_iff.mp hg).1
    refine ⟨hL,M,hd,?_⟩
    have h : fromSquared (squaredEdges M)=fromSquared (fun i => (lengths i)^2) := (column_gram M).trans he
    have hh := congrArg readGram h
    simpa only [read_fromSquared] using hh

abbrev IntEdges (n : ℕ) := Fin 6 → Fin (n+1)
abbrev FiveEdges (n : ℕ) := Fin 5 → Fin (n+1)
def valid (n : ℕ) (l : IntEdges n) : Prop :=
  (∑ i, (l i).val)=n ∧ Realizes (fun i => ((l i).val:ℝ))
noncomputable def labeledCount (n : ℕ) : ℕ :=
  Nat.card {l : IntEdges n // valid n l}

/-- The sixth edge is fixed by the first five edges and the perimeter. -/
def complete (n : ℕ) (g : FiveEdges n) : IntEdges n :=
  Fin.snoc g ⟨n-∑ i, (g i).val,by omega⟩

theorem complete_init (n : ℕ) (l : IntEdges n) (hl : valid n l) :
    complete n (Fin.init l)=l := by
  have h := hl.1
  rw [Fin.sum_univ_castSucc] at h
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · apply Fin.ext
    simp only [complete,Fin.snoc_last,Fin.init]
    omega
  · simp [complete,Fin.init]

/-- An exact finite-grid formulation of the geometric labeled count. -/
theorem labeled_count_grid (n : ℕ) :
    labeledCount n = Nat.card {g : FiveEdges n // valid n (complete n g)} := by
  apply Nat.card_congr
  refine { toFun := fun l => ⟨Fin.init l.1,by rw [complete_init _ l.1 l.2]; exact l.2⟩
           invFun := fun g => ⟨complete n g.1,g.2⟩
           left_inv := fun l => Subtype.ext (complete_init n _ l.2)
           right_inv := fun g => Subtype.ext ?_ }
  funext i
  simp [complete,Fin.init]

private lemma scale_squared (c : ℝ) (M : Mat) :
    squaredEdges (c • M)=fun i => c^2*squaredEdges M i := by
  funext i
  fin_cases i <;> simp [squaredEdges,sqColumn,sqBetween,Fin.sum_univ_three] <;> ring

theorem scale_realization {l : Six} (hl : Realizes l) (c : ℝ) (hc : 0<c) :
    Realizes (fun i => c*l i) := by
  obtain ⟨h,M,hd,hm⟩ := hl
  refine ⟨fun i => mul_pos hc (h i),c • M,?_,?_⟩
  · rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ hc.ne') hd
  · rw [scale_squared,hm]
    funext i
    ring

theorem scale_iff (l : Six) (c : ℝ) (hc : 0<c) :
    Realizes (fun i => c*l i) ↔ Realizes l := by
  refine ⟨fun h => ?_,fun h => scale_realization h _ hc⟩
  simpa [←mul_assoc,hc.ne'] using scale_realization h c⁻¹ (inv_pos.mpr hc)

/-- A five-dimensional slice; the sixth normalized edge is the
remaining length of a stick of total length one. -/
def Region (x : Fin 5 → ℝ) : Prop := Realizes (Fin.snoc x (1-∑ i,x i))
noncomputable def meshPoint (n : ℕ) (g : FiveEdges n) (i : Fin 5) : ℝ := (g i).val/n

theorem mesh_valid_iff {n : ℕ} (hn : 0<n) (g : FiveEdges n) :
    valid n (complete n g) ↔ Region (meshPoint n g) := by
  let m := ∑ i, (g i).val
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hsum : (∑ i, meshPoint n g i) = (m:ℝ)/n := by
    simp [meshPoint,m,Finset.sum_div]
  have hm (h : m ≤ n) : (fun i => ((complete n g i).val:ℝ)/n) =
      Fin.snoc (meshPoint n g) (1-∑ i, meshPoint n g i) := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [complete,Fin.snoc_last,hsum]
      change ((n-m:ℕ):ℝ)/n=1-(m:ℝ)/n
      rw [Nat.cast_sub h]
      field_simp
    · simp [complete,meshPoint]
  have hscale : Realizes (fun i => ((complete n g i).val:ℝ)/n) ↔
      Realizes (fun i => ((complete n g i).val:ℝ)) := by
    simpa [div_eq_mul_inv,mul_comm] using
      scale_iff (fun i => ((complete n g i).val:ℝ)) (n:ℝ)⁻¹ (inv_pos.mpr hn')
  constructor
  · rintro ⟨hs,hr⟩
    have hh : m ≤ n := by
      rw [Fin.sum_univ_castSucc] at hs
      simpa only [complete,Fin.snoc_castSucc] using (hs ▸ Nat.le_add_right _ _)
    unfold Region
    rw [← hm hh]
    exact hscale.mpr hr
  · intro h
    have hh := h.1 (Fin.last 5)
    simp only [Fin.snoc_last,hsum] at hh
    have hm' : m ≤ n := by
      have hm1 : (m:ℝ)/n<1 := by linarith
      have := (div_lt_one hn').mp hm1
      exact_mod_cast this.le
    refine ⟨?_,hscale.mp ?_⟩
    · rw [Fin.sum_univ_castSucc]
      simp only [complete,Fin.snoc_last,Fin.snoc_castSucc]
      change m+(n-m)=n
      omega
    · rwa [hm hm']

theorem count_unit_mesh {n : ℕ} (hn : 0<n) : labeledCount n =
    Nat.card {g : FiveEdges n // Region (meshPoint n g)} := by
  rw [labeled_count_grid]
  exact Nat.card_congr (Equiv.subtypeEquivRight (fun g => mesh_valid_iff hn g))

end TetrahedronGeometry
namespace TetrahedronGeometry
open Matrix Finset Polynomial MeasureTheory
open scoped Polynomial

/-- Eight times the Gram determinant, with the first and opposite edges
varying while their sum is fixed. This expression works over any real
algebra and hence also over the polynomial ring. -/
private def eightDet {R : Type*} [CommRing R] (x B C P Q K : R) : R :=
  let z := B+C-(K-x)^2
  8*x^2*B*C + 2*(x^2+P)*(x^2+Q)*z - 2*x^2*z^2 -
    2*B*(x^2+Q)^2-2*C*(x^2+P)^2

private noncomputable def fiberPolynomial (B C P Q K : ℝ) : ℝ[X] :=
  eightDet X (Polynomial.C B) (Polynomial.C C) (Polynomial.C P) (Polynomial.C Q) (Polynomial.C K)

private theorem fiber_eval (B C P Q K a : ℝ) :
    (fiberPolynomial B C P Q K).eval a=eightDet a B C P Q K := by
  simp [fiberPolynomial,eightDet]
  ring

/-- The sixth forward difference is the nonzero constant −4·6!. -/
private theorem sixth_diff (B C P Q K : ℝ) :
    eightDet 0 B C P Q K-6*eightDet 1 B C P Q K+15*eightDet 2 B C P Q K-
    20*eightDet 3 B C P Q K+15*eightDet 4 B C P Q K-6*eightDet 5 B C P Q K+
    eightDet 6 B C P Q K = -2880 := by unfold eightDet; ring

private theorem fiber_ne (B C P Q K : ℝ) : fiberPolynomial B C P Q K ≠ 0 := by
  intro h
  have hh (x : ℝ) : eightDet x B C P Q K=0 := by rw [←fiber_eval,h,Polynomial.eval_zero]
  have ht := sixth_diff B C P Q K
  simp [hh] at ht

noncomputable def sliceDet (a : ℝ) (v : Fin 4 → ℝ) : ℝ :=
  eightDet a ((v 0)^2) ((v 1)^2) ((v 0)^2-(v 2)^2) ((v 1)^2-(v 3)^2)
    (1-v 0-v 1-v 2-v 3)

theorem sliceDet_eq_gram (a : ℝ) (v : Fin 4 → ℝ) :
    sliceDet a v=8*(gram ![a,v 0,v 1,v 2,v 3,1-a-v 0-v 1-v 2-v 3]).det := by
  simp [sliceDet,eightDet,gram,fromSquared,Matrix.det_fin_three]
  ring

theorem finite_singular_fiber (v : Fin 4 → ℝ) : Set.Finite {a : ℝ | sliceDet a v=0} := by
  let p := fiberPolynomial ((v 0)^2) ((v 1)^2) ((v 0)^2-(v 2)^2)
      ((v 1)^2-(v 3)^2) (1-v 0-v 1-v 2-v 3)
  have hf := Polynomial.finite_setOfPred_isRoot (p:=p) (fiber_ne _ _ _ _ _)
  simpa only [Polynomial.IsRoot,p,fiber_eval,sliceDet] using hf

theorem ae_nonsingular_slice :
    ∀ᵐ z : ℝ × (Fin 4 → ℝ) ∂volume, sliceDet z.1 z.2≠0 := by
  have hM : MeasurableSet {z : ℝ × (Fin 4 → ℝ) | sliceDet z.1 z.2 ≠0} := by
    have hC : Continuous (fun z : ℝ × (Fin 4 → ℝ) => sliceDet z.1 z.2) := by
      unfold sliceDet eightDet
      fun_prop
    exact (isClosed_eq hC continuous_const).isOpen_compl.measurableSet
  apply (Measure.ae_prod_iff_ae_ae hM).mpr
  apply (Measure.ae_ae_comm hM).mpr
  exact Filter.Eventually.of_forall (fun v => by simpa [ae_iff] using (finite_singular_fiber v).measure_zero (μ:=volume))

/-- The determinant vanishes on a Lebesgue null set in the five edge
coordinates of the unit-perimeter chart. -/
theorem unit_gram_nonsingular :
    ∀ᵐ w : Fin 5 → ℝ ∂volume, (gram (Fin.snoc w (1-∑ i,w i))).det≠0 := by
  have h := (volume_preserving_piFinSuccAbove (fun _ : Fin 5 => ℝ) (0 : Fin 5)).quasiMeasurePreserving.ae ae_nonsingular_slice
  filter_upwards [h] with w hw
  change sliceDet (w 0) (fun j => w ((0 : Fin 5).succAbove j)) ≠ 0 at hw
  rw [sliceDet_eq_gram] at hw
  have he : Fin.snoc w (1-∑ i,w i) =
      ![w 0, w 1, w 2, w 3, w 4, 1-w 0-w 1-w 2-w 3-w 4] := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Fin.snoc_last]
      change 1-∑ i,w i=1-w 0-w 1-w 2-w 3-w 4
      simp [Fin.sum_univ_succ]
      ring
    · rw [Fin.snoc_castSucc]
      fin_cases j <;> rfl
  rw [he]
  exact (mul_ne_zero_iff.mp hw).2

end TetrahedronGeometry

namespace TetrahedronGeometry
open Matrix Finset Polynomial MeasureTheory
open scoped Matrix

private noncomputable def sym3 (a b c d e f : ℝ) : Mat := !![a,b,c;b,d,e;c,e,f]

/-- Sylvester's criterion in the concrete 3-dimensional model. -/
private theorem sym3_pos (a b c d e f : ℝ) :
    (sym3 a b c d e f).PosDef ↔ 0<a ∧ 0<a*d-b^2 ∧ 0<(sym3 a b c d e f).det := by
  let A := sym3 a b c d e f
  constructor
  · intro h
    have h2 := (h.submatrix (Fin.castSucc_injective (n:=2))).det_pos
    exact ⟨h.diag_pos (i:=0), by simpa [sym3,Matrix.det_fin_two,Matrix.submatrix,pow_two] using h2,h.det_pos⟩
  · rintro ⟨ha,hD,hdet⟩
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [sym3,Matrix.conjTranspose_apply]
    intro v hv
    let x:=v 0
    let y:=v 1
    let z:=v 2
    let D:=a*d-b^2
    have hQ : a*D*(star v ⬝ᵥ (A *ᵥ v)) =
        D*(a*x+b*y+c*z)^2+(D*y+(a*e-b*c)*z)^2+a*A.det*z^2 := by
      simp [A,sym3,D,x,y,z,Matrix.det_fin_three,dotProduct,Matrix.mulVec,Fin.sum_univ_three]
      ring
    have h00 : 0<D := hD
    have hff : 0<a*A.det := mul_pos ha hdet
    have hp : 0 < D*(a*x+b*y+c*z)^2+(D*y+(a*e-b*c)*z)^2+a*A.det*z^2 := by
      by_cases hz : z=0
      · by_cases hy : y=0
        · have hx : x ≠0 := by
            intro hx
            apply hv
            funext i
            fin_cases i
            · exact hx
            · exact hy
            · exact hz
          simpa [hz,hy] using mul_pos h00 (sq_pos_of_ne_zero (mul_ne_zero ha.ne' hx))
        · simp only [hz,mul_zero,add_zero,zero_pow (by decide : 2≠0)]
          exact add_pos_of_nonneg_of_pos (mul_nonneg h00.le (sq_nonneg _)) (sq_pos_of_ne_zero (mul_ne_zero h00.ne' hy))
      · exact add_pos_of_nonneg_of_pos (add_nonneg (mul_nonneg h00.le (sq_nonneg _)) (sq_nonneg _))
          (mul_pos hff (sq_pos_of_ne_zero hz))
    exact pos_of_mul_pos_right (hQ.symm ▸ hp) (mul_pos ha h00).le

noncomputable def unitLength (w : Fin 5 → ℝ) : Six := Fin.snoc w (1-∑ i,w i)

private lemma continuous_unit_length (i : Fin 6) : Continuous (fun w : Fin 5 → ℝ => unitLength w i) := by
  unfold unitLength
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Fin.snoc_last]
    fun_prop
  · simp only [Fin.snoc_castSucc]
    fun_prop

private lemma continuous_unit_gram (i j : Fin 3) :
    Continuous (fun w : Fin 5 → ℝ => gram (unitLength w) i j) := by
  fin_cases i <;> fin_cases j <;> simp [gram,fromSquared] <;>
    repeat' first | apply continuous_unit_length | exact continuous_const | apply Continuous.neg | apply Continuous.mul | apply Continuous.pow | apply Continuous.add

private lemma continuous_unit_det :
    Continuous (fun w : Fin 5 → ℝ => (gram (unitLength w)).det) := by
  simp only [Matrix.det_fin_three]
  repeat' first | apply continuous_unit_gram | exact continuous_const | apply Continuous.neg | apply Continuous.add | apply Continuous.sub | apply Continuous.mul

private lemma gram_conditions (w : Fin 5 → ℝ) :
    let G := gram (unitLength w)
    G.PosDef ↔ 0<G 0 0 ∧ 0<G 0 0*G 1 1-(G 0 1)^2 ∧ 0<G.det := by
  dsimp only
  apply sym3_pos

/-- The tetrahedral unit-perimeter region is open. -/
theorem isOpen_region : IsOpen {w : Fin 5 → ℝ | Region w} := by
  have hi : IsOpen {w : Fin 5 → ℝ | ∀ i, 0<unitLength w i} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (continuous_unit_length j)
  have he : {w : Fin 5 → ℝ | Region w} =
      {w | ∀ i, 0<unitLength w i} ∩ {w | 0<gram (unitLength w) 0 0} ∩
      {w | 0<gram (unitLength w) 0 0*gram (unitLength w) 1 1-(gram (unitLength w) 0 1)^2} ∩
      {w | 0<(gram (unitLength w)).det} := by
    ext w
    change Realizes (unitLength w) ↔ _
    have H := gram_conditions w
    dsimp only at H
    rw [realizes_iff_gram_posDef,H]
    simp only [Set.mem_inter_iff,Set.mem_ofPred_eq]
    tauto
  rw [he]
  exact ((hi.inter (isOpen_lt continuous_const (continuous_unit_gram _ _))).inter
    (isOpen_lt continuous_const (((continuous_unit_gram _ _).mul (continuous_unit_gram _ _)).sub
      ((continuous_unit_gram _ _).pow 2)))).inter (isOpen_lt continuous_const continuous_unit_det)
end TetrahedronGeometry


namespace TetrahedronGeometry
open Matrix Finset MeasureTheory Set
open scoped Matrix

private lemma sq_len_pos {l : Six} (h : (gram l).PosDef) (i : Fin 6) : 0<(l i)^2 := by
  have hq (v : Fin 3 → ℝ) (hv : v ≠ 0) := h.dotProduct_mulVec_pos hv
  fin_cases i
  · exact h.diag_pos (i:=0)
  · exact h.diag_pos (i:=1)
  · exact h.diag_pos (i:=2)
  · have h1 := hq ![1,-1,0] (by intro hh; have := congrFun hh 0; norm_num at this)
    simp [gram,fromSquared,dotProduct,Matrix.mulVec,Fin.sum_univ_three] at h1
    change 0 < (l 3)^2
    nlinarith
  · have h1 := hq ![1,0,-1] (by intro hh; have := congrFun hh 0; norm_num at this)
    simp [gram,fromSquared,dotProduct,Matrix.mulVec,Fin.sum_univ_three] at h1
    change 0 < (l 4)^2
    nlinarith
  · have h1 := hq ![0,1,-1] (by intro hh; have := congrFun hh 1; norm_num at this)
    simp [gram,fromSquared,dotProduct,Matrix.mulVec,Fin.sum_univ_three] at h1
    change 0 < (l 5)^2
    nlinarith

theorem frontier_singular {w : Fin 5 → ℝ} (hw : w ∈ frontier {x|Region x}) :
    (gram (unitLength w)).det=0 := by
  have hcl := hw.1
  have hno : ¬Region w := by simpa [isOpen_region.interior_eq] using hw.2
  have hl (i : Fin 6) : 0≤unitLength w i :=
    closure_minimal (fun x (hx : Region x) => (hx.1 i).le)
      (isClosed_le continuous_const (continuous_unit_length i)) hcl
  let G := gram (unitLength w)
  have hh : G.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [G,gram,fromSquared,Matrix.conjTranspose_apply]
  have hp : G.PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hh,?_⟩
    intro v
    refine closure_minimal (s:={x|Region x}) (t:={x | 0 ≤ star v ⬝ᵥ ((gram (unitLength x)) *ᵥ v)})
      (fun x (hx : Region x) => ((realizes_iff_gram_posDef _).mp hx).2.posSemidef.dotProduct_mulVec_nonneg _) ?_ hcl
    apply isClosed_le continuous_const
    simp only [dotProduct,Matrix.mulVec,Fin.sum_univ_three]
    repeat' first | apply continuous_unit_gram | exact continuous_const | apply Continuous.neg | apply Continuous.add | apply Continuous.sub | apply Continuous.mul
  by_contra hd
  have hpd := hp.posDef_iff_det_ne_zero.mpr hd
  apply hno
  apply (realizes_iff_gram_posDef _).mpr
  refine ⟨fun i => lt_of_le_of_ne (hl i) (fun h => ?_),hpd⟩
  have hs := sq_len_pos hpd i
  change 0 = unitLength w i at h
  rw [←h] at hs
  norm_num at hs

/-- Boundary sites have zero five-dimensional volume. -/
theorem null_frontier_region : volume (frontier {w : Fin 5 → ℝ | Region w})=0 := by
  apply measure_mono_null (t:={w : Fin 5 → ℝ | (gram (unitLength w)).det=0}) (fun w hw => frontier_singular hw)
  simpa [ae_iff,unitLength] using unit_gram_nonsingular

end TetrahedronGeometry


namespace TetrahedronGeometry
open MeasureTheory Set
open scoped ENNReal NNReal Topology
noncomputable def meshCell (n : ℕ) (g : FiveEdges n) : Set (Fin 5 → ℝ) :=
  univ.pi (fun i => Ico (meshPoint n g i) (meshPoint n g i+1/n))

private theorem cell_meas (n : ℕ) (g : FiveEdges n) : MeasurableSet (meshCell n g) :=
  MeasurableSet.univ_pi (fun _ => measurableSet_Ico)

theorem cell_volume (n : ℕ) (g : FiveEdges n) : volume (meshCell n g) = ENNReal.ofReal ((1/(n:ℝ))^5) := by
  unfold meshCell
  simp only [volume_pi_pi,Real.volume_Ico,add_sub_cancel_left]
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,ENNReal.ofReal_pow (by positivity)]

private theorem cell_disjoint {n : ℕ} (hn : 0<n) {g g' : FiveEdges n} (hne : g≠g') :
    Disjoint (meshCell n g) (meshCell n g') := by
  have hp : 0<(n:ℝ) := by exact_mod_cast hn
  apply Set.disjoint_left.mpr
  intro x hx hy
  apply hne
  funext i
  apply Fin.ext
  have h := hx i (Set.mem_univ i)
  have k := hy i (Set.mem_univ i)
  change (g i).val/(n:ℝ)≤x i ∧ x i<(g i).val/(n:ℝ)+1/n at h
  change (g' i).val/(n:ℝ)≤x i ∧ x i<(g' i).val/(n:ℝ)+1/n at k
  have hh : (g i).val<(g' i).val+1 := by
    have hh := h.1.trans_lt k.2
    rw [←add_div,div_lt_div_iff_of_pos_right hp] at hh
    exact_mod_cast hh
  have kk : (g' i).val<(g i).val+1 := by
    have kk := k.1.trans_lt h.2
    rw [←add_div,div_lt_div_iff_of_pos_right hp] at kk
    exact_mod_cast kk
  omega

noncomputable def digitized (n : ℕ) : Set (Fin 5 → ℝ) :=
  ⋃ g : {g : FiveEdges n // Region (meshPoint n g)}, meshCell n g.1

theorem digitized_meas (n : ℕ) : MeasurableSet (digitized n) :=
  MeasurableSet.iUnion (fun _ => cell_meas _ _)

theorem count_div_pow {n : ℕ} (hn : 0<n) :
    volume.real (digitized n)=(labeledCount n:ℝ)/(n:ℝ)^5 := by
  classical
  let _ := Fintype.ofFinite {g : FiveEdges n // Region (meshPoint n g)}
  unfold digitized
  rw [measureReal_iUnion_fintype (fun g g' hgg => cell_disjoint hn (fun h => hgg (Subtype.ext h)))
      (fun _ => cell_meas _ _) (fun g => by rw [cell_volume]; exact ENNReal.ofReal_ne_top)]
  have hh : 0 ≤ (1 / (n:ℝ))^5 := by positivity
  simp only [measureReal_def,cell_volume,ENNReal.toReal_ofReal hh,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,count_unit_mesh hn,Nat.card_eq_fintype_card]
  ring
end TetrahedronGeometry

namespace TetrahedronGeometry
open MeasureTheory Filter Set
open scoped ENNReal Topology
private def enclosingBox : Set (Fin 5 → ℝ) := Icc 0 (fun _ => 2)

private lemma region_in_unit {w : Fin 5 → ℝ} (h : Region w) (i : Fin 5) :
    0≤w i ∧ w i≤1 := by
  have h0 (j : Fin 5) : 0<w j := by
    simpa only [Fin.snoc_castSucc] using h.1 j.castSucc
  have hs := h.1 (Fin.last 5)
  simp only [Fin.snoc_last] at hs
  have hi : w i≤∑ j,w j := Finset.single_le_sum (fun j _ => (h0 j).le) (Finset.mem_univ i)
  exact ⟨(h0 _).le,by linarith⟩

private lemma near_cell {n : ℕ} {w : Fin 5 → ℝ} {g : FiveEdges n} (h : w ∈ meshCell n g) :
    dist (meshPoint n g) w ≤ 1/(n:ℝ) := by
  apply (dist_pi_le_iff (by positivity)).mpr
  intro i
  have hi := h i (Set.mem_univ i)
  rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hi.1),neg_sub]
  linarith [hi.2]

private lemma in_some_cell {n : ℕ} (hn : 0<n) {w : Fin 5 → ℝ}
    (h : ∀ i, 0≤w i ∧ w i≤1) : ∃ g : FiveEdges n, w∈meshCell n g := by
  have hp : 0<(n:ℝ) := by exact_mod_cast hn
  let g : FiveEdges n := fun i => ⟨⌊w i*n⌋₊,Nat.lt_succ_of_le <| Nat.floor_le_of_le
      (by simpa using mul_le_mul_of_nonneg_right (h i).2 hp.le)⟩
  refine ⟨g,?_⟩
  intro i _
  constructor
  · exact (div_le_iff₀ hp).mpr (Nat.floor_le (mul_nonneg (h i).1 hp.le))
  · change w i < (⌊w i*n⌋₊:ℝ)/n + 1/n
    rw [←add_div,lt_div_iff₀ hp]
    exact Nat.lt_floor_add_one _

private lemma digitized_in_box {n : ℕ} (hn : 0<n) : digitized n ⊆ enclosingBox := by
  have hN : 1≤(n:ℝ) := by exact_mod_cast hn
  have hp : 0<(n:ℝ) := by positivity
  have hn1 : 1/(n:ℝ)≤1 := (div_le_one hp).mpr hN
  intro w hw
  obtain ⟨g,hg⟩ := Set.mem_iUnion.mp hw
  have h := region_in_unit g.2
  refine ⟨fun i => (h i).1.trans (hg i (Set.mem_univ i)).1,?_⟩
  intro i
  have hi := (hg i (Set.mem_univ i)).2
  exact le_trans hi.le (by linarith [(h i).2])

private theorem grid_membership {w : Fin 5 → ℝ} (hw : w ∉ frontier {w | Region w}) :
    ∀ᶠ n : ℕ in atTop, w∈digitized n ↔ Region w := by
  let S : Set (Fin 5 → ℝ) := {w|Region w}
  have eventual (δ : ℝ) (hd : 0<δ) : ∀ᶠ n : ℕ in atTop, 0<n ∧ 1/(n:ℝ)<δ :=
    (eventually_gt_atTop 0).and (tendsto_one_div_atTop_nhds_zero_nat.eventually_lt_const hd)
  by_cases h : w∈S
  · obtain ⟨ε,he,hball⟩ := Metric.isOpen_iff.mp isOpen_region w h
    filter_upwards [eventual ε he] with n hn
    obtain ⟨g,hg⟩ := in_some_cell hn.1 (region_in_unit h)
    have good := hball ((near_cell hg).trans_lt hn.2)
    exact iff_of_true (Set.mem_iUnion.mpr ⟨⟨g,good⟩,hg⟩) h
  · have hnom : w∉closure S := fun hc => hw ⟨hc,fun hi => h (interior_subset hi)⟩
    obtain ⟨ε,he,hball⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl w hnom
    filter_upwards [eventual ε he] with n hn
    refine iff_of_false (fun hg => ?_) h
    obtain ⟨g,hg⟩ := Set.mem_iUnion.mp hg
    exact hball ((near_cell hg).trans_lt hn.2) (subset_closure g.2)

/-- East–Hendriksen–Park's labeled count divided by n⁵ tends to the
Lebesgue volume of the exact realizability region in the unit-perimeter chart. -/
theorem labeled_asymptotic :
    Tendsto (fun n : ℕ => (labeledCount n:ℝ)/(n:ℝ)^5) atTop
      (𝓝 (volume.real {w : Fin 5 → ℝ | Region w})) := by
  let S : Set (Fin 5 → ℝ) := {w|Region w}
  have hb : volume enclosingBox≠⊤ := isCompact_Icc.measure_lt_top.ne
  have hs : volume S≠⊤ := (lt_of_le_of_lt (measure_mono (s:=S) (t:=enclosingBox)
      (fun x hx => ⟨fun i => (region_in_unit hx i).1,fun i => by
       have := (region_in_unit hx i).2
       change x i≤2
       linarith⟩)) (lt_top_iff_ne_top.mpr hb)).ne
  have ha : ∀ᵐ w : Fin 5 → ℝ ∂volume, w ∉ frontier S := by simpa [ae_iff,S] using null_frontier_region
  have ht : Tendsto (fun n : ℕ => volume (digitized n)) atTop (𝓝 (volume S)) :=
    tendsto_measure_of_ae_tendsto_indicator atTop isOpen_region.measurableSet digitized_meas
      measurableSet_Icc hb ((eventually_gt_atTop 0).mono (fun _ hn => digitized_in_box hn))
      (ha.mono (fun _ hw => grid_membership hw))
  exact ((ENNReal.tendsto_toReal hs).comp ht).congr' ((eventually_gt_atTop 0).mono
    (fun n hn => count_div_pow hn))

end TetrahedronGeometry

namespace TetrahedronGeometry
open MeasureTheory MeasureTheory.Measure Set ProbabilityTheory
open scoped ENNReal Pointwise Topology
private noncomputable def slice (s : ℝ) : Set (Fin 5 → ℝ) :=
  {x | Realizes (Fin.snoc x (s-∑ i,x i))}

private lemma slice_pos {s : ℝ} {x : Fin 5 → ℝ} (hx : x∈slice s) : 0<s := by
  have hn (j : Fin 5) : 0<x j := by simpa only [Fin.snoc_castSucc] using hx.1 j.castSucc
  have hm := hx.1 (Fin.last 5)
  rw [Fin.snoc_last] at hm
  linarith [Finset.sum_nonneg (s:=Finset.univ) (fun i _ => (hn i).le)]

private lemma mem_slice {s : ℝ} (hs : 0<s) (x : Fin 5 → ℝ) :
    x ∈ slice s ↔ Region (s⁻¹ • x) := by
  change Realizes (Fin.snoc x (s-∑ i,x i)) ↔ Realizes (unitLength (s⁻¹ • x))
  rw [← (scale_iff (Fin.snoc x (s-∑ i,x i)) s⁻¹ (inv_pos.mpr hs))]
  apply iff_of_eq
  apply congrArg Realizes
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [unitLength,Fin.snoc_last,Pi.smul_apply,smul_eq_mul,mul_sub,inv_mul_cancel₀ hs.ne',Finset.mul_sum]
  · simp [unitLength,Fin.snoc_castSucc]

private lemma slice_eq (s : ℝ) (hs : 0<s) :
    slice s = s • {w : Fin 5 → ℝ | Region w} := by
  ext x
  rw [mem_slice hs]
  constructor
  · intro h
    exact ⟨s⁻¹ • x,h,smul_inv_smul₀ hs.ne' _⟩
  · rintro ⟨w,hw,rfl⟩
    simpa [hs.ne'] using hw

noncomputable def markedExpMass : ℝ≥0∞ :=
  ∫⁻ x : Fin 5 → ℝ, ∫⁻ y : ℝ,
    {z : ℝ | Realizes (Fin.snoc x z)}.indicator (fun z => ENNReal.ofReal (Real.exp (-(z+∑ i,x i)))) y

private noncomputable def radial (x : Fin 5 → ℝ) (s : ℝ) : ℝ≥0∞ :=
  (slice s).indicator (fun _ => ENNReal.ofReal (Real.exp (-s))) x

private theorem radial_meas : Measurable (Function.uncurry radial) := by
  have eq : Function.uncurry radial =
      {p : (Fin 5 → ℝ) × ℝ | 0<p.2 ∧ Region (p.2⁻¹ • p.1)}.indicator
        (fun p => ENNReal.ofReal (Real.exp (-p.2))) := by
    funext p
    by_cases ht : 0<p.2
    · by_cases h : Region (p.2⁻¹ • p.1)
      · have hh := (mem_slice ht p.1).mpr h
        simp [Function.uncurry,radial,Set.indicator,ht,h,hh]
      · have hh := mt (mem_slice ht p.1).mp h
        simp [Function.uncurry,radial,Set.indicator,ht,h,hh]
    · have hm : p.1∉slice p.2 := fun h => ht (slice_pos h)
      simp [Function.uncurry,radial,Set.indicator,ht,hm]
  rw [eq]
  apply Measurable.indicator (by fun_prop)
  exact (isOpen_lt continuous_const continuous_snd).measurableSet.inter
    (isOpen_region.measurableSet.preimage (by fun_prop))

private lemma radial_each (s : ℝ) :
    (∫⁻ x : Fin 5 → ℝ, radial x s) =
      120*gammaPDF 6 1 s*volume {x : Fin 5 → ℝ | Region x} := by
  have hΓ : Real.Gamma 6=120 := by
    norm_num [Nat.factorial]
  by_cases hs : 0<s
  · have hm : MeasurableSet (slice s) := by
      have he : slice s=(fun x : Fin 5 → ℝ => s⁻¹ • x) ⁻¹' {x|Region x} := Set.ext (mem_slice hs)
      rw [he]
      exact isOpen_region.measurableSet.preimage (by fun_prop)
    unfold radial
    rw [lintegral_indicator_const hm,slice_eq s hs, Measure.addHaar_smul_of_nonneg volume hs.le]
    simp only [Module.finrank_pi,Fintype.card_fin]
    rw [gammaPDF_eq,if_pos hs.le]
    norm_num [hΓ,Real.rpow_natCast]
    rw [←mul_assoc]
    congr 1
    rw [←ENNReal.ofReal_mul (Real.exp_pos _).le]
    rw [show (120:ℝ≥0∞)=ENNReal.ofReal (120:ℝ) by norm_num,←ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  · have he : slice s=∅ := Set.eq_empty_iff_forall_notMem.mpr (fun _ h => hs (slice_pos h))
    rcases eq_or_lt_of_le (not_lt.mp hs) with rfl|hn
    · norm_num [radial,he,gammaPDF_eq,hΓ]
    · simp [radial,he,gammaPDF_of_neg hn]

/-- The mass of the realized cone in six independent unit-rate
exponential length densities equals 5! times its unit-perimeter volume. -/
theorem exponential_mass_eq_simplex_volume :
    markedExpMass = 120*volume {x : Fin 5 → ℝ | Region x} := by
  classical
  unfold markedExpMass
  calc
    _ = ∫⁻ x : Fin 5 → ℝ, ∫⁻ s : ℝ, radial x s := by
      apply lintegral_congr
      intro x
      rw [← lintegral_add_right_eq_self (radial x) (∑ i,x i)]
      apply lintegral_congr
      intro y
      by_cases h : Realizes (Fin.snoc x y) <;>
        simp [radial,slice,Set.indicator,h]
    _ = ∫⁻ s : ℝ, ∫⁻ x : Fin 5 → ℝ, radial x s := lintegral_lintegral_swap radial_meas.aemeasurable
    _ = _ := by
      simp_rw [radial_each]
      have h1 : Measurable (gammaPDF 6 1) := (measurable_gammaPDFReal 6 1).ennreal_ofReal
      have h2 : Measurable (fun s : ℝ => 120 * gammaPDF 6 1 s) := measurable_const.mul h1
      rw [lintegral_mul_const (f:=fun s : ℝ => 120 * gammaPDF 6 1 s) _ h2,
        lintegral_const_mul (f:=gammaPDF 6 1) _ h1,lintegral_gammaPDF_eq_one (by norm_num) (by norm_num),mul_one]

theorem labeled_exp_asymptotic :
    Filter.Tendsto (fun n : ℕ => (labeledCount n:ℝ)/(n:ℝ)^5) Filter.atTop
      (𝓝 (markedExpMass.toReal/120)) := by
  rw [exponential_mass_eq_simplex_volume,ENNReal.toReal_mul]
  simpa [measureReal_def] using labeled_asymptotic

end TetrahedronGeometry



namespace TetrahedronGeometry
open MeasureTheory MeasureTheory.Measure Set ProbabilityTheory Matrix
open scoped ENNReal Pointwise Topology Matrix

private lemma realizes_meas : MeasurableSet {l : Six | Realizes l} := by
  have he : {l : Six | Realizes l} =
      {l : Six | 0<∑ i,l i} ∩ {l : Six | Region ((∑ i,l i)⁻¹ • Fin.init l)} := by
    ext l
    let x:=Fin.init l
    let s:=∑ i,l i
    have hh : Fin.snoc x (s-∑ i,x i)=l := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [Fin.snoc_last]
        simp [s,x,Fin.sum_univ_castSucc,Fin.init]
      · simp [x,Fin.init]
    change Realizes l ↔ 0<s ∧ Region (s⁻¹ • x)
    constructor
    · intro hr
      have h : x∈slice s := by change Realizes _; rwa [hh]
      have hs := slice_pos h
      exact ⟨hs,(mem_slice hs x).mp h⟩
    · rintro ⟨hs,hr⟩
      have h := (mem_slice hs x).mpr hr
      change Realizes _ at h
      rwa [hh] at h
  rw [he]
  refine (isOpen_lt continuous_const (by fun_prop)).measurableSet.inter ?_
  apply isOpen_region.measurableSet.preimage
  have hm : Measurable (Fin.init : Six → Fin 5 → ℝ) :=
    measurable_pi_iff.mpr (fun _ => measurable_pi_apply _)
  have hs : Measurable (fun x : Six => ∑ i,x i) := by fun_prop
  exact hs.inv.smul hm

noncomputable def expIntegrand (l : Six) : ℝ≥0∞ :=
  {l : Six | Realizes l}.indicator (fun x => ENNReal.ofReal (Real.exp (-∑ i,x i))) l

theorem exponential_six_edges : markedExpMass = ∫⁻ l : Six, expIntegrand l := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 6 => ℝ) (Fin.last 5)).symm
  have hm := (volume_preserving_piFinSuccAbove (fun _ : Fin 6 => ℝ) (Fin.last 5)).symm
  have hf : Measurable expIntegrand := Measurable.indicator (by fun_prop) realizes_meas
  rw [←hm.lintegral_comp_emb e.measurableEmbedding]
  change markedExpMass = ∫⁻ a, (expIntegrand ∘ e) a ∂volume.prod volume
  rw [lintegral_prod_symm' _ (hf.comp e.measurable)]
  unfold Function.comp markedExpMass
  apply lintegral_congr
  intro x
  apply lintegral_congr
  intro y
  have he : e (y,x)=Fin.snoc x y := Fin.insertNth_last' ..
  rw [he]
  by_cases h : Realizes (Fin.snoc x y)
  · have hsum : (∑ i,Fin.snoc x y i) = (∑ i,x i)+y := by
      rw [Fin.sum_univ_castSucc,Fin.snoc_last]; simp only [Fin.snoc_castSucc]
    simp only [expIntegrand,Set.indicator,Set.mem_ofPred_eq,h,if_true,hsum,add_comm]
  · simp [expIntegrand,h]

private def positiveOrthant : Set Six := {l | ∀ i, 0<l i}
private lemma orthant_meas : MeasurableSet positiveOrthant := by
  unfold positiveOrthant
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter (fun i => (isOpen_lt continuous_const (continuous_apply i)).measurableSet)

private def squareMap (l : Six) : Six := fun i => (l i)^2
private noncomputable def squareJac (l : Six) : Six →L[ℝ] Six :=
  LinearMap.toContinuousLinearMap (Matrix.diagonal (fun i => 2*l i)).toLin'

private lemma square_deriv (x : Six) : HasFDerivAt (𝕜:=ℝ) squareMap (squareJac x) x := by
  apply hasFDerivAt_pi'.mpr
  intro i
  have hc := (hasFDerivAt_apply (𝕜:=ℝ) i x).pow 2
  apply hc.congr_fderiv
  ext u
  simp [squareJac,Matrix.toLin'_apply,Matrix.mulVec_diagonal,two_mul]

private lemma square_det (x : Six) : (squareJac x).det=∏ i, 2*x i := by
  simp [squareJac,LinearMap.det_toContinuousLinearMap,LinearMap.det_toLin',Matrix.det_diagonal]

private lemma square_image : squareMap '' positiveOrthant=positiveOrthant := by
  ext l
  constructor
  · rintro ⟨v,hv,rfl⟩ i
    exact sq_pos_of_pos (hv i)
  · intro hl
    exact ⟨fun i => Real.sqrt (l i),fun i => Real.sqrt_pos.mpr (hl i),
      funext (fun i => Real.sq_sqrt (hl i).le)⟩

private lemma square_inj : Set.InjOn squareMap positiveOrthant := by
  intro l hl k hk h
  funext i
  have he := congrFun h i
  change (l i)^2=(k i)^2 at he
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp he).resolve_right (fun hn => (hl i).not_ge (hn ▸ neg_nonpos.mpr (hk i).le))

/-- Change of variables from six positive lengths to their squares. -/
theorem squared_edge_change (g : Six → ℝ≥0∞) :
    (∫⁻ q in positiveOrthant, g q) =
      ∫⁻ l in positiveOrthant, ENNReal.ofReal (∏ i,2*l i)*g (squareMap l) := by
  have h := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume orthant_meas
    (fun l _ => (square_deriv l).hasFDerivWithinAt) square_inj g
  rw [square_image] at h
  rw [h]
  apply setLIntegral_congr_fun orthant_meas
  intro l hl
  have hp : 0 ≤ ∏ i,2*l i := Finset.prod_nonneg (fun i _ => mul_nonneg (by norm_num) (hl i).le)
  dsimp only
  rw [square_det,abs_of_nonneg hp]

end TetrahedronGeometry

namespace TetrahedronGeometry
open MeasureTheory MeasureTheory.Measure Set Matrix
open scoped ENNReal Matrix

private lemma positive_squared {q : Six} (h : (fromSquared q).PosDef) (i : Fin 6) : 0<q i := by
  have hq (v : Fin 3 → ℝ) (hv : v≠0) := h.dotProduct_mulVec_pos hv
  fin_cases i
  · exact h.diag_pos (i:=0)
  · exact h.diag_pos (i:=1)
  · exact h.diag_pos (i:=2)
  · have h1 := hq ![1,-1,0] (by intro hh; have := congrFun hh 0; norm_num at this)
    simp [fromSquared,dotProduct,Matrix.mulVec,Fin.sum_univ_three] at h1
    change 0<q 3; linarith
  · have h1 := hq ![1,0,-1] (by intro hh; have := congrFun hh 0; norm_num at this)
    simp [fromSquared,dotProduct,Matrix.mulVec,Fin.sum_univ_three] at h1
    change 0<q 4; linarith
  · have h1 := hq ![0,1,-1] (by intro hh; have := congrFun hh 1; norm_num at this)
    simp [fromSquared,dotProduct,Matrix.mulVec,Fin.sum_univ_three] at h1
    change 0<q 5; linarith

private noncomputable def sqWeight (q : Six) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-∑ i,Real.sqrt (q i))/(∏ i,Real.sqrt (q i)))
private noncomputable def sqIntegrand (q : Six) : ℝ≥0∞ :=
  {q : Six | (fromSquared q).PosDef}.indicator sqWeight q

private lemma remove_orthant (f : Six → ℝ≥0∞)
    (hf : ∀ v, v∉positiveOrthant → f v=0) :
    (∫⁻ x in positiveOrthant, f x)=∫⁻ x,f x := by
  rw [←lintegral_indicator orthant_meas]
  apply lintegral_congr
  intro v
  by_cases h:v∈positiveOrthant
  · exact indicator_of_mem h f
  · rw [indicator_of_notMem h f,hf v h]

/-- Six square substitutions supply a factor of 2⁶. -/
theorem squared_edge_mass : (∫⁻ q, sqIntegrand q)=64*markedExpMass := by
  have hq : (∫⁻ q in positiveOrthant,sqIntegrand q)=∫⁻ q,sqIntegrand q := by
    apply remove_orthant
    intro q hq
    apply indicator_of_notMem
    exact fun h => hq (positive_squared h)
  have hl : (∫⁻ l in positiveOrthant, expIntegrand l)=∫⁻ l,expIntegrand l := by
    apply remove_orthant
    intro l hl
    apply indicator_of_notMem
    exact fun h => hl h.1
  rw [← hq,squared_edge_change,exponential_six_edges,←hl,
     ←lintegral_const_mul' (64:ℝ≥0∞) _ (by norm_num)]
  apply setLIntegral_congr_fun orthant_meas
  intro l hl
  dsimp only
  have hs (i : Fin 6) : Real.sqrt (squareMap l i)=l i := Real.sqrt_sq (hl i).le
  have hd : (∏ i,l i)≠0 := (Finset.prod_pos (fun i _ => hl i)).ne'
  by_cases h : (fromSquared (squareMap l)).PosDef
  · have hr := (realizes_iff_gram_posDef l).mpr ⟨hl,h⟩
    simp only [sqIntegrand,expIntegrand,Set.indicator,Set.mem_ofPred_eq,h,hr,if_true,sqWeight,hs]
    have hp : 0≤∏ i,2*l i := Finset.prod_nonneg (fun i _ => mul_nonneg (by norm_num) (hl i).le)
    rw [← ENNReal.ofReal_mul hp,← ENNReal.ofReal_ofNat (n:=64),← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    rw [Finset.prod_mul_distrib]
    norm_num
    field_simp
  · have hn : ¬Realizes l := fun hh => h ((realizes_iff_gram_posDef l).mp hh).2
    simp [sqIntegrand,expIntegrand,h,hn]

/-- Coordinates in lower-triangular reading order of the symmetric Gram matrix. -/
noncomputable def gramBlock (x : Six) : Mat := !![x 0,x 1,x 3;x 1,x 2,x 4;x 3,x 4,x 5]
private noncomputable def toLengths : Matrix (Fin 6) (Fin 6) ℝ :=
  !![1,0,0,0,0,0; 0,0,1,0,0,0; 0,0,0,0,0,1;
     1,-2,1,0,0,0; 1,0,0,-2,0,1; 0,0,1,0,-2,1]

private lemma toLengths_read (x : Six) : toLengths.toLin' x=readGram (gramBlock x) := by
  funext i
  fin_cases i <;> simp [toLengths,readGram,gramBlock,Matrix.toLin'_apply,dotProduct,Fin.sum_univ_succ] <;> ring
private lemma lengths_inverse (x : Six) : fromSquared (toLengths.toLin' x)=gramBlock x := by
  rw [toLengths_read]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [fromSquared,readGram,gramBlock]
private lemma lengths_volume : |toLengths.det⁻¹|=1/8 := by
  let e : Fin 6 ≃ Fin 6 := ⟨![0,2,5,1,3,4], ![0,3,1,4,5,2],
      by intro i; fin_cases i <;> rfl,by intro i; fin_cases i <;> rfl⟩
  let M := toLengths.submatrix (Equiv.refl (Fin 6)) e
  have ha : |M.det|=|toLengths.det| := Matrix.abs_det_submatrix_equiv_equiv _ _ _
  have hd : M.det = -8 := by
    rw [Matrix.det_of_isLowerTriangular]
    · norm_num [M,e,toLengths,Matrix.submatrix,Fin.prod_univ_succ]
      change (1:ℝ)*(1*(2*((-2)*(-2))))=8
      norm_num
    · intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | contradiction
  rw [abs_inv,←ha,hd]
  norm_num

/-- The original marked exponential mass expressed in six independent symmetric
Gram entries. Here 8 is the net Jacobian from squaring lengths and reading Gram entries. -/
theorem gram_integral_mass : (∫⁻ x in {x : Six | (gramBlock x).PosDef},
    sqWeight (readGram (gramBlock x)))=8*markedExpMass := by
  have hd : toLengths.det≠0 := by intro h; have := lengths_volume; norm_num [h] at this
  have hu := toLengths.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hd)
  let e := (toLengths.toLinearEquiv' hu.invertible).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have hh := e.measurableEmbedding.lintegral_map (μ:=volume) sqIntegrand
  change (∫⁻ y,sqIntegrand y ∂Measure.map toLengths.toLin' volume) =
    ∫⁻ x,sqIntegrand (toLengths.toLin' x) at hh
  rw [Real.map_matrix_volume_pi_eq_smul_volume_pi hd,lintegral_smul_measure,lengths_volume,squared_edge_mass] at hh
  have hpd : MeasurableSet {x : Six | (gramBlock x).PosDef} := by
    have symm (x : Six) : (gramBlock x).IsHermitian := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [gramBlock,Matrix.conjTranspose_apply]
    have eq : {x : Six | (gramBlock x).PosDef}={x | 0<x 0 ∧ 0<x 0*x 2-(x 1)^2 ∧ 0<(gramBlock x).det} := by
      ext x
      exact sym3_pos (x 0) (x 1) (x 3) (x 2) (x 4) (x 5)
    rw [eq]
    apply IsOpen.measurableSet
    apply IsOpen.inter (isOpen_lt continuous_const (continuous_apply 0))
    apply IsOpen.inter (isOpen_lt continuous_const (show Continuous (fun x : Six => x 0*x 2-(x 1)^2) by fun_prop))
    exact isOpen_lt continuous_const (show Continuous (fun x : Six => (gramBlock x).det) by
      simp [gramBlock,Matrix.det_fin_three]; fun_prop)
  rw [← lintegral_indicator hpd]
  have heq : (fun x : Six => sqIntegrand (toLengths.toLin' x)) =
      {x : Six | (gramBlock x).PosDef}.indicator (fun x => sqWeight (readGram (gramBlock x))) := by
    funext x
    unfold sqIntegrand
    simp only [Set.indicator,Set.mem_ofPred_eq]
    by_cases hx : (gramBlock x).PosDef
    · have hh : (fromSquared (toLengths.toLin' x)).PosDef := by rwa [lengths_inverse]
      rw [if_pos hh,if_pos hx,toLengths_read]
    · have hh : ¬(fromSquared (toLengths.toLin' x)).PosDef := by rwa [lengths_inverse]
      rw [if_neg hh,if_neg hx]
  rw [heq] at hh
  rw [←hh]
  change ENNReal.ofReal (1/8)*(64*markedExpMass)=8*markedExpMass
  rw [←mul_assoc,←ENNReal.ofReal_ofNat 64,←ENNReal.ofReal_mul (by norm_num)]
  norm_num
end TetrahedronGeometry




/-!
# Cholesky coordinates in the three-dimensional matrix gamma integral
Hrishikesh Huilgolkar. The six coordinates below list the independent
entries in the lower triangular part of a symmetric real Gram matrix.
-/
namespace TetrahedronGamma
open Real Matrix Set MeasureTheory
open scoped Matrix ENNReal
abbrev V := Fin 6 → ℝ
abbrev M := Matrix (Fin 3) (Fin 3) ℝ
noncomputable def block (x : V) : M :=
  !![x 0,x 1,x 3; x 1,x 2,x 4; x 3,x 4,x 5]
private def lower (x : V) : M := !![x 0,0,0; x 1,x 2,0; x 3,x 4,x 5]
private def cone : Set V := {v|0<v 0 ∧ 0<v 2 ∧ 0<v 5}
def pdCone : Set V := {x | (block x).PosDef}
private def chol (v : V) : V :=
  ![(v 0)^2,v 0*v 1,(v 1)^2+(v 2)^2,v 0*v 3,v 1*v 3+v 2*v 4,(v 3)^2+(v 4)^2+(v 5)^2]

private lemma gram_eq (v : V) : block (chol v)=lower v * (lower v).conjTranspose := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [block,chol,lower,Matrix.mul_apply,Fin.sum_univ_three] <;> ring

private lemma late_det (u v w p q f : ℝ) :
    (block ![u^2,u*v,v^2+w^2,u*p,v*p+w*q,f]).det=(u*w)^2*(f-p^2-q^2) := by
  simp [block,Matrix.det_fin_three]; ring

private theorem chol_image : chol '' cone=pdCone := by
  classical
  ext x
  constructor
  · rintro ⟨v,⟨hu,hw,hr⟩,rfl⟩
    change (block (chol v)).PosDef
    rw [gram_eq]
    apply (Matrix.posSemidef_self_mul_conjTranspose (lower v)).posDef_iff_det_ne_zero.mpr
    rw [Matrix.det_mul,Matrix.det_conjTranspose]
    have h1 : (lower v).det ≠ 0 := by
      simp [lower,Matrix.det_fin_three,hu.ne',hw.ne',hr.ne']
    simp [h1]
  · intro hx
    change (block x).PosDef at hx
    let u := Real.sqrt (x 0)
    have ha : 0<x 0 := hx.diag_pos (i:=0)
    have hu : 0<u := Real.sqrt_pos.mpr ha
    have hu2 : u^2=x 0 := Real.sq_sqrt ha.le
    let v := x 1/u
    have huv : u*v=x 1 := by dsimp [v]; field_simp
    have hm := (hx.submatrix (Fin.castSucc_injective (n:=2))).det_pos
    change 0<det (Matrix.submatrix _ _ _) at hm
    simp [block,Matrix.det_fin_two,Matrix.submatrix] at hm
    have hN : 0<x 2-v^2 := by
      apply pos_of_mul_pos_right (a:=u^2) _ (sq_nonneg _)
      calc 0 < x 0*x 2-x 1*x 1 := sub_pos.mpr hm
           _ = u^2*(x 2-v^2) := by rw [←hu2,←huv]; ring
    let w:=Real.sqrt (x 2-v^2)
    have hw : 0<w := Real.sqrt_pos.mpr hN
    have hw0 : w^2=x 2-v^2 := Real.sq_sqrt hN.le
    have hvw : v^2+w^2=x 2 := by linarith
    let p:=x 3/u
    have hup : u*p=x 3 := by dsimp [p]; field_simp
    let q:=(x 4-v*p)/w
    have hpq : v*p+w*q=x 4 := by dsimp [q]; field_simp; ring
    have he : ![u^2,u*v,v^2+w^2,u*p,v*p+w*q,x 5]=x := by
      funext i
      fin_cases i <;> simp [hu2,huv,hvw,hup,hpq]
    have hh := late_det u v w p q (x 5)
    rw [he] at hh
    have hz : 0<x 5-p^2-q^2 := pos_of_mul_pos_right (hh ▸ hx.det_pos) (sq_nonneg _)
    let r:=Real.sqrt (x 5-p^2-q^2)
    have hr : 0<r := Real.sqrt_pos.mpr hz
    have hr0 : r^2=x 5-p^2-q^2 := Real.sq_sqrt hz.le
    exact ⟨![u,v,w,p,q,r],⟨hu,hw,hr⟩,by
      funext i
      fin_cases i <;> simp [chol,hu2,huv,hvw,hup,hpq]; linarith⟩

private theorem chol_inj : InjOn chol cone := by
  intro a ha b hb h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  have h4 := congrFun h 4
  have h5 := congrFun h 5
  simp [chol] at h0 h1 h2 h3 h4 h5
  have hsq {x y : ℝ} (hx : 0<x) (hy : 0<y) (h : x^2=y^2) : x=y :=
     (sq_eq_sq_iff_eq_or_eq_neg.mp h).resolve_right (by linarith)
  have h00 := hsq ha.1 hb.1 h0
  rw [h00] at h1 h3
  have h11 := mul_left_cancel₀ hb.1.ne' h1
  have h33 := mul_left_cancel₀ hb.1.ne' h3
  rw [h11] at h2
  have h22 := hsq ha.2.1 hb.2.1 (add_left_cancel h2)
  rw [h11,h33,h22] at h4
  have h44 := mul_left_cancel₀ hb.2.1.ne' (add_left_cancel h4)
  rw [h33,h44] at h5
  have h55 := hsq ha.2.2 hb.2.2 (add_left_cancel h5)
  funext i
  fin_cases i
  exacts [h00,h11,h22,h33,h44,h55]

private noncomputable def jacMat (x : V) : Matrix (Fin 6) (Fin 6) ℝ :=
  !![2*x 0,0,0,0,0,0; x 1,x 0,0,0,0,0; 0,2*x 1,2*x 2,0,0,0;
     x 3,0,0,x 0,0,0; 0,x 3,x 4,x 1,x 2,0; 0,0,0,2*x 3,2*x 4,2*x 5]

private noncomputable def jacobian (x : V) : V →L[ℝ] V :=
  LinearMap.toContinuousLinearMap (jacMat x).toLin'

private lemma derivative (x : V) : HasFDerivAt (𝕜:=ℝ) chol (jacobian x) x := by
  have h (i : Fin 6) := hasFDerivAt_apply (𝕜:=ℝ) i x
  apply hasFDerivAt_pi'.mpr
  intro i
  fin_cases i
  · apply ((h 0).pow 2).congr_fderiv
    ext v
    simp [jacobian,jacMat,Matrix.toLin'_apply,dotProduct,Fin.sum_univ_succ]
  · apply ((h 0).mul (h 1)).congr_fderiv
    ext v
    simp [jacobian,jacMat,Matrix.toLin'_apply,dotProduct,Fin.sum_univ_succ]; ring
  · apply (((h 1).pow 2).add ((h 2).pow 2)).congr_fderiv
    ext v
    simp [jacobian,jacMat,Matrix.toLin'_apply,dotProduct,Fin.sum_univ_succ]
  · apply ((h 0).mul (h 3)).congr_fderiv
    ext v
    simp [jacobian,jacMat,Matrix.toLin'_apply,dotProduct,Fin.sum_univ_succ]; ring
  · apply (((h 1).mul (h 3)).add ((h 2).mul (h 4))).congr_fderiv
    ext v
    simp [jacobian,jacMat,Matrix.toLin'_apply,dotProduct,Fin.sum_univ_succ]; ring
  · apply ((((h 3).pow 2).add ((h 4).pow 2)).add ((h 5).pow 2)).congr_fderiv
    ext v
    simp [jacobian,jacMat,Matrix.toLin'_apply,dotProduct,Fin.sum_univ_succ]; ring

private lemma det_jac (x : V) : (jacobian x).det=8*(x 0)^3*(x 2)^2*x 5 := by
  rw [jacobian,LinearMap.det_toContinuousLinearMap,LinearMap.det_toLin',Matrix.det_of_isLowerTriangular]
  · simp [jacMat,Fin.prod_univ_succ]; ring
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | contradiction

private lemma cone_meas : MeasurableSet cone := by
  apply IsOpen.measurableSet
  exact (isOpen_lt continuous_const (continuous_apply 0)).inter
    ((isOpen_lt continuous_const (continuous_apply 2)).inter (isOpen_lt continuous_const (continuous_apply 5)))

theorem cholesky_change (f : V → ℝ≥0∞) :
    (∫⁻ x in pdCone,f x)=
       ∫⁻ v in cone, ENNReal.ofReal (8*(v 0)^3*(v 2)^2*v 5)*f (chol v) := by
  have h := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume cone_meas
    (fun x _ => (derivative x).hasFDerivWithinAt) chol_inj f
  rw [chol_image] at h
  rw [h]
  apply setLIntegral_congr_fun cone_meas
  intro v hv
  have h0:=hv.1
  have h2:=hv.2.1
  have h5:=hv.2.2
  dsimp only
  rw [det_jac,abs_of_pos (by positivity)]
private def powerIndex : Fin 6 → ℕ := ![3,0,2,0,0,1]
private def support (i : Fin 6) : Set ℝ := if powerIndex i=0 then univ else Ioi 0
private noncomputable def moment (i : Fin 6) (z : ℝ) := z^(powerIndex i)*exp (-z^2)

private lemma cone_eq : cone=univ.pi support := by
  ext v
  simp only [Set.mem_univ_pi]
  constructor
  · intro hv i
    fin_cases i <;> simp [support,powerIndex,hv.1,hv.2.1,hv.2.2]
  · intro h
    exact ⟨h 0,h 2,h 5⟩

private lemma moment_int (i : Fin 6) : IntegrableOn (moment i) (support i) := by
  rw [support]
  split_ifs with h
  · rw [integrableOn_univ]
    change Integrable (fun z : ℝ => z^powerIndex i*exp (-z^2))
    simpa [h] using (integrable_exp_neg_mul_sq (b:=1) (by norm_num))
  · change IntegrableOn (fun z : ℝ => z^powerIndex i*exp (-z^2)) (Ioi 0)
    simpa only [Real.rpow_natCast,Real.rpow_ofNat] using
       (integrableOn_rpow_mul_exp_neg_rpow (s:=(powerIndex i : ℝ)) (p:=2) (by have := Nat.cast_nonneg (α:=ℝ) (powerIndex i); linarith) (by norm_num))

private lemma first_moment (n : ℕ) :
    (∫ z in Ioi (0:ℝ),z^n*exp (-z^2))=1/2*Real.Gamma (((n:ℝ)+1)/2) := by
  simpa only [Real.rpow_natCast,Real.rpow_ofNat] using
     (integral_rpow_mul_exp_neg_rpow (p:=2) (q:=(n:ℝ)) (by norm_num) (by have := Nat.cast_nonneg (α:=ℝ) n; linarith))

private lemma norm_moments : (∏ i, ∫ z in support i,moment i z)=Real.pi^2/16 := by
  have gaussian : (∫ z:ℝ,exp (-z^2))=Real.sqrt Real.pi := by simpa using integral_gaussian 1
  have ga : Real.Gamma ((3:ℝ)/2) = (1/2)*Real.sqrt Real.pi := by
    rw [show (3:ℝ)/2=1/2+1 by norm_num,Real.Gamma_add_one (by norm_num),Real.Gamma_one_half_eq]
  have hm1 : (∫ z in Ioi (0:ℝ),z*exp (-z^2))=1/2 := by
    have := first_moment 1
    norm_num at this ⊢; exact this
  simp only [Fin.prod_univ_succ]
  simp [support,powerIndex,moment,hm1,first_moment,gaussian]
  norm_num [ga,Real.Gamma_nat_eq_factorial]
  conv_rhs => rw [←Real.sq_sqrt Real.pi_pos.le]
  ring

private lemma exp_chol (v : V) : exp (-(block (chol v)).trace) =
    ∏ i, exp (-(v i)^2) := by
  rw [←Real.exp_sum]
  congr 1
  simp [block,chol,Matrix.trace,Fin.sum_univ_succ]; ring

/-- The real rank-three matrix-gamma constant in independent symmetric coordinates. -/
theorem identity_matrix_gamma :
    (∫⁻ x in pdCone, ENNReal.ofReal (exp (-(block x).trace)))=ENNReal.ofReal (Real.pi^2/2) := by
  rw [cholesky_change]
  let μ : Fin 6 → Measure ℝ := fun i => volume.restrict (support i)
  have hvol : volume.restrict cone=Measure.pi μ := by
    change (Measure.pi (fun _ : Fin 6 => (volume : Measure ℝ))).restrict cone=_
    rw [cone_eq,Measure.restrict_pi_pi]
  have hprod : Integrable (fun v : V => ∏ i, moment i (v i)) (Measure.pi μ) :=
    Integrable.fintype_prod moment_int
  have hpos : 0 ≤ᵐ[Measure.pi μ] fun v : V => 8*∏ i, moment i (v i) := by
    rw [←hvol]
    filter_upwards [ae_restrict_mem (μ:=volume) cone_meas] with v hv
    simp [moment,powerIndex,Fin.prod_univ_succ]
    have h0:=hv.1
    have h5:=hv.2.2
    positivity
  calc
    _ = ∫⁻ v in cone, ENNReal.ofReal (8*∏ i, moment i (v i)) := by
      apply setLIntegral_congr_fun cone_meas
      intro v hv
      dsimp only
      have h0:=hv.1
      have h5:=hv.2.2
      rw [← ENNReal.ofReal_mul (by positivity), exp_chol]
      congr 1
      simp [moment,powerIndex,Fin.prod_univ_succ]; ring
    _ = ENNReal.ofReal (8*(∏ i, ∫ z in support i,moment i z)) := by
      rw [hvol,←ofReal_integral_eq_lintegral_ofReal (hprod.const_mul 8) hpos,
         integral_const_mul,integral_fintype_prod_eq_prod]
    _ = _ := by rw [norm_moments]; congr 1; ring


private noncomputable def congrMat (v : V) : Matrix (Fin 6) (Fin 6) ℝ :=
  let u:=v 0; let a:=v 1; let w:=v 2; let p:=v 3; let q:=v 4; let r:=v 5
  !![u^2,2*u*a,a^2,2*u*p,2*a*p,p^2;
     0,u*w,a*w,u*q,a*q+p*w,p*q;
     0,0,w^2,0,2*w*q,q^2;
     0,0,0,u*r,a*r,p*r;
     0,0,0,0,w*r,q*r;
     0,0,0,0,0,r^2]
private lemma conjugate (v x : V) : block ((congrMat v).toLin' x) =
    (lower v).conjTranspose * block x * lower v := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [congrMat,block,lower,Matrix.toLin'_apply,dotProduct,Matrix.mul_apply,Fin.sum_univ_succ] <;> ring
private lemma congr_det (v : V) : (congrMat v).det=(v 0*v 2*v 5)^4 := by
  rw [Matrix.det_of_isUpperTriangular]
  · simp [congrMat,Fin.prod_univ_succ]; ring
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | contradiction

private lemma linear_scale (G : Matrix (Fin 6) (Fin 6) ℝ) (hd : G.det≠0) (f : V→ℝ≥0∞) :
    (∫⁻ x, f (G.toLin' x))=ENNReal.ofReal |G.det⁻¹| *(∫⁻ y,f y) := by
  have hu : IsUnit G := G.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hd)
  let e := (G.toLinearEquiv' hu.invertible).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have h := e.measurableEmbedding.lintegral_map (μ:=volume) f
  change (∫⁻ y,f y ∂Measure.map G.toLin' volume)=∫⁻ x,f (G.toLin' x) at h
  rw [Real.map_matrix_volume_pi_eq_smul_volume_pi hd,lintegral_smul_measure] at h
  exact h.symm

/-- Real rank-three matrix gamma for every positive definite parameter, using the
six independent entries of a real symmetric matrix as Lebesgue coordinates. -/
theorem matrix_gamma (a : V) (ha : a∈pdCone) :
    (∫⁻ x in pdCone, ENNReal.ofReal (exp (-(block a * block x).trace))) =
      ENNReal.ofReal (Real.pi^2/(2*(block a).det^2)) := by
  classical
  obtain ⟨v,hv,he⟩ := (show a∈chol '' cone by rwa [chol_image])
  subst a
  have hpos : 0<v 0*v 2*v 5 := mul_pos (mul_pos hv.1 hv.2.1) hv.2.2
  have hda : (block (chol v)).det=(v 0*v 2*v 5)^2 := by
    rw [gram_eq,Matrix.det_mul,Matrix.det_conjTranspose]
    simp [lower,Matrix.det_fin_three]; ring
  have hd : (congrMat v).det≠0 := by rw [congr_det]; positivity
  have hu : IsUnit (lower v) := by
    apply (lower v).isUnit_iff_isUnit_det.mpr
    apply isUnit_iff_ne_zero.mpr
    simpa [lower,Matrix.det_fin_three] using hpos.ne'
  have hpre (x : V) : (congrMat v).toLin' x∈pdCone ↔ x∈pdCone := by
    change (block _).PosDef ↔ (block x).PosDef
    rw [conjugate]
    exact hu.posDef_star_left_conjugate_iff
  have htr (x : V) : (block ((congrMat v).toLin' x)).trace=(block (chol v)*block x).trace := by
    rw [conjugate,gram_eq,Matrix.trace_mul_cycle]
  let f : V→ℝ≥0∞ := pdCone.indicator (fun x => ENNReal.ofReal (exp (-(block x).trace)))
  have heq := linear_scale (congrMat v) hd f
  have hmeas : MeasurableSet pdCone := by
    rw [←chol_image]
    exact (cone_meas.image_of_continuousOn_injOn (by
      unfold chol; fun_prop) chol_inj)
  have hvf : (∫⁻ y, f y) = ENNReal.ofReal (Real.pi^2/2) := by
    rw [← identity_matrix_gamma]; exact lintegral_indicator hmeas _
  rw [hvf,congr_det,abs_of_pos (inv_pos.mpr (pow_pos hpos 4)),←ENNReal.ofReal_mul (by positivity)] at heq
  have hfun : (fun x : V => f ((congrMat v).toLin' x)) =
      pdCone.indicator (fun x => ENNReal.ofReal (exp (-(block (chol v)*block x).trace))) := by
    funext x
    by_cases hx : x∈pdCone
    · simp only [f,Set.indicator_of_mem hx,Set.indicator_of_mem ((hpre x).mpr hx),htr]
    · simp only [f,Set.indicator_of_notMem hx,Set.indicator_of_notMem (mt (hpre x).mp hx)]
  rw [hfun,lintegral_indicator hmeas] at heq
  rw [heq,hda]
  congr 1
  ring


end TetrahedronGamma



/-!
# The scalar Schwinger identity in the broken-stick integral

Hrishikesh Huilgolkar. This verifies an analytic input used in Vamshi
Jandhyala's 2026 tetrahedron integral. The proof pairs the substitutions
u ↦ a/u and u ↦ u−a/u in a positive Gaussian integral.
-/
namespace TetrahedronSchwinger
open Real MeasureTheory Set
open scoped ENNReal Topology
private noncomputable def ψ (a u : ℝ) := u-a/u
private noncomputable def gaussian (x : ℝ) := ENNReal.ofReal (Real.exp (-x^2))

private lemma reduce_lintegral {f df : ℝ → ℝ} {target : Set ℝ} (hg : f '' Ioi 0=target)
    (hd : ∀ x : ℝ, 0<x → HasDerivAt f (df x) x) (hj : InjOn f (Ioi 0)) (g : ℝ → ℝ≥0∞) :
    ∫⁻ x in target, g x = ∫⁻ u in Ioi (0:ℝ), ENNReal.ofReal (|df u|)*g (f u) := by
  rw [←hg]
  exact lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi (fun u hu => (hd _ hu).hasDerivWithinAt) hj g

private lemma reciprocal_substitution (a : ℝ) (ha : 0<a) (g : ℝ → ℝ≥0∞) :
    ∫⁻ u in Ioi (0:ℝ), g u = ∫⁻ u in Ioi (0:ℝ), ENNReal.ofReal (a/u^2)*g (a/u) := by
  have he : (fun u : ℝ => a/u) '' Ioi 0=Ioi 0 := by
    ext x
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact div_pos ha hu
    · intro hx
      refine ⟨a/x,div_pos ha hx,?_⟩
      field_simp
  have hd (x : ℝ) (hx : 0<x) : HasDerivAt (fun x : ℝ => a/x) (-(a/x^2)) x := by
    have hdx : HasDerivAt (fun y : ℝ => a/y) ((0*x-a*1)/x^2) x :=
      (hasDerivAt_const x a).div (hasDerivAt_id x) hx.ne'
    simpa only [zero_mul,mul_one,zero_sub,neg_div] using hdx
  have hj : InjOn (fun u : ℝ => a/u) (Ioi 0) := by
    intro x hx y hy h
    have hh := (div_eq_div_iff hx.ne' hy.ne').mp h
    nlinarith
  rw [reduce_lintegral he hd hj g]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro u hu
  simp [abs_of_nonpos (neg_nonpos.mpr (div_nonneg ha.le (sq_nonneg u)))]

private theorem psi_range {a : ℝ} (ha : 0<a) : ψ a '' Ioi 0=univ := by
  apply Set.eq_univ_of_forall
  intro y
  let t := Real.sqrt (y^2+4*a)
  have ht : 0≤t := Real.sqrt_nonneg _
  have ht2 : t^2=y^2+4*a := Real.sq_sqrt (by positivity)
  have hy : 0<y+t := by
    by_contra! h
    nlinarith [mul_nonneg (neg_nonneg.mpr h) (sub_nonneg.mpr (show y≤t by linarith))]
  refine ⟨(y+t)/2,by exact half_pos hy,?_⟩
  unfold ψ
  field_simp
  nlinarith

private lemma psi_deriv (a x : ℝ) (hx : 0<x) :
    HasDerivAt (ψ a) (1+a/x^2) x := by
  have hdx : HasDerivAt (ψ a) (1-(0*x-a*1)/x^2) x :=
    (hasDerivAt_id x).sub ((hasDerivAt_const x a).div (hasDerivAt_id x) hx.ne')
  simpa only [zero_mul,mul_one,zero_sub,neg_div,sub_neg_eq_add] using hdx

private lemma psi_inj (a : ℝ) (ha : 0<a) : InjOn (ψ a) (Ioi 0) := by
  have h : StrictMonoOn (ψ a) (Ioi 0) := by
    intro x hx y hy hxy
    have hd : a/y < a/x := div_lt_div_of_pos_left ha hx hxy
    unfold ψ
    linarith
  exact h.injOn

private theorem gaussian_mass : (∫⁻ x : ℝ, gaussian x)=ENNReal.ofReal (Real.sqrt Real.pi) := by
  have hi := integrable_exp_neg_mul_sq (show (0:ℝ)<1 by norm_num)
  have hh := ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => (Real.exp_pos _).le)
  have hG : (∫ x : ℝ, Real.exp (-x^2))=Real.sqrt Real.pi := by simpa using integral_gaussian 1
  simpa [gaussian,hG] using hh.symm

/-- The transformed Gaussian on the positive half-line has exactly half
the full Gaussian mass. -/
theorem paired_half_gaussian {a : ℝ} (ha : 0<a) :
    2*(∫⁻ u in Ioi (0:ℝ), gaussian (ψ a u)) = ENNReal.ofReal (Real.sqrt Real.pi) := by
  let g := fun u => gaussian (ψ a u)
  have hm : Measurable g := by unfold g gaussian ψ; fun_prop
  have hg := reciprocal_substitution a ha g
  have hpair : (∫⁻ u in Ioi (0:ℝ), g u) =
      ∫⁻ u in Ioi (0:ℝ), ENNReal.ofReal (a/u^2)*g u := by
    rw [hg]
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro u hu
    have hw : ψ a (a/u) = -ψ a u := by unfold ψ; field_simp; ring
    simp [g,gaussian,hw]
  have hh := reduce_lintegral (psi_range ha) (psi_deriv a) (psi_inj a ha) gaussian
  rw [Measure.restrict_univ,gaussian_mass] at hh
  rw [hh]
  calc
    2 * (∫⁻ u in Ioi (0:ℝ), g u) = (∫⁻ u in Ioi (0:ℝ), g u) +
        ∫⁻ u in Ioi (0:ℝ), ENNReal.ofReal (a/u^2)*g u := by rw [←hpair,two_mul]
    _ = ∫⁻ u in Ioi (0:ℝ), g u+ENNReal.ofReal (a/u^2)*g u := (lintegral_add_left hm _).symm
    _ = _ := by
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro u hu
      have hn : 0≤a/u^2 := div_nonneg ha.le (sq_nonneg _)
      change g u+ENNReal.ofReal (a/u^2)*g u=ENNReal.ofReal (|1+a/u^2|)*g u
      rw [abs_of_nonneg (by linarith : 0≤1+a/u^2),ENNReal.ofReal_add (by norm_num) hn,
        add_mul,ENNReal.ofReal_one,one_mul]

/-- The Schwinger representation in the source paper, with its normalizing
factor moved to the right. All integrals in this statement are nonnegative. -/
theorem schwinger (l : ℝ) (hl : 0<l) :
    (∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal ((Real.sqrt t)⁻¹*
        Real.exp (-(t*l^2)-1/(4*t)))) =
        ENNReal.ofReal (Real.sqrt Real.pi * Real.exp (-l)/l) := by
  let f := fun u : ℝ => (u/l)^2
  have hmap : f '' Ioi 0=Ioi 0 := by
    ext t
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact sq_pos_of_pos (div_pos hu hl)
    · intro ht
      refine ⟨l*Real.sqrt t,mul_pos hl (Real.sqrt_pos.mpr ht),?_⟩
      simp [f,hl.ne',Real.sq_sqrt ht.le]
  have hder (u : ℝ) (_ : 0<u) : HasDerivAt f (2*u/l^2) u := by
    have h1 : HasDerivAt (fun v:ℝ => v/l) (1/l) u := (hasDerivAt_id u).div_const l
    have h2 : HasDerivAt f ((2:ℝ)*(u/l)^(2-1:ℕ)*(1/l)) u := h1.pow 2
    convert h2 using 1
    ring
  have hinj : InjOn f (Ioi 0) := by
    intro u hu v hv hh
    have he : u/l=v/l := by
      have hp := div_pos hu hl
      have hq := div_pos hv hl
      change (u/l)^2=(v/l)^2 at hh
      nlinarith [sq_nonneg (u/l-v/l)]
    exact (div_left_inj' hl.ne').mp he
  rw [reduce_lintegral hmap hder hinj]
  let g := fun u => gaussian (ψ (l/2) u)
  have hg : Measurable g := by unfold g gaussian ψ; fun_prop
  calc
    _ = ∫⁻ u in Ioi (0:ℝ), ENNReal.ofReal (Real.exp (-l)/l)*(2*g u) := by
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro u hu
      have hu' : 0<u := hu
      have hv := div_pos hu' hl
      have hz : -((u/l)^2*l^2)-1/(4*(u/l)^2) = -l-(ψ (l/2) u)^2 := by
        unfold ψ
        field_simp
        ring
      have ha : 0≤2*u/l^2 := by positivity
      change ENNReal.ofReal (|2*u/l^2|)*ENNReal.ofReal
         ((Real.sqrt ((u/l)^2))⁻¹*Real.exp (-((u/l)^2*l^2)-1/(4*(u/l)^2))) = ENNReal.ofReal (Real.exp (-l)/l)*(2*g u)
      rw [abs_of_nonneg ha,Real.sqrt_sq hv.le,hz,sub_eq_add_neg,Real.exp_add]
      unfold g gaussian
      rw [←ENNReal.ofReal_mul ha, show (2:ℝ≥0∞)=ENNReal.ofReal (2:ℝ) by norm_num,
        ←ENNReal.ofReal_mul (by norm_num),←ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp
    _ = _ := by
      have h2 : Measurable (fun u => 2*g u) := measurable_const.mul hg
      rw [lintegral_const_mul (f:=fun u => 2*g u) _ h2,lintegral_const_mul 2 hg,
        paired_half_gaussian (half_pos hl),←ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring

end TetrahedronSchwinger




namespace TetrahedronTransform
open MeasureTheory Matrix Set Real TetrahedronGeometry TetrahedronGamma
open scoped ENNReal Matrix
private lemma product_integral {n : ℕ} (μ : Fin n → Measure ℝ) [∀ i,SigmaFinite (μ i)]
    (f : Fin n → ℝ → ℝ≥0∞) (hf : ∀ i,Measurable (f i)) :
    (∫⁻ x : Fin n → ℝ, ∏ i,f i (x i) ∂Measure.pi μ)=∏ i,∫⁻ z,f i z ∂μ i := by
  induction n with
  | zero => simp
  | succ n ih =>
    let E := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm
    have hm := (measurePreserving_piFinSuccAbove μ 0).symm
    rw [←hm.lintegral_comp_emb E.measurableEmbedding]
    simp_rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      Fin.prod_univ_succ,Fin.insertNth_zero,Equiv.coe_fn_mk,Fin.cons_succ,Fin.zero_succAbove,cast_eq,Fin.cons_zero]
    rw [lintegral_prod_mul (g:=fun y : Fin n→ℝ => ∏ i,f i.succ (y i)) (hf 0).aemeasurable ((Finset.measurable_prod _ (fun i _=>(hf i.succ).comp (measurable_pi_apply i))).aemeasurable),ih (fun i => μ i.succ) (fun i => f i.succ) (fun i => hf i.succ)]

private noncomputable def posMeasure : Measure ℝ := volume.restrict (Ioi 0)
private instance : SigmaFinite posMeasure := by unfold posMeasure; infer_instance
private noncomputable def paramMeasure : Measure Six := Measure.pi (fun _ => posMeasure)
private instance : SigmaFinite paramMeasure := by unfold paramMeasure; infer_instance
private noncomputable def schFactor (q t : ℝ) :=
  ENNReal.ofReal ((Real.sqrt t)⁻¹*Real.exp (-(t*q)-1/(4*t)))
private noncomputable def joint (x t : Six) :=
  ∏ i, schFactor (readGram (gramBlock x) i) (t i)

private lemma qprod (q : Six) (hq : ∀ i,0<q i) :
    (∫⁻ t,∏ i,schFactor (q i) (t i) ∂paramMeasure)=ENNReal.ofReal (Real.pi^3)*sqWeight q := by
  unfold paramMeasure
  rw [product_integral _ _ (fun _ => by unfold schFactor; fun_prop)]
  have hs (i : Fin 6) : (∫⁻ t,schFactor (q i) t ∂posMeasure) =
      ENNReal.ofReal (Real.sqrt Real.pi * Real.exp (-Real.sqrt (q i))/Real.sqrt (q i)) := by
    simpa [posMeasure,schFactor,Real.sq_sqrt (hq i).le] using
      TetrahedronSchwinger.schwinger (Real.sqrt (q i)) (Real.sqrt_pos.mpr (hq i))
  simp_rw [hs]
  have hn (i : Fin 6) : 0≤Real.sqrt Real.pi*Real.exp (-Real.sqrt (q i))/Real.sqrt (q i) := by positivity
  rw [←ENNReal.ofReal_prod_of_nonneg (fun i _=>hn i),sqWeight,←ENNReal.ofReal_mul (by positivity),
    Finset.prod_div_distrib,Finset.prod_mul_distrib,←Real.exp_sum,Finset.sum_neg_distrib]
  congr 1
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rw [show Real.sqrt Real.pi^6=(Real.sqrt Real.pi^2)^3 by ring,Real.sq_sqrt Real.pi_pos.le]
  ring

private noncomputable def precision (t : Six) : Six :=
  ![t 0+t 3+t 4,-t 3,t 1+t 3+t 5,-t 4,-t 5,t 2+t 4+t 5]
private lemma energy (x t : Six) : (block (precision t)*gramBlock x).trace =
    ∑ i,t i*readGram (gramBlock x) i := by
  simp [block,precision,readGram,gramBlock,Matrix.trace,Fin.sum_univ_succ]; ring

private lemma precision_pos {t : Six} (ht : ∀ i,0<t i) : precision t∈pdCone := by
  change (block (precision t)).PosDef
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;> simp [block,precision,Matrix.conjTranspose_apply]
  · intro v hv
    have e : star v ⬝ᵥ (block (precision t) *ᵥ v) =
        t 0*(v 0)^2+t 1*(v 1)^2+t 2*(v 2)^2+
        t 3*(v 0-v 1)^2+t 4*(v 0-v 2)^2+t 5*(v 1-v 2)^2 := by
      simp [block,precision,dotProduct,Matrix.mulVec,Fin.sum_univ_succ]; ring
    rw [e]
    have nn (i : Fin 6) (y : ℝ) : 0≤t i*y^2 := mul_nonneg (ht i).le (sq_nonneg _)
    have hn : ∃ i,v i≠0 := by by_contra! h; exact hv (funext h)
    obtain ⟨i,hi⟩ := hn
    have hd : 0<t 0*(v 0)^2+t 1*(v 1)^2+t 2*(v 2)^2 := by
      fin_cases i
      · change v 0 ≠ 0 at hi
        have := mul_pos (ht 0) (sq_pos_of_ne_zero hi); linarith [nn 1 (v 1),nn 2 (v 2)]
      · change v 1 ≠ 0 at hi
        have := mul_pos (ht 1) (sq_pos_of_ne_zero hi); linarith [nn 0 (v 0),nn 2 (v 2)]
      · change v 2 ≠ 0 at hi
        have := mul_pos (ht 2) (sq_pos_of_ne_zero hi); linarith [nn 0 (v 0),nn 1 (v 1)]
    linarith [nn 3 (v 0-v 1),nn 4 (v 0-v 2),nn 5 (v 1-v 2)]
end TetrahedronTransform


namespace TetrahedronTransform
open MeasureTheory Matrix Set Real TetrahedronGeometry TetrahedronGamma
open scoped ENNReal Matrix

private noncomputable def paramWeight (t : Six) : ℝ :=
  ∏ i,(Real.sqrt (t i))⁻¹*Real.exp (-1/(4*t i))
private lemma joint_factor (x t : Six) : joint x t =
    ENNReal.ofReal (paramWeight t) * ENNReal.ofReal (Real.exp (-(block (precision t)*gramBlock x).trace)) := by
  have hn (i : Fin 6) : 0≤(Real.sqrt (t i))⁻¹*Real.exp (-(t i*readGram (gramBlock x) i)-1/(4*t i)) := by positivity
  have hp : 0≤paramWeight t := Finset.prod_nonneg (fun _ _ => mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (Real.exp_pos _).le)
  rw [←ENNReal.ofReal_mul hp]
  simp only [joint,schFactor,←ENNReal.ofReal_prod_of_nonneg (fun i _ => hn i),
    energy,←Finset.sum_neg_distrib,Real.exp_sum,paramWeight,←Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [mul_assoc,←Real.exp_add]
  ring_nf

private lemma param_ae : ∀ᵐ t ∂paramMeasure, ∀ i,0<t i := by
  have eq : paramMeasure=(volume : Measure Six).restrict (univ.pi (fun _ => Ioi 0)) := by
    change Measure.pi (fun _ : Fin 6 => (volume : Measure ℝ).restrict (Ioi 0))=(Measure.pi (fun _ : Fin 6 => (volume : Measure ℝ))).restrict _
    rw [Measure.restrict_pi_pi]
  rw [eq]
  filter_upwards [ae_restrict_mem (μ:=volume) (MeasurableSet.univ_pi (fun _=>measurableSet_Ioi))] with x hx
  exact fun i => hx i (mem_univ i)

/-- Six Schwinger transforms and the rank-three matrix-gamma integral,
in positive Schwinger coordinates before inversion of the six coordinates. -/
theorem exponential_to_schwinger_parameters :
    ENNReal.ofReal (Real.pi^3) * (8*markedExpMass) =
      ∫⁻ t, ENNReal.ofReal (paramWeight t * (Real.pi^2/(2*(block (precision t)).det^2))) ∂paramMeasure := by
  rw [←gram_integral_mass,←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hraw (x : Six) (hx : x∈pdCone) : ∀ i,0<readGram (gramBlock x) i := by
    rw [←toLengths_read]
    exact positive_squared (by rwa [lengths_inverse])
  have hj : Measurable (Function.uncurry joint) := by
    unfold Function.uncurry joint schFactor readGram gramBlock
    apply Finset.measurable_prod
    intro i hi
    fin_cases i <;> simp <;> fun_prop
  calc
    _ = ∫⁻ x in pdCone, ∫⁻ t, joint x t ∂paramMeasure := by
      apply setLIntegral_congr_fun (s:={x : Six | (gramBlock x).PosDef})
      · change MeasurableSet pdCone
        rw [←chol_image]
        exact cone_meas.image_of_continuousOn_injOn (by unfold chol; fun_prop) chol_inj
      · intro x hx
        exact (qprod (readGram (gramBlock x)) (hraw x hx)).symm
    _ = ∫⁻ t, (∫⁻ x in pdCone, joint x t) ∂paramMeasure := lintegral_lintegral_swap hj.aemeasurable
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [param_ae] with t ht
      simp_rw [joint_factor]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      change ENNReal.ofReal (paramWeight t)*(∫⁻ x in pdCone,ENNReal.ofReal (exp (-(block (precision t)*block x).trace)))=_
      rw [matrix_gamma _ (precision_pos ht)]
      exact (ENNReal.ofReal_mul (Finset.prod_nonneg (fun _ _ =>
        mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (Real.exp_pos _).le))).symm

end TetrahedronTransform


namespace TetrahedronTransform
open MeasureTheory Matrix Set Real TetrahedronGeometry TetrahedronGamma
open scoped ENNReal Matrix

private noncomputable def invertParams (b : Six) : Six := fun i => 1/(4*b i)
private noncomputable def invJac (b : Six) : Six →L[ℝ] Six :=
  LinearMap.toContinuousLinearMap (Matrix.diagonal (fun i => -(4*b i^2)⁻¹)).toLin'

private lemma invert_deriv {b : Six} (hb : b∈positiveOrthant) :
    HasFDerivAt (𝕜:=ℝ) invertParams (invJac b) b := by
  apply hasFDerivAt_pi'.mpr
  intro i
  have h := (hasFDerivAt_apply (𝕜:=ℝ) i b).const_mul (4:ℝ)
  have hne : 4*b i≠0 := mul_ne_zero (by norm_num) (hb i).ne'
  have hi := (hasDerivAt_inv hne).comp_hasFDerivAt b h
  change HasFDerivAt (fun b : Six => 1/(4*b i)) _ b
  simp only [one_div]
  apply hi.congr_fderiv
  ext y
  simp [invJac,Matrix.toLin'_apply,Matrix.mulVec_diagonal]
  field_simp

private lemma invself (b : Six) : invertParams (invertParams b)=b := by
  funext i
  by_cases h : b i=0
  · simp [invertParams,h]
  · simp [invertParams,field]

private lemma invorth {b : Six} (hb : b∈positiveOrthant) : invertParams b∈positiveOrthant :=
  fun i => one_div_pos.mpr (mul_pos (by norm_num) (hb i))

private lemma invert_change (g : Six→ℝ≥0∞) : (∫⁻ t in positiveOrthant,g t)=
    ∫⁻ b in positiveOrthant, ENNReal.ofReal ((4:ℝ)^6*(∏ i,b i)^2)⁻¹*g (invertParams b) := by
  have hi : InjOn invertParams positiveOrthant := fun x _ y _ h => by
    simpa only [invself] using congrArg invertParams h
  have him : invertParams '' positiveOrthant=positiveOrthant := by
    ext x
    exact ⟨fun ⟨v,hv,he⟩=>he ▸ invorth hv, fun hx=>⟨invertParams x,invorth hx,invself x⟩⟩
  have h := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume orthant_meas
    (fun x hx => (invert_deriv hx).hasFDerivWithinAt) hi g
  rw [him] at h
  rw [h]
  apply setLIntegral_congr_fun orthant_meas
  intro b hb
  dsimp only
  congr 2
  simp only [invJac,LinearMap.det_toContinuousLinearMap,LinearMap.det_toLin',Matrix.det_diagonal,Fin.prod_univ_succ]
  have h0:=(hb 0).ne'; have h1:=(hb 1).ne'; have h2:=(hb 2).ne'; have h3:=(hb 3).ne'; have h4:=(hb 4).ne'; have h5:=(hb 5).ne'
  rw [abs_of_nonneg (by simp only [neg_mul, mul_neg,neg_neg]; positivity)]
  field_simp
  ring

private lemma param_measure : paramMeasure=volume.restrict positiveOrthant := by
  change Measure.pi (fun _ : Fin 6 => (volume : Measure ℝ).restrict (Ioi 0))=_
  rw [←Measure.restrict_pi_pi]
  congr 1
  ext v
  simp [positiveOrthant]

private lemma paramWeight_inv {b : Six} (_hb : b∈positiveOrthant) :
    paramWeight (invertParams b)=64*(∏ i,Real.sqrt (b i))*Real.exp (-∑ i,b i) := by
  have hi (i : Fin 6) : (Real.sqrt (invertParams b i))⁻¹=2*Real.sqrt (b i) := by
    norm_num [invertParams,one_div]
  have hself (i : Fin 6) : 1/(4*invertParams b i)=b i := congrFun (invself b) i
  simp only [paramWeight,hi,neg_div,hself,Finset.prod_mul_distrib,←Real.exp_sum,
    Finset.sum_neg_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  norm_num
end TetrahedronTransform


namespace TetrahedronTransform
open MeasureTheory Matrix Set Real TetrahedronGeometry TetrahedronGamma
open scoped ENNReal Matrix

/-- The first Symanzik polynomial, as the 16 products complementary to
spanning trees for the coordinate order 01, 02, 03, 12, 13, 23. -/
def symanzik (b : Six) := b 0*b 1*b 3+
    b 0*b 1*b 4+
    b 0*b 1*b 5+
    b 0*b 2*b 3+
    b 0*b 2*b 4+
    b 0*b 2*b 5+
    b 0*b 3*b 5+
    b 0*b 4*b 5+
    b 1*b 2*b 3+
    b 1*b 2*b 4+
    b 1*b 2*b 5+
    b 1*b 3*b 4+
    b 1*b 4*b 5+
    b 2*b 3*b 4+
    b 2*b 3*b 5+
    b 3*b 4*b 5

private lemma inverse_precision {b : Six} (hb : b∈positiveOrthant) :
    (block (precision (invertParams b))).det = symanzik b / (64*∏ i,b i) := by
  have h0 := (hb 0).ne'; have h1 := (hb 1).ne'; have h2 := (hb 2).ne'
  have h3 := (hb 3).ne'; have h4 := (hb 4).ne'; have h5 := (hb 5).ne'
  simp [precision,block,invertParams,symanzik,Matrix.det_fin_three,Fin.prod_univ_succ]
  field_simp
  ring

/-- The nonsingular marked tetrahedron probability as an explicit positive
six-dimensional Feynman integral, following Jandhyala's transformation. -/
theorem feynman_mass : markedExpMass = ENNReal.ofReal (4/Real.pi)*
    ∫⁻ b in positiveOrthant, ENNReal.ofReal
      (Real.exp (-(∑ i,b i))*(∏ i,Real.sqrt (b i))/(symanzik b)^2) := by
  have h := exponential_to_schwinger_parameters
  rw [param_measure,invert_change] at h
  have eq : (∫⁻ b in positiveOrthant, ENNReal.ofReal ((4:ℝ)^6*(∏ i,b i)^2)⁻¹*
      ENNReal.ofReal (paramWeight (invertParams b)*(π^2/(2*(block (precision (invertParams b))).det^2)))) =
      ENNReal.ofReal (32*π^2)* ∫⁻ b in positiveOrthant, ENNReal.ofReal
        (Real.exp (-(∑ i,b i))*(∏ i,Real.sqrt (b i))/(symanzik b)^2) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply setLIntegral_congr_fun orthant_meas
    intro b hb
    dsimp only
    rw [paramWeight_inv hb,inverse_precision hb]
    have hp := Finset.prod_pos (fun i (_ : i∈(Finset.univ : Finset (Fin 6)))=>hb i)
    have hU : symanzik b≠0 := by
      have := (show (block (precision (invertParams b))).PosDef from precision_pos (invorth hb)).det_pos
      change 0<(block (precision (invertParams b))).det at this
      rw [inverse_precision hb] at this
      exact fun h => by rw [h,zero_div] at this; exact this.false
    rw [←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
    ring
  rw [eq] at h
  change ENNReal.ofReal (π^3)*(8*markedExpMass)=_ at h
  have hfac : ENNReal.ofReal (π^3)*8 = ENNReal.ofReal (π^3*8) := by
    rw [ENNReal.ofReal_mul (by positivity)]; simp
  rw [←mul_assoc,hfac] at h
  have hpos : 0<π^3*8 := by positivity
  apply (ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top).mp
  rw [h,←mul_assoc,←ENNReal.ofReal_mul hpos.le]
  congr 2
  field_simp; ring
end TetrahedronTransform




/-!
# Ordered Schwinger-parameter sectors
Hrishikesh Huilgolkar. Positive six-tuples in descending order are
parametrized by their largest coordinate and five successive ratios.
-/
namespace TetrahedronSectorChange
open Matrix Set Real MeasureTheory
open scoped Matrix ENNReal
abbrev V := Fin 6 → ℝ
def domain : Set V := {x| (∀ i,0<x i) ∧ ∀ j : Fin 5,x j.succ<1}
def sector : Set V := {x| (∀ i,0<x i) ∧ ∀ j : Fin 5,x j.succ<x j.castSucc}
def cum (x : V) : V := ![x 0,x 0*x 1,x 0*x 1*x 2,x 0*x 1*x 2*x 3,x 0*x 1*x 2*x 3*x 4,x 0*x 1*x 2*x 3*x 4*x 5]
private noncomputable def ratios (b : V) : V := ![b 0,b 1/b 0,b 2/b 1,b 3/b 2,b 4/b 3,b 5/b 4]
private noncomputable def derivMat (x : V) : Matrix (Fin 6) (Fin 6) ℝ :=
  !![1,0,0,0,0,0;
     x 1,x 0,0,0,0,0;
     x 1*x 2,x 0*x 2,x 0*x 1,0,0,0;
     x 1*x 2*x 3,x 0*x 2*x 3,x 0*x 1*x 3,x 0*x 1*x 2,0,0;
     x 1*x 2*x 3*x 4,x 0*x 2*x 3*x 4,x 0*x 1*x 3*x 4,x 0*x 1*x 2*x 4,x 0*x 1*x 2*x 3,0;
     x 1*x 2*x 3*x 4*x 5,x 0*x 2*x 3*x 4*x 5,x 0*x 1*x 3*x 4*x 5,x 0*x 1*x 2*x 4*x 5,x 0*x 1*x 2*x 3*x 5,x 0*x 1*x 2*x 3*x 4]
private noncomputable def derivC (x : V) : V →L[ℝ] V := LinearMap.toContinuousLinearMap (derivMat x).toLin'
private lemma deriv (x : V) : HasFDerivAt (𝕜:=ℝ) cum (derivC x) x := by
  have h (i : Fin 6) := hasFDerivAt_apply (𝕜:=ℝ) i x
  apply hasFDerivAt_pi'.mpr
  intro i; fin_cases i
  · apply (h 0).congr_fderiv
    ext v
    simp [derivMat,derivC,Matrix.toLin'_apply,dotProduct,Fin.sum_univ_succ]
  · apply ((h 0).mul (h 1)).congr_fderiv
    ext v
    simp [derivMat,derivC,Matrix.toLin'_apply,dotProduct,Fin.sum_univ_succ]; ring
  · apply (((h 0).mul (h 1)).mul (h 2)).congr_fderiv
    ext v
    simp [derivMat,derivC,Matrix.toLin'_apply,dotProduct,Fin.sum_univ_succ]; ring
  · apply ((((h 0).mul (h 1)).mul (h 2)).mul (h 3)).congr_fderiv
    ext v
    simp [derivMat,derivC,Matrix.toLin'_apply,dotProduct,Fin.sum_univ_succ]; ring
  · apply (((((h 0).mul (h 1)).mul (h 2)).mul (h 3)).mul (h 4)).congr_fderiv
    ext v
    simp [derivMat,derivC,Matrix.toLin'_apply,dotProduct,Fin.sum_univ_succ]; ring
  · apply ((((((h 0).mul (h 1)).mul (h 2)).mul (h 3)).mul (h 4)).mul (h 5)).congr_fderiv
    ext v
    simp [derivMat,derivC,Matrix.toLin'_apply,dotProduct,Fin.sum_univ_succ]; ring
private lemma dval (x : V) : (derivC x).det=x 0^5*x 1^4*x 2^3*x 3^2*x 4 := by
  rw [derivC,LinearMap.det_toContinuousLinearMap,LinearMap.det_toLin',Matrix.det_of_isLowerTriangular]
  · simp [derivMat,Fin.prod_univ_succ]; ring
  · intro i j hij; fin_cases i <;> fin_cases j <;> first | rfl | contradiction
private lemma cum_pos (x : V) (hx : ∀ i,0<x i) (i : Fin 6) : 0<cum x i := by
  have h0 := hx 0; have h1 := hx 1; have h2 := hx 2; have h3 := hx 3; have h4 := hx 4; have h5 := hx 5
  fin_cases i <;> simp [cum] <;> positivity
private lemma successor (x : V) (i : Fin 5) : cum x i.succ=cum x i.castSucc*x i.succ := by
  fin_cases i <;> rfl
private lemma cum_ratio (b : V) (hb : ∀ i,0<b i) : cum (ratios b)=b := by
  have h0 := (hb 0).ne'; have h1 := (hb 1).ne'; have h2 := (hb 2).ne'
  have h3 := (hb 3).ne'; have h4 := (hb 4).ne'
  funext i; fin_cases i <;> simp [cum,ratios,field]
private lemma ratio_cum (x : V) (hx : ∀ i,0<x i) : ratios (cum x)=x := by
  have h0 := (hx 0).ne'; have h1 := (hx 1).ne'; have h2 := (hx 2).ne'
  have h3 := (hx 3).ne'; have h4 := (hx 4).ne'
  funext i; fin_cases i <;> simp [cum,ratios,field]
private lemma mem_ratio (b : V) (i : Fin 5) : ratios b i.succ=b i.succ/b i.castSucc := by
  fin_cases i <;> rfl
private lemma cmap : cum '' domain=sector := by
  ext b
  constructor
  · rintro ⟨x,hx,rfl⟩
    refine ⟨cum_pos _ hx.1,fun i=>?_⟩
    rw [successor]
    exact mul_lt_of_lt_one_right (cum_pos _ hx.1 _) (hx.2 i)
  · intro hb
    refine ⟨ratios b,⟨?_,?_⟩,cum_ratio _ hb.1⟩
    · intro i; refine Fin.cases ?_ (fun i => ?_) i
      · exact hb.1 0
      · rw [mem_ratio]; exact div_pos (hb.1 _) (hb.1 _)
    · intro i; rw [mem_ratio]; exact (div_lt_one (hb.1 _)).mpr (hb.2 i)
private lemma dmeas : MeasurableSet domain := by
  change MeasurableSet ({x : V | ∀ i,0<x i} ∩ {x : V| ∀ j : Fin 5,x j.succ<1})
  simp only [Set.ofPred_forall]
  exact (MeasurableSet.iInter (fun i => (isOpen_lt continuous_const (continuous_apply i)).measurableSet)).inter
    (MeasurableSet.iInter (fun j : Fin 5 => (isOpen_lt (continuous_apply j.succ) continuous_const).measurableSet))
theorem ordered_sector_integral (f : V→ℝ≥0∞) : (∫⁻ b in sector, f b)=
    ∫⁻ x in domain, ENNReal.ofReal (x 0^5*x 1^4*x 2^3*x 3^2*x 4)*f (cum x) := by
  have hi : InjOn cum domain := fun x hx y hy h => (ratio_cum x hx.1).symm.trans ((congrArg ratios h).trans (ratio_cum y hy.1))
  have h := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume dmeas
    (fun x _ => (deriv x).hasFDerivWithinAt) hi f
  rw [cmap] at h
  rw [h]
  apply setLIntegral_congr_fun dmeas
  intro x hx; dsimp only
  have h0:=hx.1 0; have h1:=hx.1 1; have h2:=hx.1 2; have h3:=hx.1 3; have h4:=hx.1 4
  rw [dval,abs_of_pos (by positivity)]
end TetrahedronSectorChange


namespace TetrahedronSectorChange
open MeasureTheory Set
open scoped ENNReal
def permuted (o : Equiv.Perm (Fin 6)) (x : V) : V := fun i => x (o i)
def chamber (o : Equiv.Perm (Fin 6)) := permuted o ⁻¹' sector
private lemma positivesMeas : MeasurableSet {x : V | ∀ i,0<x i} := by
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter (fun i => (isOpen_lt continuous_const (continuous_apply i)).measurableSet)
private lemma chamberMeas (o : Equiv.Perm (Fin 6)) : MeasurableSet (chamber o) := by
  apply MeasurableSet.preimage _ (by unfold permuted; fun_prop)
  change MeasurableSet ({x : V | ∀ i,0<x i} ∩ {x : V|∀ j : Fin 5,x j.succ<x j.castSucc})
  apply positivesMeas.inter
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter (fun i : Fin 5 => (isOpen_lt (continuous_apply i.succ) (continuous_apply i.castSucc)).measurableSet)
private lemma inj_ae : ∀ᵐ x : V, Function.Injective x := by
  classical
  have he (i j : Fin 6) (hij : i≠j) : ∀ᵐ x : V, x i≠x j := by
    let T := LinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 6 => ℝ) i-LinearMap.proj j
    have hk : LinearMap.ker T ≠ ⊤ := by
      intro h
      have hm : (Pi.single i 1 : V) ∈ LinearMap.ker T := h ▸ Submodule.mem_top
      change (Pi.single i 1 : V) i-(Pi.single i 1 : V) j=0 at hm
      simp [Pi.single_eq_of_ne hij.symm] at hm
    have hz := Measure.addHaar_submodule (volume : Measure V) (LinearMap.ker T) hk
    rw [ae_iff]
    convert hz using 2
    ext x
    change ¬(x i≠x j) ↔ x i-x j=0
    simp only [not_not,sub_eq_zero]
  simp only [Function.Injective,Filter.eventually_all]
  intro i j
  by_cases hij : i=j
  · exact Filter.Eventually.of_forall (fun _ _ => hij)
  · exact (he i j hij).mono (fun _ hn h=>False.elim (hn h))
private lemma identify (o : Equiv.Perm (Fin 6)) (x : V) (hx : x∈chamber o) :
    o=Tuple.sort (fun i=>-x i) := by
  apply Tuple.eq_sort_iff.mpr
  have hs : StrictMono ((fun i=>-x i) ∘ o) := Fin.strictMono_iff_lt_succ.mpr
    (fun i=>neg_lt_neg (hx.2 i))
  exact ⟨hs.monotone,fun i j hij he=>False.elim ((hs hij).ne he)⟩
/-- The hyperplanes where two coordinates tie have zero measure. The sum
therefore traverses the 6! strictly ordered sectors exactly once. -/
theorem ordered_partition (f : V→ℝ≥0∞) :
    (∫⁻ x in {x : V | ∀ i,0<x i}, f x) =
       ∑ o : Equiv.Perm (Fin 6), ∫⁻ x in chamber o,f x := by
  classical
  have eq : {x : V | ∀ i,0<x i}=ᵐ[volume] ⋃ o,chamber o := by
    filter_upwards [inj_ae] with x hx
    apply propext
    constructor
    · intro hp
      let o:=Tuple.sort (fun i=>-x i)
      apply mem_iUnion.mpr
      refine ⟨o,fun i=>hp (o i),fun i=>?_⟩
      have hi : Function.Injective ((fun i=>-x i) ∘ o) := neg_injective.comp (hx.comp o.injective)
      have hlt := (Tuple.monotone_sort (fun i=>-x i)).strictMono_of_injective hi (Fin.castSucc_lt_succ (i:=i))
      exact neg_lt_neg_iff.mp hlt
    · intro hh i
      obtain ⟨o,ho⟩ := mem_iUnion.mp hh
      simpa [permuted] using ho.1 (o.symm i)
  rw [Measure.restrict_congr_set eq,lintegral_iUnion (fun i=>chamberMeas i),tsum_fintype]
  intro i j hij
  exact Set.disjoint_left.mpr fun x hi hj => hij ((identify _ _ hi).trans (identify _ _ hj).symm)
end TetrahedronSectorChange


namespace TetrahedronSectorChange
open MeasureTheory Matrix Set Real
open scoped ENNReal Matrix
private lemma gamma_scale (E : ℝ) (hE : 0<E) :
    (∫⁻ s in Ioi (0:ℝ), ENNReal.ofReal (s^2*exp (-(E*s))))=ENNReal.ofReal (2/E^3) := by
  have eq : (∫ s in Ioi (0:ℝ), s^2*exp (-(E*s)))=2/E^3 := by
    have hh := Real.integral_rpow_mul_exp_neg_mul_Ioi (a:=3) (r:=E) (by norm_num) hE
    norm_num [Nat.factorial] at hh; rw [hh]; ring
  have hi : IntegrableOn (fun s:ℝ => s^2*exp (-(E*s))) (Ioi 0) := by
    by_contra hn
    rw [integral_undef hn] at eq
    have hp : 0<2/E^3 := by positivity
    linarith
  rw [←ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall (fun s=>mul_nonneg (sq_nonneg s) (Real.exp_pos _).le)),eq]

abbrev Ratios := Fin 5 → ℝ
private def openCube : Set Ratios := univ.pi (fun _=>Ioo 0 1)
private def face (i : Fin 6) : Set ℝ := if i=0 then Ioi 0 else Ioo 0 1
private lemma domain_pi : domain=univ.pi face := by
  ext x
  simp only [Set.mem_univ_pi]
  constructor
  · intro hx i
    refine Fin.cases ?_ (fun j=>?_) i
    · simpa [face] using hx.1 0
    · simpa [face] using (show 0<x j.succ ∧ x j.succ<1 from ⟨hx.1 _,hx.2 _⟩)
  · intro h
    refine ⟨fun i=>?_,fun j=>?_⟩
    · refine Fin.cases ?_ (fun j=>?_) i
      · simpa [face] using h 0
      · have hh := h j.succ; simpa [face] using (show x j.succ∈Ioo 0 1 from (by simpa [face] using hh)).1
    · have hh := h j.succ; exact (show x j.succ∈Ioo 0 1 from (by simpa [face] using hh)).2

/-- Integrating out the leading ordered parameter leaves five successive ratios
and the exact factor 2/E³, for every positive continuous sector scale E. -/
theorem collapse_scale (E K : Ratios→ℝ) (hE : Measurable E) (hK : Measurable K)
    (hpos : ∀ y∈openCube, 0<E y) :
    (∫⁻ x in domain, ENNReal.ofReal (x 0^2*exp (-(E (Fin.tail x)*x 0)))*
        ENNReal.ofReal (K (Fin.tail x))) =
      ∫⁻ y in openCube, ENNReal.ofReal (2/(E y)^3)*ENNReal.ofReal (K y) := by
  let μ : Fin 6→Measure ℝ := fun i=>volume.restrict (face i)
  have hμ : volume.restrict domain=Measure.pi μ := by
    change (Measure.pi (fun _ : Fin 6 => (volume : Measure ℝ))).restrict domain=_
    rw [domain_pi,Measure.restrict_pi_pi]
  have hμ0 : μ 0=volume.restrict (Ioi 0) := by simp [μ,face]
  have hμT : Measure.pi (fun i : Fin 5=>μ i.succ)=volume.restrict openCube := by
    change _=(Measure.pi (fun _ : Fin 5=>(volume : Measure ℝ))).restrict _
    simp [openCube,μ,face,Measure.restrict_pi_pi]
  let f : V→ℝ≥0∞ := fun x => ENNReal.ofReal (x 0^2*exp (-(E (Fin.tail x)*x 0)))*ENNReal.ofReal (K (Fin.tail x))
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 6 => ℝ) 0).symm
  have hm := (measurePreserving_piFinSuccAbove μ 0).symm
  change (∫⁻ x in domain,f x)=_
  rw [hμ,←hm.lintegral_comp_emb e.measurableEmbedding]
  have ht : Measurable (Fin.tail : V→Ratios) := measurable_pi_iff.mpr fun _=>measurable_pi_apply _
  have hf : Measurable f := by unfold f; fun_prop
  change (∫⁻ x, (f ∘ e) x ∂(μ 0).prod (Measure.pi (fun i=>μ (Fin.succAbove 0 i))))=_
  rw [lintegral_prod_symm' _ (hf.comp e.measurable)]
  simp only [Fin.zero_succAbove,hμT,hμ0]
  apply setLIntegral_congr_fun (MeasurableSet.univ_pi (fun _=>measurableSet_Ioo))
  intro y hy
  have he (s:ℝ) : e (s,y)=Fin.cons s y := Fin.insertNth_zero' ..
  dsimp only [Function.comp]
  simp only [he,f,Fin.cons_zero,Fin.tail_cons]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,gamma_scale _ (hpos _ hy)]
end TetrahedronSectorChange


namespace TetrahedronSectorChange
open MeasureTheory Set Real TetrahedronTransform TetrahedronGeometry
open scoped ENNReal
private lemma permute_integral (o : Equiv.Perm (Fin 6)) (f : V→ℝ≥0∞) :
    (∫⁻ x in chamber o,f x) = ∫⁻ v in sector,f (permuted o.symm v) := by
  let e:=MeasurableEquiv.piCongrLeft (fun _ : Fin 6 => ℝ) o
  have hm:= volume_measurePreserving_piCongrLeft (fun _ : Fin 6=>ℝ) o
  have he (v : V) : e v=permuted o.symm v := by
    funext i
    simp [e,MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft_apply,permuted]
  have inv1 (x : V) : permuted o (permuted o.symm x)=x := by funext i; simp [permuted]
  have inv2 (x : V) : permuted o.symm (permuted o x)=x := by funext i; simp [permuted]
  have hi : e '' sector=chamber o := by
    ext x
    constructor
    · rintro ⟨v,hv,rfl⟩
      change permuted o (e v)∈sector
      rwa [he,inv1]
    · intro hx
      refine ⟨permuted o x,hx,?_⟩
      rw [he,inv2]
  have h := hm.setLIntegral_comp_emb e.measurableEmbedding f sector
  change (∫⁻ y in sector,f (e y))=∫⁻ x in e '' sector, f x at h
  rw [hi] at h
  simpa only [he] using h.symm

def profile (y : Ratios) : V := cum (Fin.cons 1 y)
private lemma cum_scale (s : ℝ) (y : Ratios) :
    cum (Fin.cons s y) = fun i => s *profile y i := by
  funext i
  have h (z:ℝ) (j:Fin 5) : (Fin.cons z y : V) j.succ=y j := by simp
  have h1 (z:ℝ) : (Fin.cons z y : V) 1=y 0 := h z 0
  have h2 (z:ℝ) : (Fin.cons z y : V) 2=y 1 := h z 1
  have h3 (z:ℝ) : (Fin.cons z y : V) 3=y 2 := h z 2
  have h4 (z:ℝ) : (Fin.cons z y : V) 4=y 3 := h z 3
  have h5 (z:ℝ) : (Fin.cons z y : V) 5=y 4 := h z 4
  fin_cases i <;> simp [cum,profile,h1,h2,h3,h4,h5] <;> ring

private lemma symanzik_scale (s:ℝ) (b : V) :
    symanzik (fun i=>s*b i)=s^3*symanzik b := by unfold symanzik; ring
private noncomputable def raw (b : V) : ℝ :=
  exp (-(∑ i,b i))*(∏ i,Real.sqrt (b i))/(symanzik b)^2
private def ratioJac (y : Ratios) := y 0^4*y 1^3*y 2^2*y 3
private def sumProfile (o : Equiv.Perm (Fin 6)) (y : Ratios) :=
  ∑ i,permuted o.symm (profile y) i
private noncomputable def coefProfile (o : Equiv.Perm (Fin 6)) (y : Ratios) :=
  ratioJac y*(∏ i,Real.sqrt (permuted o.symm (profile y) i))/
    (symanzik (permuted o.symm (profile y)))^2
private lemma cube_pos (y : Ratios) (hy : y∈openCube) (i : Fin 6) : 0<profile y i := by
  apply cum_pos
  intro j
  refine Fin.cases ?_ (fun j=>?_) j
  · norm_num
  · exact (hy j (mem_univ j)).1

private lemma raw_separate (o : Equiv.Perm (Fin 6)) (s : ℝ) (hs : 0<s) (y : Ratios) :
    s^5*ratioJac y*raw (permuted o.symm (cum (Fin.cons s y))) =
      (s^2*exp (-(sumProfile o y*s)))*coefProfile o y := by
  let b:=permuted o.symm (profile y)
  have he : permuted o.symm (cum (Fin.cons s y))=fun i=>s*b i := by rw [cum_scale]; rfl
  have h1 : (∏ i,Real.sqrt (s*b i)) = s^3*(∏ i,Real.sqrt (b i)) := by
    simp only [Real.sqrt_mul hs.le,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    rw [show Real.sqrt s^6=(Real.sqrt s^2)^3 by ring,Real.sq_sqrt hs.le]
  unfold raw
  rw [he,h1,symanzik_scale,←Finset.mul_sum]
  change _ = s^2*exp (-((∑ i,b i)*s))*(ratioJac y*(∏ i,Real.sqrt (b i))/(symanzik b)^2)
  rw [mul_comm (∑ i,b i) s]
  by_cases hh : symanzik b=0
  · simp [hh]
  · field_simp

/-- Jandhyala's actual tetrahedron integral as a sum of 6! five-dimensional
cubatures over the open unit cube, with the scale variable integrated out. -/
theorem geometric_sector_sum : markedExpMass =
    ENNReal.ofReal (4/π)* ∑ o : Equiv.Perm (Fin 6), ∫⁻ y in openCube,
       ENNReal.ofReal (2/(sumProfile o y)^3)*ENNReal.ofReal (coefProfile o y) := by
  rw [feynman_mass]
  congr 1
  change (∫⁻ x in {x : V|∀ i,0<x i},ENNReal.ofReal (raw x))=_
  rw [ordered_partition]
  apply Finset.sum_congr rfl
  intro o _
  rw [permute_integral,ordered_sector_integral,←collapse_scale]
  · apply setLIntegral_congr_fun dmeas
    intro x hx
    dsimp only
    let y:=Fin.tail x
    have he : Fin.cons (x 0) y=x := Fin.cons_self_tail x
    have hj : 0≤x 0^5*x 1^4*x 2^3*x 3^2*x 4 := by
      have h0:=hx.1 0; have h1:=hx.1 1; have h2:=hx.1 2; have h3:=hx.1 3; have h4:=hx.1 4; positivity
    rw [← ENNReal.ofReal_mul hj,← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
    congr 1
    have h:=raw_separate o (x 0) (hx.1 0) y
    rw [he] at h
    convert h using 1
    change x 0^5*x 1^4*x 2^3*x 3^2*x 4*_=x 0^5*(x 1^4*x 2^3*x 3^2*x 4)*_
    ring
  · unfold sumProfile permuted profile cum; fun_prop
  · unfold coefProfile ratioJac symanzik permuted profile cum; fun_prop
  · intro y hy; exact Finset.sum_pos (fun i _=> cube_pos _ hy _) Finset.univ_nonempty
end TetrahedronSectorChange



namespace TetrahedronSectors
open Matrix
def triples : List (ℕ×ℕ×ℕ) := [(0,1,2),(0,1,3),(0,1,4),(0,1,5),(0,2,3),(0,2,4),(0,2,5),(0,3,4),(0,3,5),(0,4,5),(1,2,3),(1,2,4),(1,2,5),(1,3,4),(1,3,5),(1,4,5),(2,3,4),(2,3,5),(2,4,5),(3,4,5)]
def starMasks : List ℕ := [7, 25, 42, 52]
def starAt (o : List ℕ) (t : ℕ×ℕ×ℕ) : Bool :=
  starMasks.contains (2^o.getD t.1 0+2^o.getD t.2.1 0+2^o.getD t.2.2 0)
def treeSum {K : Type*} [CommRing K] (a b c d e f : K) : K := a*b*d+a*b*e+a*b*f+a*c*d+a*c*e+a*c*f+a*d*f+a*e*f+b*c*d+b*c*e+b*c*f+b*d*e+b*e*f+c*d*e+c*d*f+d*e*f
def byOrder {K : Type*} [CommRing K] (o : List ℕ) (values : ℕ → K) : K :=
  ((triples.filter fun t => !starAt o t).map
    fun t => values t.1 * values t.2.1 * values t.2.2).sum

abbrev Triple := ℕ×ℕ×ℕ
def terms (o : List ℕ) := triples.filter (fun t => !starAt o t)
def expAt (t : Triple) (j : ℕ) :=
  (if j ≤ t.1 then 1 else 0)+(if j ≤ t.2.1 then 1 else 0)+(if j ≤ t.2.2 then 1 else 0)
def minimum (o : List ℕ) (j : ℕ) := ((terms o).map (fun t => expAt t j)).foldr min 3
private lemma foldmin_le {l : List ℕ} {u : ℕ} (hu : u∈l) : l.foldr min 3 ≤ u := by
  induction l with
  | nil => simp at hu
  | cons a l ih =>
    rcases List.mem_cons.mp hu with rfl|hh
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih hh)

variable {K : Type*} [CommSemiring K]
def factorMin (o : List ℕ) (x : Fin 5 → K) := ∏ j, x j ^ minimum o (j.val+1)
def fullMon (t : Triple) (x : Fin 5 → K) := ∏ j, x j ^ expAt t (j.val+1)
def reducedMon (o : List ℕ) (t : Triple) (x : Fin 5 → K) :=
  ∏ j, x j ^ (expAt t (j.val+1)-minimum o (j.val+1))
def reducedTree (o : List ℕ) (x : Fin 5 → K) := ((terms o).map fun t => reducedMon o t x).sum

theorem extract_minimum_powers (o : List ℕ) (x : Fin 5 → K) :
    ((terms o).map fun t => fullMon t x).sum = factorMin o x * reducedTree o x := by
  have key (t : Triple) (ht : t∈terms o) : fullMon t x=factorMin o x*reducedMon o t x := by
    rw [fullMon,factorMin,reducedMon,←Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    have hm : minimum o (j.val+1) ≤ expAt t (j.val+1) :=
      foldmin_le (List.mem_map.mpr ⟨t,ht,rfl⟩)
    rw [←pow_add,Nat.add_sub_of_le hm]
  unfold reducedTree
  let M := factorMin o x
  have aux (l : List Triple) (hl : ∀ t∈l, t∈terms o) :
      (l.map fun t => fullMon t x).sum=M*(l.map fun t => reducedMon o t x).sum := by
    induction l with
    | nil => simp
    | cons t l ih =>
      simp only [List.map_cons,List.sum_cons,mul_add]
      rw [key t (hl t (by simp)),ih (fun v hv => hl v (by simp [hv]))]
  exact aux _ (fun _ ht => ht)


end TetrahedronSectors
namespace TetrahedronSectors

/-- The entry in slot `i` is the original edge at rank `i` in the sector. -/
def orderList (o : Equiv.Perm (Fin 6)) := List.ofFn (fun i => (o i).val)

theorem orderList_mem (o : Equiv.Perm (Fin 6)) : orderList o ∈ (List.range 6).permutations' := by
  apply List.mem_permutations'.mpr
  exact (o.ofFn_comp_perm Fin.val).trans (show (List.ofFn (fun i : Fin 6 => i.val)).Perm (List.range 6) by decide)

private def originalLabels (o : List ℕ) (t : Triple) : List ℕ :=
  [o.getD t.1 0,o.getD t.2.1 0,o.getD t.2.2 0]
private def insertBy {α : Type*} (le : α → α → Bool) (a : α) : List α → List α
  | [] => [a]
  | b::l => if le a b then a::b::l else b::insertBy le a l
private def sortBy {α : Type*} (le : α → α → Bool) (l : List α) := l.foldr (insertBy le) []
private theorem permInsert {α : Type*} (le : α → α → Bool) (a : α) (l : List α) :
    (insertBy le a l).Perm (a::l) := by
  induction l with
  | nil => exact .refl _
  | cons b l ih =>
    rw [insertBy]
    split
    · exact .refl _
    · exact (ih.cons b).trans (.swap _ _ _)
private theorem permSort {α : Type*} (le : α → α → Bool) (l : List α) : (sortBy le l).Perm l := by
  induction l with
  | nil => exact .refl _
  | cons a l ih => exact (permInsert le a _).trans (ih.cons a)
private def sortedLabels (o : List ℕ) (t : Triple) := sortBy (fun a b => decide (a≤b)) (originalLabels o t)
private def allLabels (o : List ℕ) := (terms o).map (sortedLabels o)
private def triKey (l : List ℕ) := l.foldl (fun k i => 6*k+i) 0
private def sortTriples (l : List (List ℕ)) := sortBy (fun a b => decide (triKey a≤triKey b)) l

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem edge_covariance : ((List.range 6).permutations'.all fun o =>
    sortTriples (allLabels o) == sortTriples (allLabels (List.range 6))) = true := by decide +kernel

private def evalLabels {R : Type*} [CommRing R] (v : ℕ → R) (l : List ℕ) := (l.map v).prod

private theorem evalLabels_sorted {R : Type*} [CommRing R] (v : ℕ → R) (o : List ℕ) (t : Triple) :
    evalLabels v (sortedLabels o t) = v (o.getD t.1 0)*v (o.getD t.2.1 0)*v (o.getD t.2.2 0) := by
  have hp:=((permSort (fun a b : ℕ => decide (a≤b)) (originalLabels o t)).map v).prod_eq
  simpa [evalLabels,sortedLabels,originalLabels,mul_assoc] using hp

private theorem eval_allLabels {R : Type*} [CommRing R] (v : ℕ → R) (o : List ℕ) :
    ((allLabels o).map (evalLabels v)).sum = byOrder o (fun n => v (o.getD n 0)) := by
  simp [allLabels,byOrder,terms,List.map_map,Function.comp_def,evalLabels_sorted]

/-- The polynomial for the original labeled graph agrees with the polynomial
in sector rank variables, in any commutative ring. -/
theorem reorder_tree {R : Type*} [CommRing R] (o : Equiv.Perm (Fin 6)) (v : ℕ → R) :
    byOrder (orderList o) (fun n => v ((orderList o).getD n 0)) = treeSum (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) := by
  have hp0 := beq_iff_eq.mp (List.all_eq_true.mp edge_covariance _ (orderList_mem o))
  have hsort (l : List (List ℕ)) : (sortTriples l).Perm l := permSort ..
  have hp : (allLabels (orderList o)).Perm (allLabels (List.range 6)) := by
    apply (hsort (allLabels (orderList o))).symm.trans
    rw [hp0]
    exact hsort _
  have he := (hp.map (evalLabels v)).sum_eq
  rw [eval_allLabels,eval_allLabels] at he
  rw [he]
  simp [byOrder,triples,starAt,starMasks,treeSum,List.getD,List.range_succ]
  ring

private lemma tripleBound (t : Triple) (ht : t∈triples) : t.1<6 ∧ t.2.1<6 ∧ t.2.2<6 := by
  have h : (triples.all fun u => decide (u.1<6 ∧ u.2.1<6 ∧ u.2.2<6))=true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp h t ht)

private def rankProd {R : Type*} [CommSemiring R] (v : Fin 5→R) (k : ℕ) :=
  ∏ i : Fin 5, v i^(if i.val+1≤k then 1 else 0 : ℕ)

private lemma tripleOfCumulatives {R : Type*} [CommSemiring R] (v : Fin 5→R) (t : Triple) :
    rankProd v t.1*rankProd v t.2.1*rankProd v t.2.2=fullMon t v := by
  unfold rankProd fullMon
  rw [←Finset.prod_mul_distrib,←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  simp [expAt,pow_add]

theorem tree_at_ratios {R : Type*} [CommRing R] (o : Equiv.Perm (Fin 6)) (v : Fin 5→R) :
    let b (j : Fin 6) := rankProd v (o.symm j).val
    treeSum (b 0) (b 1) (b 2) (b 3) (b 4) (b 5)=factorMin (orderList o) v*reducedTree (orderList o) v := by
  let v' (j : ℕ) := rankProd v (o.symm (Fin.ofNat 6 j)).val
  have hh (n : ℕ) (hn : n<6) : v' ((orderList o).getD n 0)=rankProd v n := by
    have hl : n<(orderList o).length := by simpa [orderList] using hn
    rw [List.getD_eq_getElem _ _ hl]
    have hslot : (orderList o)[n] = (o ⟨n,hn⟩).val := List.getElem_ofFn ..
    rw [hslot]
    simp [v']
  change treeSum (v' 0) (v' 1) (v' 2) (v' 3) (v' 4) (v' 5)=_
  rw [←reorder_tree o v',←extract_minimum_powers]
  unfold byOrder
  congr 1
  apply List.map_congr_left
  intro t ht
  have hb:=tripleBound t (List.mem_filter.mp ht).1
  change v' ((orderList o).getD t.1 0)*v' ((orderList o).getD t.2.1 0)*v' ((orderList o).getD t.2.2 0)=_
  rw [hh _ hb.1,hh _ hb.2.1,hh _ hb.2.2,tripleOfCumulatives]
end TetrahedronSectors




namespace TetrahedronCube
open Matrix MeasureTheory Real Set
open scoped ENNReal
abbrev V := Fin 5 → ℝ
def unitCube : Set V := univ.pi (fun _ => Ioo (0:ℝ) 1)
private def sqMap (l : V) : V := fun i => (l i)^2
private noncomputable def jac (l : V) : V →L[ℝ] V :=
  LinearMap.toContinuousLinearMap (Matrix.diagonal (fun i => 2*l i)).toLin'
private lemma deriv (x : V) : HasFDerivAt (𝕜:=ℝ) sqMap (jac x) x := by
  apply hasFDerivAt_pi'.mpr
  intro i
  have hc := (hasFDerivAt_apply (𝕜:=ℝ) i x).pow 2
  apply hc.congr_fderiv
  ext u
  simp [jac,Matrix.toLin'_apply,Matrix.mulVec_diagonal,two_mul]
private lemma det (x : V) : (jac x).det=∏ i, 2*x i := by
  simp [jac,LinearMap.det_toContinuousLinearMap,LinearMap.det_toLin',Matrix.det_diagonal]
private lemma cubeMeas : MeasurableSet unitCube :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ioo
private lemma image_eq : sqMap '' unitCube = unitCube := by
  ext x
  constructor
  · rintro ⟨v,hv,rfl⟩ i _
    obtain ⟨ha,hb⟩ := hv i (mem_univ i)
    exact ⟨sq_pos_of_pos ha,by change (v i)^2<1; nlinarith [mul_pos ha (sub_pos.mpr hb)]⟩
  · intro hx
    refine ⟨fun i=>Real.sqrt (x i),?_,funext (fun i=> Real.sq_sqrt (hx i (mem_univ i)).1.le)⟩
    intro i _
    obtain ⟨ha,hb⟩ := hx i (mem_univ i)
    exact ⟨Real.sqrt_pos.mpr ha,by nlinarith [Real.sq_sqrt ha.le,Real.sqrt_nonneg (x i)]⟩
private lemma inj : InjOn sqMap unitCube := by
  intro l hl k hk h
  funext i
  have he := congrFun h i
  change (l i)^2=(k i)^2 at he
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp he).resolve_right (fun hn =>
    (hl i (mem_univ i)).1.not_ge (hn ▸ neg_nonpos.mpr (hk i (mem_univ i)).1.le))

theorem square_cube (g : V→ℝ≥0∞) : (∫⁻ y in unitCube,g y) =
    ∫⁻ x in unitCube,ENNReal.ofReal (∏ i,2*x i)*g (fun i=>x i^2) := by
  have h:=lintegral_image_eq_lintegral_abs_det_fderiv_mul volume cubeMeas
    (fun x _=>(deriv x).hasFDerivWithinAt) inj g
  rw [image_eq] at h
  rw [h]
  apply setLIntegral_congr_fun cubeMeas
  intro x hx
  dsimp only
  rw [det,abs_of_nonneg (Finset.prod_nonneg (fun i _ => mul_nonneg (by norm_num) (hx i (mem_univ i)).1.le))]
  rfl
end TetrahedronCube

namespace TetrahedronSectorChange
open MeasureTheory Set TetrahedronSectors TetrahedronTransform TetrahedronGeometry
open scoped ENNReal

private def sqv (w : Ratios) : Ratios := fun j => w j^2
private def halfD (o : Equiv.Perm (Fin 6)) := minimum (orderList o) 3
private def middleD (o : Equiv.Perm (Fin 6)) := if halfD o=1 then 3 else 7
private def normalizedE (y : Ratios) := 1+y 0+y 0*y 1+y 0*y 1*y 2+
  y 0*y 1*y 2*y 3+y 0*y 1*y 2*y 3*y 4
private lemma minima (o : Equiv.Perm (Fin 6)) :
    minimum (orderList o) 1=2 ∧ minimum (orderList o) 2=1 ∧
    (halfD o=0 ∨ halfD o=1) ∧ minimum (orderList o) 4=0 ∧ minimum (orderList o) 5=0 := by
  have h : ((List.range 6).permutations'.all fun r=>decide (minimum r 1=2 ∧ minimum r 2=1 ∧
    (minimum r 3=0 ∨ minimum r 3=1) ∧ minimum r 4=0 ∧ minimum r 5=0))=true := by
    set_option maxRecDepth 100000 in set_option maxHeartbeats 20000000 in decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h _ (orderList_mem o))

private def cum5 (y : Ratios) : V :=
  ![1,y 0,y 0*y 1,y 0*y 1*y 2,y 0*y 1*y 2*y 3,y 0*y 1*y 2*y 3*y 4]
private lemma profile_eq (y : Ratios) : profile y=cum5 y := by
  funext i
  have d (j : Fin 5) : (Fin.cons (1:ℝ) y : V) j.succ=y j := by simp
  have h1 : (Fin.cons (1:ℝ) y : V) 1=y 0 := d 0
  have h2 : (Fin.cons (1:ℝ) y : V) 2=y 1 := d 1
  have h3 : (Fin.cons (1:ℝ) y : V) 3=y 2 := d 2
  have h4 : (Fin.cons (1:ℝ) y : V) 4=y 3 := d 3
  have h5 : (Fin.cons (1:ℝ) y : V) 5=y 4 := d 4
  fin_cases i <;> simp [profile,cum,cum5,h1,h2,h3,h4,h5]

private lemma edge_sum_eq (o : Equiv.Perm (Fin 6)) (y : Ratios) : sumProfile o y=normalizedE y := by
  have h:=Equiv.sum_comp o.symm (profile y)
  change (∑ i,profile y (o.symm i))=_
  rw [h,profile_eq]
  simp [normalizedE,cum5,Fin.sum_univ_succ]
  ring

private lemma eq_tree (o : Equiv.Perm (Fin 6)) (y : Ratios) :
    symanzik (permuted o.symm (profile y))=factorMin (orderList o) y*reducedTree (orderList o) y := by
  have bc (i : Fin 6) : rankProd y i.val=cum5 y i := by
    fin_cases i <;> norm_num [rankProd,cum5,Fin.prod_univ_succ,mul_assoc]
    all_goals exact Or.inl (Or.inl (Or.inl rfl))
  have h:=tree_at_ratios o y
  rw [profile_eq]
  simpa only [bc,permuted,symanzik,treeSum] using h

private lemma root_product (o : Equiv.Perm (Fin 6)) (w : Ratios) (hw : w∈openCube) :
    (∏ i,Real.sqrt (permuted o.symm (profile (sqv w)) i))=w 0^5*w 1^4*w 2^3*w 3^2*w 4 := by
  change (∏ i,(fun k=>Real.sqrt (profile (sqv w) k)) (o.symm i))=_
  exact (Equiv.prod_comp o.symm (fun k=>Real.sqrt (profile (sqv w) k))).trans (by
    rw [profile_eq]
    have h (i : Fin 5) : 0≤w i := (hw i (mem_univ i)).1.le
    simp [Fin.prod_univ_succ,cum5,sqv,Real.sqrt_mul,Real.sqrt_sq,h]
    ring)

private noncomputable def ruleDensity (o : Equiv.Perm (Fin 6)) (w : Ratios) :=
  2^5*w 0^6*w 1^7*w 2^(middleD o+1)*w 3^5*w 4^2 /
    ((reducedTree (orderList o) (sqv w))^2*normalizedE (sqv w)^3)

private lemma weight_simplify (o : Equiv.Perm (Fin 6)) (w : Ratios) (hw : w∈openCube) :
    (∏ j,2*w j)*(2/(sumProfile o (sqv w))^3)*coefProfile o (sqv w)=2*ruleDensity o w := by
  have h0:0<w 0 := (hw 0 (mem_univ 0)).1
  have h1:0<w 1 := (hw 1 (mem_univ 1)).1
  have h2:0<w 2 := (hw 2 (mem_univ 2)).1
  obtain ⟨hm1,hm2,hm3,hm4,hm5⟩:=minima o
  rw [edge_sum_eq,coefProfile,root_product _ _ hw,eq_tree]
  have hf : factorMin (orderList o) (sqv w)=(w 0)^4*(w 1)^2*(w 2^2)^(halfD o) := by
    simp [factorMin,Fin.prod_univ_succ,sqv,hm1,hm2,hm4,hm5,halfD]
    ring
  rw [hf]
  simp only [ruleDensity,ratioJac,sqv,Fin.prod_univ_succ]
  rcases hm3 with h|h <;> simp [middleD,h,div_eq_mul_inv,mul_inv_rev] <;> field_simp

theorem geometric_normalized_sectors : markedExpMass=ENNReal.ofReal (4/Real.pi)*
    ∑ o : Equiv.Perm (Fin 6), ∫⁻ w in openCube, ENNReal.ofReal (2*ruleDensity o w) := by
  rw [geometric_sector_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro o _
  rw [show openCube=TetrahedronCube.unitCube from rfl,TetrahedronCube.square_cube]
  apply setLIntegral_congr_fun (MeasurableSet.univ_pi fun _=> measurableSet_Ioo)
  intro w hw
  have hj : 0≤∏ j,2*w j := Finset.prod_nonneg (fun j _=> mul_nonneg (by norm_num) (hw j (mem_univ j)).1.le)
  have hE : 0<sumProfile o (sqv w) := by
    rw [edge_sum_eq]
    unfold normalizedE sqv
    positivity
  change ENNReal.ofReal (∏ j,2*w j)*(ENNReal.ofReal (2/(sumProfile o (sqv w))^3)*ENNReal.ofReal (coefProfile o (sqv w)))=_
  rw [←mul_assoc,←ENNReal.ofReal_mul hj,←ENNReal.ofReal_mul (mul_nonneg hj (div_nonneg (by norm_num) (pow_nonneg hE.le _)))]
  exact congrArg ENNReal.ofReal (weight_simplify _ _ hw)
end TetrahedronSectorChange

namespace TetrahedronSectors
def signature (o : List ℕ) : ℕ :=
  ((triples.zipIdx).map fun (t,i) => if starAt o t then 2^i else 0).sum
def representatives : List (ℕ × List ℕ) := [
  (278657, [0, 1, 2, 3, 4, 5]),
  (270593, [0, 1, 2, 3, 5, 4]),
  (163969, [0, 1, 2, 4, 3, 5]),
  (98561, [0, 1, 2, 4, 5, 3]),
  (139777, [0, 1, 2, 5, 3, 4]),
  (82433, [0, 1, 2, 5, 4, 3]),
  (528418, [0, 1, 3, 2, 4, 5]),
  (526402, [0, 1, 3, 2, 5, 4]),
  (528404, [0, 1, 3, 4, 2, 5]),
  (526360, [0, 1, 3, 4, 5, 2]),
  (525380, [0, 1, 3, 5, 2, 4]),
  (525352, [0, 1, 3, 5, 4, 2]),
  (163874, [0, 1, 4, 2, 3, 5]),
  (98370, [0, 1, 4, 2, 5, 3]),
  (278548, [0, 1, 4, 3, 2, 5]),
  (270360, [0, 1, 4, 3, 5, 2]),
  (81988, [0, 1, 4, 5, 2, 3]),
  (139304, [0, 1, 4, 5, 3, 2]),
  (133634, [0, 1, 5, 2, 3, 4]),
  (70146, [0, 1, 5, 2, 4, 3]),
  (263428, [0, 1, 5, 3, 2, 4]),
  (263304, [0, 1, 5, 3, 4, 2]),
  (69892, [0, 1, 5, 4, 2, 3]),
  (133256, [0, 1, 5, 4, 3, 2]),
  (18960, [0, 5, 1, 2, 3, 4]),
  (12816, [0, 5, 1, 2, 4, 3]),
  (34080, [0, 5, 1, 3, 2, 4]),
  (33984, [0, 5, 1, 3, 4, 2]),
  (12576, [0, 5, 1, 4, 2, 3]),
  (18624, [0, 5, 1, 4, 3, 2])]
def histogram (xs : List ℕ) (k : ℕ) := xs.count k

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem all_six_edge_orders :
    let keys := representatives.map Prod.fst
    let orders := (List.range 6).permutations'
    let codes := orders.map signature
    orders.length=720 ∧ keys.length=30 ∧ keys.Nodup ∧
    (representatives.all fun kv => signature kv.2==kv.1)=true ∧
    (keys.all fun k => histogram codes k==24)=true ∧
    (codes.all fun k => keys.contains k)=true := by decide +kernel

end TetrahedronSectors
namespace TetrahedronSectors
abbrev orderDeck := (List.range 6).permutations'
private def posOf (o : Equiv.Perm (Fin 6)) : Fin orderDeck.length :=
  ⟨orderDeck.idxOf (orderList o),List.idxOf_lt_length_of_mem (orderList_mem o)⟩
private theorem indexed (o : Equiv.Perm (Fin 6)) : orderDeck[(posOf o).val]=orderList o :=
  List.getElem_idxOf ..
private theorem posBijective : Function.Bijective posOf := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · intro u v huv
    have h:=congrArg (fun i : Fin orderDeck.length=>orderDeck[i.val]) huv
    rw [indexed,indexed] at h
    have he:=List.ofFn_injective h
    ext i
    exact congrFun he i
  · rw [Fintype.card_perm,Fintype.card_fin,Fintype.card_fin,show orderDeck.length=720 from all_six_edge_orders.1]
    decide

/-- Summing a function of the ordered edge labels over all permutations is
exactly summing over the order list used by the finite-sector certificate. -/
theorem sum_over_deck {K : Type*} [AddCommMonoid K] (f : List ℕ→K) :
    (∑ o : Equiv.Perm (Fin 6),f (orderList o))=(orderDeck.map f).sum := by
  let e:=Equiv.ofBijective posOf posBijective
  have h:=Equiv.sum_comp e (fun i=> f orderDeck[i.val])
  change (∑ o,f orderDeck[(posOf o).val])=_ at h
  simp only [indexed] at h
  rw [h,←Fin.sum_ofFn,List.ofFn_getElem_eq_map]

private lemma weightedCounts (n : ℕ) (keys : List ℕ) (h : keys.Nodup) (k : ℕ) :
    (keys.flatMap (fun j=> List.replicate n j)).count k=if k∈keys then n else 0 := by
  induction keys with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha,hl⟩:=List.nodup_cons.mp h
    simp only [List.flatMap_cons,List.count_append,ih hl]
    by_cases hak : k=a
    · subst k; simp [ha]
    · simp [List.count_replicate,hak,Ne.symm hak]

theorem grouped_sum_by_signature {K : Type*} [AddCommMonoid K] (f : ℕ→K) :
    (∑ o : Equiv.Perm (Fin 6),f (signature (orderList o)))=
      24 • (representatives.map (fun r=>f r.1)).sum := by
  let keys:= representatives.map Prod.fst
  let codes:= orderDeck.map signature
  obtain ⟨_,_,hnd,_,hc,hm⟩:=all_six_edge_orders
  have eqp : codes.Perm (keys.flatMap (fun k=>List.replicate 24 k)) := by
    apply List.perm_iff_count.mpr
    intro k
    rw [weightedCounts _ _ hnd]
    by_cases hk : k∈keys
    · rw [if_pos hk]; exact beq_iff_eq.mp (List.all_eq_true.mp hc _ hk)
    · rw [if_neg hk]; apply List.count_eq_zero.mpr
      intro hkc; exact hk (List.contains_iff_mem.mp (List.all_eq_true.mp hm _ hkc))
  have hlist (l : List ℕ) : ((l.flatMap (fun k=>List.replicate 24 k)).map f).sum=24 • (l.map f).sum := by
    induction l with
    | nil=>simp
    | cons a l ih=> simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_replicate,List.sum_replicate,
        List.map_cons,List.sum_cons,ih,nsmul_add]
  calc
    _ =(orderDeck.map (fun o=>f (signature o))).sum := sum_over_deck _
    _ =(codes.map f).sum := by simp [codes,List.map_map,Function.comp_def]
    _ =24 • (keys.map f).sum := (eqp.map f).sum_eq.trans (hlist _)
    _ =_ := by simp [keys,List.map_map,Function.comp_def]
end TetrahedronSectors

namespace TetrahedronSectors
private def representativeFor (k : ℕ) := ((representatives.find? fun kv => kv.1==k).map Prod.snd).getD []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem representativeCode :
    (orderDeck.all fun o => terms o==terms (representativeFor (signature o)))=true ∧
    (representatives.all fun kv=>representativeFor kv.1==kv.2)=true := by decide +kernel
end TetrahedronSectors

namespace TetrahedronSectorChange
open MeasureTheory Set TetrahedronSectors TetrahedronTransform TetrahedronGeometry
open scoped ENNReal
def middleWeight (o : List ℕ) := if minimum o 3=1 then 3 else 7
noncomputable def normalizedDensity (o : List ℕ) (w : Ratios) :=
  2^5*w 0^6*w 1^7*w 2^(middleWeight o+1)*w 3^5*w 4^2 /
    ((reducedTree o (sqv w))^2*normalizedE (sqv w)^3)
private lemma density_congr {o p : List ℕ} (ht : terms o=terms p) (w : Ratios) :
    normalizedDensity o w=normalizedDensity p w := by
  simp [normalizedDensity,middleWeight,minimum,reducedTree,reducedMon,ht]
  rfl
noncomputable def sectorMass (o : List ℕ) : ℝ≥0∞ := ∫⁻ w in openCube,ENNReal.ofReal (2*normalizedDensity o w)
private lemma codeMass (o : Equiv.Perm (Fin 6)) :
    sectorMass (orderList o)=sectorMass (representativeFor (signature (orderList o))) := by
  have h:=beq_iff_eq.mp (List.all_eq_true.mp representativeCode.1 _ (orderList_mem o))
  unfold sectorMass
  simp only [density_congr h]
theorem geometric_thirty_sectors : markedExpMass=ENNReal.ofReal (4/Real.pi)*
    (24 • (representatives.map (fun r=>sectorMass r.2)).sum) := by
  rw [geometric_normalized_sectors]
  congr 1
  change (∑ o,sectorMass (orderList o))=_
  simp_rw [codeMass]
  rw [grouped_sum_by_signature (fun k=>sectorMass (representativeFor k))]
  apply congrArg (fun l : List ℝ≥0∞=>24 • l.sum)
  apply List.map_congr_left
  intro r hr
  rw [beq_iff_eq.mp (List.all_eq_true.mp representativeCode.2 _ hr)]
end TetrahedronSectorChange




/-!
# Rational moment certificate for the fixed-perimeter tetrahedron problem

Hrishikesh Huilgolkar. East, Hendriksen and Park's Conjectures 4.1 and
4.2 specify the denominator 229024. Jandhyala derived the marked
broken-stick integral and published earlier numerical estimates. The
quadrature below uses weights and nodes that are exact rationals.

https://arxiv.org/pdf/2112.00899#page=12
https://vamshij.com/research/broken-stick-feynman/
-/

namespace TetrahedronQuadrature

open MeasureTheory

def denominator : ℕ := 2^48
abbrev Node := ℕ × ℕ

def rows : ℕ → List Node
  | 1 => [(0, 591910442177), (20394096570140, 7855732659897), (57402238269128, 19843659957574), (106173460405681, 32194695440651), (159727371755434, 40219393836633), (210393241795673, 40386963967884), (250914255771584, 31485225131399), (275496052482938, 15072403037690)]
  | 3 => [(0, 24594616727), (29605908763559, 1165121068553), (69789134001009, 5606529172950), (118541430057031, 13952769915533), (169723893314622, 23511120660709), (216827465021338, 29059360029358), (253852444886425, 25928167418163), (276089175547445, 13342327802401)]
  | 4 => [(0, 6515624477), (34178698260147, 532930815344), (75537593111667, 3301379741993), (124092876736322, 9776184559759), (174121554495899, 18653473947250), (219621850368059, 25162214501732), (255118373189927, 23774985742502), (276343663823029, 12617307303960)]
  | 5 => [(0, 1951953724), (38693724659093, 265272014165), (81010426867206, 2049146928710), (129278727216050, 7079281029963), (178181713320017, 15097321446231), (222182290840120, 22034489597406), (256272846629132, 21927352541193), (276575172653133, 11966606406070)]
  | 6 => [(0, 646177649), (43133630436800, 141569538342), (86223250798292, 1329616390719), (134134111579147, 5272836510069), (181942413872753, 12431368128761), (224537286687276, 19486141342650), (257330025219818, 20327163667485), (276786681779272, 11379402422120)]
  | 7 => [(0, 232463312), (47486230374351, 80097851857), (91191209378141, 896032841361), (138689728459428, 4024036934828), (185436076729812, 10390913903377), (226710840322977, 17382029708496), (258301758172782, 18929781415529), (276980676844008, 10846869705962)]
  | _ => []

def exponents : List ℕ := [1,3,4,5,6,7]

/-- The rule for weight x^(d/2), applied to the k-th power of 1-x. -/
def nodeMoment (k : ℕ) (item : Node) : ℚ :=
  ((item.2:ℚ)/denominator) * (1-(item.1:ℚ)/denominator)^k
def ruleMoment (d k : ℕ) : ℚ := ((rows d).map (nodeMoment k)).sum

/-- Exact beta moments after the change of variable x = y². -/
def moment (d : ℕ) : ℕ → ℚ
  | 0 => 2/(d+2:ℚ)
  | k+1 => moment d k*(2*(k+1))/(d+2+2*(k+1))

private lemma moment_nonneg (d k : ℕ) : 0 ≤ moment d k := by
  induction k with
  | zero => simp only [moment]; positivity
  | succ k ih => simp only [moment]; positivity

private lemma moment_decreases (d : ℕ) : Antitone (moment d) := by
  apply antitone_nat_of_succ_le
  intro k
  rw [moment,div_le_iff₀ (by positivity)]
  nlinarith only [mul_nonneg (moment_nonneg d k) (show 0 ≤ (d:ℚ)+2 by positivity)]

private def valid (d : ℕ) : Bool :=
  ((List.range 56).all fun k => decide (moment d k ≤ ruleMoment d k)) &&
  ((rows d).all fun x => decide (x.1 ≤ denominator)) &&
  (((rows d).getD 0 (0,0)).1 == 0) &&
  decide (moment d 55 ≤ ((rows d).getD 0 (0,0)).2 / (denominator:ℚ))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem valid_rules : exponents.all valid = true := by decide +kernel

theorem moment_bound (d k : ℕ) (hd : d ∈ exponents) : moment d k ≤ ruleMoment d k := by
  have h := List.all_eq_true.mp valid_rules d hd
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  by_cases hk : k < 56
  · exact of_decide_eq_true (List.all_eq_true.mp h.1.1.1 k (List.mem_range.mpr hk))
  · have hm := moment_decreases d (show 55 ≤ k by omega)
    apply le_trans (le_trans hm h.2)
    have members := h.1.1.2
    have hz := h.1.2
    cases he : rows d with
    | nil =>
      simp [ruleMoment,he]
    | cons a tail =>
      rw [he] at members hz
      rw [ruleMoment,he]
      simp only [List.getD_cons_zero] at hz ⊢
      change (a.2:ℚ)/denominator ≤ nodeMoment k a+(tail.map (nodeMoment k)).sum
      have hn : 0 ≤ (tail.map (nodeMoment k)).sum := by
        apply List.sum_nonneg
        intro x hx
        obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
        have hv' : v.1 ≤ denominator := of_decide_eq_true (List.all_eq_true.mp members v (by simp [hv]))
        have hr : (v.1:ℚ)/denominator ≤ 1 := (div_le_one (by norm_num [denominator])).mpr (by exact_mod_cast hv')
        unfold nodeMoment
        exact mul_nonneg (by positivity) (pow_nonneg (sub_nonneg.mpr hr) _)
      simpa [nodeMoment,hz] using le_add_of_nonneg_right (a:=(a.2:ℚ)/denominator) hn

def density (d k : ℕ) (x : ℝ) := 2*x^(d+1)*(1-x^2)^k

/-- The numerical moment bound applies to the genuine weighted integral. -/
theorem moment_integral (d k : ℕ) : ∫ x in (0:ℝ)..1, density d k x = (moment d k : ℝ) := by
  induction k with
  | zero =>
    simp only [density,pow_zero,mul_one,intervalIntegral.integral_const_mul,integral_pow,moment]
    norm_num
    ring
  | succ k ih =>
    let A : ℝ := d+2+2*(k+1)
    let B : ℝ := 2*(k+1)
    let F (x : ℝ) := 2*x^(d+2)*(1-x^2)^(k+1)
    have hdv (x : ℝ) : HasDerivAt F (A*density d (k+1) x-B*density d k x) x := by
      dsimp [F,A,B,density]
      convert! (((hasDerivAt_pow (d+2) x).const_mul (2:ℝ)).mul
        (((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_pow 2 x)).pow (k+1))) using 1
      push_cast
      simp only [Pi.pow_apply,Pi.sub_apply,pow_succ]
      ring
    have hint (i : ℕ) : IntervalIntegrable (density d i) volume 0 1 := by
      apply Continuous.intervalIntegrable; unfold density; fun_prop
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hdv x)
      (((hint (k+1)).const_mul _).sub ((hint k).const_mul _))
    rw [intervalIntegral.integral_sub ((hint (k+1)).const_mul _) ((hint k).const_mul _),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,ih] at h
    simp [F] at h
    simp only [moment,Rat.cast_div,Rat.cast_mul,Rat.cast_add,Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_one]
    apply (eq_div_iff (by positivity)).mpr
    dsimp [A,B] at h
    linarith

open Finset

noncomputable def nodeEval (R : List Node) (f : ℝ → ℝ) : ℝ :=
  (R.map fun x => ((x.2:ℝ)/denominator)*f ((x.1:ℝ)/denominator)).sum
def powerPoly (c : ℕ → ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ range m, c j*(1-x)^j

private lemma node_eval_mono {R : List Node} {f g : ℝ → ℝ}
    (h : ∀ u ∈ R, f ((u.1:ℝ)/denominator) ≤ g ((u.1:ℝ)/denominator)) :
    nodeEval R f ≤ nodeEval R g := by
  induction R with
  | nil => rfl
  | cons a tail ih =>
    simp only [nodeEval,List.map_cons,List.sum_cons]
    exact add_le_add (mul_le_mul_of_nonneg_left (h a (by simp)) (by positivity))
      (ih (fun u hu => h u (by simp [hu])))

private lemma node_power (d j : ℕ) :
    nodeEval (rows d) (fun x => (1-x)^j) = (ruleMoment d j:ℝ) := by
  unfold nodeEval ruleMoment
  induction rows d with
  | nil => simp
  | cons a l ih => simp [nodeMoment,ih]

private lemma distrib_rule (d : ℕ) (c : ℕ → ℝ) (m : ℕ) :
    nodeEval (rows d) (powerPoly c m) = ∑ j ∈ range m, c j*(ruleMoment d j:ℝ) := by
  have hu (R : List Node) : nodeEval R (powerPoly c m) =
      ∑ j ∈ range m, c j*nodeEval R (fun x => (1-x)^j) := by
    induction R with
    | nil => simp [nodeEval]
    | cons a l ih =>
      change (a.2:ℝ)/denominator*powerPoly c m ((a.1:ℝ)/denominator) +
        nodeEval l (powerPoly c m) = _
      rw [ih]
      simp only [nodeEval,List.map_cons,List.sum_cons,mul_add,Finset.sum_add_distrib,powerPoly,
        Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      ring
  simpa only [node_power] using hu (rows d)

theorem polynomial_upper (d m : ℕ) (hd : d ∈ exponents) (c : ℕ → ℝ)
    (hc : ∀ j, 0 ≤ c j) :
    (∫ y in (0:ℝ)..1, 2*y^(d+1)*powerPoly c m (y^2)) ≤ nodeEval (rows d) (powerPoly c m) := by
  have he (y : ℝ) : 2*y^(d+1)*powerPoly c m (y^2) =
      ∑ j ∈ range m, c j*density d j y := by
    rw [powerPoly,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    unfold density
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_finsetSum (fun j _ => by
    apply Continuous.intervalIntegrable; unfold density; fun_prop),distrib_rule]
  apply Finset.sum_le_sum
  intro j _
  rw [intervalIntegral.integral_const_mul,moment_integral]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast moment_bound d j hd) (hc j)

/-- An exact cubature upper rule for uniform limits from below of
nonnegative linear combinations of the powers of 1-x. -/
theorem upper_of_approximants (d : ℕ) (hd : d ∈ exponents) (f : ℝ → ℝ)
    (hc : ContinuousOn f (Set.Icc 0 1))
    (approx : ∀ ε : ℝ, 0 < ε → ∃ m c, (∀ j, 0 ≤ c j) ∧ ∀ x ∈ Set.Icc (0:ℝ) 1,
      powerPoly c m x ≤ f x ∧ f x ≤ powerPoly c m x+ε) :
    (∫ y in (0:ℝ)..1, 2*y^(d+1)*f (y^2)) ≤ nodeEval (rows d) f := by
  have h := List.all_eq_true.mp valid_rules d hd
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  have hnode (u : Node) (hu : u ∈ rows d) : (u.1:ℝ)/denominator ∈ Set.Icc (0:ℝ) 1 := by
    have ha : u.1 ≤ denominator := of_decide_eq_true (List.all_eq_true.mp h.1.1.2 u hu)
    exact ⟨by positivity,(div_le_one (by norm_num [denominator])).mpr (by exact_mod_cast ha)⟩
  have hy (y : ℝ) (hy : y ∈ Set.Icc (0:ℝ) 1) : y^2 ∈ Set.Icc (0:ℝ) 1 :=
    ⟨sq_nonneg _,by nlinarith only [mul_nonneg (sub_nonneg.mpr hy.2) (add_nonneg hy.1 zero_le_one)]⟩
  have hi : IntervalIntegrable (fun y : ℝ => 2*y^(d+1)*f (y^2)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le zero_le_one]
    exact (by fun_prop : ContinuousOn (fun y : ℝ => 2*y^(d+1)) _).mul (hc.comp (by fun_prop) hy)
  by_contra! ht
  set ε := ((∫ y in (0:ℝ)..1, 2*y^(d+1)*f (y^2))-nodeEval (rows d) f)/4 with hε
  obtain ⟨m,c,hn,ha⟩ := approx ε (by rw [hε]; linarith)
  have hpoly := polynomial_upper d m hd c hn
  have hr := node_eval_mono (fun u hu => (ha _ (hnode u hu)).1)
  have hp : IntervalIntegrable (fun y : ℝ => 2*y^(d+1)*powerPoly c m (y^2)) volume 0 1 := by
    apply Continuous.intervalIntegrable; unfold powerPoly; fun_prop
  have hdif : (∫ y in (0:ℝ)..1, 2*y^(d+1)*f (y^2)) ≤
      ∫ y in (0:ℝ)..1, (2*y^(d+1)*powerPoly c m (y^2)+2*ε) := by
    apply intervalIntegral.integral_mono_on zero_le_one hi (hp.add (intervalIntegrable_const))
    intro y hyy
    have hh := (ha _ (hy y hyy)).2
    have hpow := pow_le_one₀ hyy.1 hyy.2 (n:=d+1)
    have hpos : 0 ≤ ε := by rw [hε]; linarith
    nlinarith only [mul_nonneg (sub_nonneg.mpr hh) (pow_nonneg hyy.1 (d+1)),
      mul_nonneg (sub_nonneg.mpr hpow) hpos]
  rw [intervalIntegral.integral_add hp intervalIntegrable_const,intervalIntegral.integral_const] at hdif
  simp only [sub_zero,one_smul] at hdif
  linarith

open Polynomial Filter
open scoped Topology

private def PolyPos (p : ℝ[X]) := ∀ k, 0 ≤ p.coeff k
private structure PositiveApprox (f : ℝ → ℝ) : Prop where
  bounded : ∃ K : ℝ, 0<K ∧ ∀ x ∈ Set.Icc (0:ℝ) 1, 0 ≤ f x ∧ f x ≤ K
  approach (ε : ℝ) (hε : 0<ε) : ∃ p : ℝ[X], PolyPos p ∧ ∀ x ∈ Set.Icc (0:ℝ) 1,
    0 ≤ p.eval (1-x) ∧ p.eval (1-x) ≤ f x ∧ f x ≤ p.eval (1-x)+ε

private lemma approx_one : PositiveApprox (fun _ => 1) := by
  refine ⟨⟨1,zero_lt_one,fun _ _ => ⟨zero_le_one,le_rfl⟩⟩,?_⟩
  intro ε hε
  exact ⟨1,fun k => by rw [coeff_one]; split <;> norm_num,fun x hx => by simp [hε.le]⟩

private lemma approx_mul {f g : ℝ → ℝ} (hf : PositiveApprox f) (hg : PositiveApprox g) :
    PositiveApprox (fun x => f x*g x) := by
  obtain ⟨K,hK,hfK⟩ := hf.bounded
  obtain ⟨L,hL,hgL⟩ := hg.bounded
  refine ⟨⟨K*L,mul_pos hK hL,fun x hx => ⟨mul_nonneg (hfK x hx).1 (hgL x hx).1,
    mul_le_mul (hfK x hx).2 (hgL x hx).2 (hgL x hx).1 hK.le⟩⟩,?_⟩
  intro ε he
  let η := ε/(K+L)
  have hη : 0<η := div_pos he (by positivity)
  have hid : η*(K+L)=ε := by dsimp [η]; field_simp
  obtain ⟨p,hp,ha⟩ := hf.approach η hη
  obtain ⟨q,hq,hb⟩ := hg.approach η hη
  refine ⟨p*q,fun k => ?_,?_⟩
  · rw [coeff_mul]
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (hp _) (hq _))
  · intro x hx
    obtain ⟨pp,pa,pb⟩ := ha x hx
    obtain ⟨qp,qa,qb⟩ := hb x hx
    rw [eval_mul]
    refine ⟨mul_nonneg pp qp,mul_le_mul pa qa qp (hfK x hx).1,?_⟩
    have l := mul_le_mul (sub_le_iff_le_add'.mpr pb) (hgL x hx).2 (hgL x hx).1 hη.le
    have r := mul_le_mul (sub_le_iff_le_add'.mpr qb) (pa.trans (hfK x hx).2) pp hη.le
    nlinarith only [l,r,hid]

private lemma approx_reciprocal (a b : ℝ) (ha : 0<a) (hb : 0≤b) :
    PositiveApprox (fun x => 1/(a+b*x)) := by
  have hK (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
      0 < a+b*x ∧ 1/(a+b*x) ≤ 1/a :=
    ⟨by positivity [hx.1],one_div_le_one_div_of_le ha (le_add_of_nonneg_right (mul_nonneg hb hx.1))⟩
  refine ⟨⟨1/a,by positivity,fun x hx => ⟨(one_div_pos.mpr (hK x hx).1).le,(hK x hx).2⟩⟩,?_⟩
  intro ε he
  let t := b/(a+b)
  have ht : 0≤t := div_nonneg hb (by positivity)
  have ht' : t<1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one ht ht'
  obtain ⟨m,hm⟩ := (hlim.eventually_lt_const (mul_pos he ha)).exists
  let p : ℝ[X] := ∑ j ∈ range m, monomial j (t^j/(a+b))
  refine ⟨p,?_,?_⟩
  · intro k
    simp only [p,finsetSum_coeff,coeff_monomial]
    apply Finset.sum_nonneg
    intro i _
    split <;> positivity
  · intro x hx
    let y := t*(1-x)
    have hy : 0≤y := mul_nonneg ht (sub_nonneg.mpr hx.2)
    have hyt : y ≤ t := by dsimp [y]; nlinarith only [mul_nonneg ht hx.1]
    have hyl : y<1 := hyt.trans_lt ht'
    have hp : p.eval (1-x)=(∑ j ∈ range m, y^j)/(a+b) := by
      simp only [p,eval_finsetSum,eval_monomial,Finset.sum_div,y,mul_pow]
      apply Finset.sum_congr rfl
      intro j _
      ring
    have htId : t*(a+b)=b := by dsimp [t]; field_simp
    have hyId : (1-y)*(a+b)=a+b*x := by dsimp [y]; linear_combination (x-1)*htId
    have hdiff : 1/(a+b*x)-p.eval (1-x)=y^m/(a+b*x) := by
      rw [hp,geom_sum_eq (ne_of_lt hyl)]
      field_simp [(hK x hx).1.ne',sub_ne_zero.mpr (ne_of_lt hyl),show a+b≠0 by positivity]
      nlinarith only [hyId,congrArg (fun z => z*y^m) hyId]
    have hxa := (hK x hx).1
    have h0 : 0 ≤ p.eval (1-x) := by rw [hp]; positivity
    refine ⟨h0,sub_nonneg.mp (hdiff.symm ▸ div_nonneg (pow_nonneg hy m) hxa.le),?_⟩
    have hm' : y^m/(a+b*x) ≤ ε := (div_le_iff₀ hxa).mpr (by
      have hyy := pow_le_pow_left₀ hy hyt m
      nlinarith only [hyy,hm,mul_nonneg he.le (mul_nonneg hb hx.1)])
    linarith

/-- Products of positive reciprocal affine factors admit the exact upper
rule. Repeated factors implement arbitrary positive integral powers. -/
theorem upper_reciprocal_factors (d : ℕ) (hd : d ∈ exponents) (L : List (ℝ×ℝ))
    (hL : ∀ v ∈ L, 0 < v.1 ∧ 0 ≤ v.2) :
    (∫ y in (0:ℝ)..1, 2*y^(d+1)*(L.map fun v => 1/(v.1+v.2*y^2)).prod) ≤
      nodeEval (rows d) (fun x => (L.map fun v => 1/(v.1+v.2*x)).prod) := by
  have h (l : List (ℝ×ℝ)) (hl : ∀ v ∈ l, 0 < v.1 ∧ 0 ≤ v.2) :
      PositiveApprox (fun x => (l.map fun v => 1/(v.1+v.2*x)).prod) ∧
      ContinuousOn (fun x => (l.map fun v => 1/(v.1+v.2*x)).prod) (Set.Icc 0 1) := by
    induction l with
    | nil => exact ⟨approx_one,continuousOn_const⟩
    | cons a l ih =>
      have ha := hl a (by simp)
      obtain ⟨hn,hc⟩ := ih (fun v hv => hl v (by simp [hv]))
      refine ⟨approx_mul (approx_reciprocal _ _ ha.1 ha.2) hn,?_⟩
      apply ContinuousOn.mul _ hc
      apply ContinuousOn.div continuousOn_const (by fun_prop)
      intro x hx
      exact (add_pos_of_pos_of_nonneg ha.1 (mul_nonneg ha.2 hx.1)).ne'
  obtain ⟨h₁,h₂⟩ := h L hL
  apply upper_of_approximants d hd _ h₂
  intro ε hε
  obtain ⟨p,hp,hh⟩ := h₁.approach ε hε
  refine ⟨p.natDegree+1,p.coeff,hp,fun x hx => ?_⟩
  simpa only [powerPoly,←eval_eq_sum_range] using (hh x hx).2


open Matrix
open scoped Matrix ComplexOrder

/-- A positive semidefinite matrix pencil with a positive definite sum
has no nonreal determinant zero. This handles all individual variable
sections of the weighted spanning-tree determinant. -/
theorem pencil_zeros {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℂ)
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hAB : (A+B).PosDef)
    (z : ℂ) (hz : (A+z • B).det=0) : z.im=0 ∧ z.re≤0 := by
  obtain ⟨v,hv,he⟩ := (Matrix.exists_mulVec_eq_zero_iff (M:=A+z • B)).mpr hz
  let a := star v ⬝ᵥ (A *ᵥ v)
  let b := star v ⬝ᵥ (B *ᵥ v)
  have ha : 0 ≤ a := hA.dotProduct_mulVec_nonneg v
  have hb : 0 ≤ b := hB.dotProduct_mulVec_nonneg v
  have hab : 0 < a+b := by
    have h := hAB.dotProduct_mulVec_pos hv
    rwa [Matrix.add_mulVec,dotProduct_add] at h
  have eqn : a+z*b=0 := by
    have hh := congrArg (fun x => star v ⬝ᵥ x) he
    simpa [Matrix.add_mulVec,Matrix.smul_mulVec,dotProduct_add,dotProduct_smul,a,b] using hh
  obtain ⟨har,hai⟩ := Complex.nonneg_iff.mp ha
  obtain ⟨hbr,hbi⟩ := Complex.nonneg_iff.mp hb
  have hr := congrArg Complex.re eqn
  have hi := congrArg Complex.im eqn
  have hsum := (Complex.pos_iff.mp hab).1
  simp only [Complex.add_re,Complex.mul_re,Complex.zero_re,←hbi,mul_zero,sub_zero] at hr hsum
  simp only [Complex.add_im,Complex.mul_im,Complex.zero_im,←hai,←hbi,mul_zero,zero_add] at hi
  have hb' : 0 < b.re := by by_contra! h; have : b.re=0 := le_antisymm h hbr; rw [this] at hr hsum; linarith
  refine ⟨(mul_eq_zero.mp hi).resolve_right hb'.ne',?_⟩
  by_contra! h
  linarith only [hr,har,mul_pos h hb']

private lemma split_negative_roots (p : ℝ[X]) (h0 : 0 < p.eval 0)
    (hh : ∀ z : ℂ, aeval z p=0 → z.im=0 ∧ z.re < 0) :
    ∃ l : List (ℝ×ℝ), (∀ v ∈ l, 0<v.1 ∧ 0≤v.2) ∧
      ∀ x : ℝ, p.eval x = (l.map fun v => v.1+v.2*x).prod := by
  generalize hd : p.natDegree=n
  induction n using Nat.strong_induction_on generalizing p with
  | h n ih =>
    by_cases hz : n=0
    · have he := Polynomial.eq_C_of_natDegree_eq_zero (hd.trans hz)
      rw [he,eval_C] at h0
      refine ⟨[(p.coeff 0,0)],by simpa using h0,fun x => ?_⟩
      rw [he,eval_C]
      simp
    have hp : p≠0 := by intro h; simp [h] at h0
    obtain ⟨z,hz'⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ p (by
      rw [degree_eq_natDegree hp]; exact_mod_cast (show p.natDegree≠0 by omega))
    obtain ⟨hi,hr⟩ := hh z hz'
    have he : (z.re:ℂ)=z := by apply Complex.ext <;> simp [hi]
    have hroot : p.IsRoot z.re := by
      have h : aeval (z.re:ℂ) p=0 := by rwa [he]
      change p.eval₂ Complex.ofRealHom (Complex.ofRealHom z.re)=0 at h
      rw [eval₂_at_apply] at h
      exact Complex.ofReal_eq_zero.mp h
    obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr hroot
    have hqz : q≠0 := by intro h; simp [hq,h] at hp
    have deg := natDegree_mul (X_sub_C_ne_zero z.re) hqz
    rw [←hq,natDegree_X_sub_C,hd] at deg
    have hq0 : 0<q.eval 0 := by
      rw [hq,eval_mul,eval_sub,eval_X,eval_C,zero_sub] at h0
      exact pos_of_mul_pos_right h0 (by linarith)
    obtain ⟨l,hl,hval⟩ := ih q.natDegree (by omega) q hq0
      (fun y hy => hh y (by rw [hq,map_mul,hy,mul_zero])) rfl
    refine ⟨(-z.re,1)::l,?_,fun x => ?_⟩
    · intro v hv
      rcases List.mem_cons.mp hv with rfl|h
      · exact ⟨by dsimp; linarith,zero_le_one⟩
      · exact hl v h
    · rw [hq,eval_mul,eval_sub,eval_X,eval_C,hval]
      simp only [List.map_cons,List.prod_cons,one_mul]; ring

theorem upper_negative_root_polynomial {d : ℕ} (hd : d ∈ exponents)
    (p : ℝ[X]) (h0 : 0 < p.eval 0) (hroots : ∀ z : ℂ, aeval z p=0 → z.im=0 ∧ z.re<0) :
    (∫ y in (0:ℝ)..1, 2*y^(d+1)*(1/p.eval (y^2))) ≤
      nodeEval (rows d) (fun x => 1/p.eval x) := by
  obtain ⟨l,hl,hval⟩ := split_negative_roots p h0 hroots
  have hh (x : ℝ) : 1/p.eval x=(l.map fun v => 1/(v.1+v.2*x)).prod := by
    rw [hval]
    clear hval hl
    induction l with
    | nil => simp
    | cons a l ih => simp only [List.map_cons,List.prod_cons,one_div,_root_.mul_inv_rev] at ih ⊢; rw [ih,mul_comm]
  simpa only [hh] using upper_reciprocal_factors d hd l hl

/-- The finite weighted rule dominates a reciprocal polynomial of the
type arising after removal of the monomial at zero in a matrix pencil. -/
theorem upper_pencil_polynomial {m d r : ℕ} (hd : d ∈ exponents)
    (p : ℝ[X]) (h0 : 0 < p.eval 0)
    (A B : Matrix (Fin m) (Fin m) ℂ)
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hAB : (A+B).PosDef)
    (hpencil : ∀ z : ℂ, z^r*aeval z p=(A+z • B).det) :
    (∫ y in (0:ℝ)..1, 2*y^(d+1)*(1/p.eval (y^2))) ≤
      nodeEval (rows d) (fun x => 1/p.eval x) := by
  apply upper_negative_root_polynomial hd p h0
  intro z hz
  obtain ⟨hi,hr⟩ := pencil_zeros A B hA hB hAB z (by rw [←hpencil,hz,mul_zero])
  refine ⟨hi,lt_of_le_of_ne hr ?_⟩
  intro h
  have he : z=0 := Complex.ext (by simpa) (by simpa)
  subst z
  have hz' : p.eval₂ Complex.ofRealHom (Complex.ofRealHom 0)=0 := hz
  rw [eval₂_at_apply] at hz'
  exact h0.ne' (Complex.ofReal_eq_zero.mp hz')


def unit : ℕ := 2^65
def positiveCeiling (a b : ℕ) := (a+(b-1))/b
def tensor (f : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ) (d : ℕ) : ℕ :=
  (((rows 5).map fun (x,u) => (((rows 6).map fun (y,v) =>
    (((rows d).map fun (z,w) => (((rows 4).map fun (t,g) =>
      let h := f x y z t
      let B := denominator
      let e := ((((B+x)*B+x*y)*B+x*y*z)*B+x*y*z*t)*B
      let e' := x*y*z*t
      let n := u*v*w*g*unit*B^28
      (((rows 1).map fun (s,b) =>
        positiveCeiling (n*b) ((h.1*B+h.2*s)^2*(e+e'*s)^3))).sum
      )).sum)).sum)).sum)).sum

def s0 (x y z t : ℕ) : ℕ × ℕ := (((denominator*((denominator*denominator*((denominator*denominator*denominator*((denominator*denominator)+(t*denominator)))))+(y*denominator*((denominator*denominator*denominator*((denominator*denominator)+(t*denominator)))))))+(x*((y*denominator*((denominator*denominator*denominator*((denominator*denominator)+(t*denominator)))+(z*denominator*denominator*((t*denominator)))))+(y*y*((z*denominator*denominator*((t*denominator)))))))),
((denominator*((denominator*denominator*((denominator*denominator*denominator*((t*denominator)))))+(y*denominator*((denominator*denominator*denominator*((t*denominator)))+(z*denominator*denominator*((t*denominator)+(t*t)))))))+(x*((y*denominator*((denominator*denominator*denominator*((t*denominator)))+(z*denominator*denominator*((t*t)))))+(y*y*((z*denominator*denominator*((t*denominator)))+(z*z*denominator*((t*t)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem v0 : tensor s0 3 = 338296642579484 := by decide +kernel

def s1 (x y z t : ℕ) : ℕ × ℕ := (((denominator*((denominator*denominator*((denominator*denominator*denominator*((denominator*denominator)+(t*denominator)))))+(y*denominator*((denominator*denominator*denominator*((denominator*denominator)+(t*denominator)))+(z*denominator*denominator*((t*denominator)))))))+(x*((y*denominator*((denominator*denominator*denominator*((denominator*denominator)+(t*denominator)))))+(y*y*((z*denominator*denominator*((t*denominator)))))))),
((denominator*((denominator*denominator*((denominator*denominator*denominator*((t*denominator)))))+(y*denominator*((denominator*denominator*denominator*((t*denominator)))+(z*denominator*denominator*((t*t)))))))+(x*((y*denominator*((denominator*denominator*denominator*((t*denominator)))+(z*denominator*denominator*((t*denominator)+(t*t)))))+(y*y*((z*denominator*denominator*((t*denominator)))+(z*z*denominator*((t*t)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem v1 : tensor s1 3 = 330612373899133 := by decide +kernel

def s2 (x y z t : ℕ) : ℕ × ℕ := (((denominator*((denominator*denominator*((denominator*denominator*denominator*((denominator*denominator)+(t*denominator)))))+(y*denominator*((denominator*denominator*denominator*((denominator*denominator)+(t*denominator)))))))+(x*((y*denominator*((denominator*denominator*denominator*((denominator*denominator)+(t*denominator)))+(z*denominator*denominator*((t*denominator)))))+(y*y*((z*denominator*denominator*((t*denominator)))))))),
((denominator*((denominator*denominator*((denominator*denominator*denominator*((t*denominator)))))+(y*denominator*((denominator*denominator*denominator*((t*denominator)))+(z*denominator*denominator*((t*denominator)+(t*t)))))))+(x*((y*denominator*((denominator*denominator*denominator*((t*denominator)))+(z*denominator*denominator*((t*denominator)))))+(y*y*((z*denominator*denominator*((t*t)))+(z*z*denominator*((t*t)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem v2 : tensor s2 3 = 337268490317085 := by decide +kernel

def s3 (x y z t : ℕ) : ℕ × ℕ := (((denominator*((denominator*denominator*((denominator*denominator*denominator*((denominator*denominator)+(t*denominator)))))+(y*denominator*((denominator*denominator*denominator*((denominator*denominator)+(t*denominator)))+(z*denominator*denominator*((t*denominator)))))))+(x*((y*denominator*((denominator*denominator*denominator*((denominator*denominator)+(t*denominator)))+(z*denominator*denominator*((t*denominator)))))))),
((denominator*((denominator*denominator*((denominator*denominator*denominator*((t*denominator)))))+(y*denominator*((denominator*denominator*denominator*((t*denominator)))+(z*denominator*denominator*((t*t)))))))+(x*((y*denominator*((denominator*denominator*denominator*((t*denominator)))+(z*denominator*denominator*((t*denominator)))))+(y*y*((z*denominator*denominator*((t*denominator)+(t*t)))+(z*z*denominator*((t*t)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem v3 : tensor s3 3 = 326484845398193 := by decide +kernel

def s4 (x y z t : ℕ) : ℕ × ℕ := (((denominator*((denominator*denominator*((denominator*denominator*denominator*((denominator*denominator)+(t*denominator)))))+(y*denominator*((denominator*denominator*denominator*((denominator*denominator)+(t*denominator)))+(z*denominator*denominator*((t*denominator)))))))+(x*((y*denominator*((denominator*denominator*denominator*((denominator*denominator)+(t*denominator)))))+(y*y*((z*denominator*denominator*((t*denominator)))))))),
((denominator*((denominator*denominator*((denominator*denominator*denominator*((t*denominator)))))+(y*denominator*((denominator*denominator*denominator*((t*denominator)))+(z*denominator*denominator*((t*denominator)))))))+(x*((y*denominator*((denominator*denominator*denominator*((t*denominator)))+(z*denominator*denominator*((t*denominator)+(t*t)))))+(y*y*((z*denominator*denominator*((t*t)))+(z*z*denominator*((t*t)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem v4 : tensor s4 3 = 327273361777458 := by decide +kernel

def s5 (x y z t : ℕ) : ℕ × ℕ := (((denominator*((denominator*denominator*((denominator*denominator*denominator*((denominator*denominator)+(t*denominator)))))+(y*denominator*((denominator*denominator*denominator*((denominator*denominator)+(t*denominator)))+(z*denominator*denominator*((t*denominator)))))))+(x*((y*denominator*((denominator*denominator*denominator*((denominator*denominator)+(t*denominator)))+(z*denominator*denominator*((t*denominator)))))))),
((denominator*((denominator*denominator*((denominator*denominator*denominator*((t*denominator)))))+(y*denominator*((denominator*denominator*denominator*((t*denominator)))+(z*denominator*denominator*((t*denominator)))))))+(x*((y*denominator*((denominator*denominator*denominator*((t*denominator)))+(z*denominator*denominator*((t*t)))))+(y*y*((z*denominator*denominator*((t*denominator)+(t*t)))+(z*z*denominator*((t*t)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem v5 : tensor s5 3 = 324172932232145 := by decide +kernel

def s6 (x y z t : ℕ) : ℕ × ℕ := (((denominator*((denominator*denominator*((denominator*denominator*denominator*((denominator*denominator)))+(z*denominator*denominator*((t*denominator)))))+(y*denominator*((z*denominator*denominator*((denominator*denominator)))+(z*z*denominator*((t*denominator)))))))+(x*((y*denominator*((z*denominator*denominator*((denominator*denominator)+(t*denominator)))+(z*z*denominator*((t*denominator)))))+(y*y*((z*z*denominator*((t*denominator)))))))),
((denominator*((denominator*denominator*((z*denominator*denominator*((t*denominator)))))+(y*denominator*((z*denominator*denominator*((t*denominator)))+(z*z*denominator*((t*denominator)+(t*t)))))))+(x*((y*denominator*((z*z*denominator*((t*denominator)+(t*t)))))+(y*y*((z*z*denominator*((t*denominator)+(t*t)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem v6 : tensor s6 7 = 269514443803470 := by decide +kernel

def s7 (x y z t : ℕ) : ℕ × ℕ := (((denominator*((denominator*denominator*((denominator*denominator*denominator*((denominator*denominator)))+(z*denominator*denominator*((t*denominator)))))+(y*denominator*((z*denominator*denominator*((denominator*denominator)+(t*denominator)))+(z*z*denominator*((t*denominator)))))))+(x*((y*denominator*((z*denominator*denominator*((denominator*denominator)))+(z*z*denominator*((t*denominator)))))+(y*y*((z*z*denominator*((t*denominator)))))))),
((denominator*((denominator*denominator*((z*denominator*denominator*((t*denominator)))))+(y*denominator*((z*z*denominator*((t*denominator)+(t*t)))))))+(x*((y*denominator*((z*denominator*denominator*((t*denominator)))+(z*z*denominator*((t*denominator)+(t*t)))))+(y*y*((z*z*denominator*((t*denominator)+(t*t)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem v7 : tensor s7 7 = 260953930531887 := by decide +kernel

def s8 (x y z t : ℕ) : ℕ × ℕ := (((denominator*((denominator*denominator*((denominator*denominator*denominator*((denominator*denominator)))+(z*denominator*denominator*((denominator*denominator)))))+(y*denominator*((z*denominator*denominator*((t*denominator)))+(z*z*denominator*((t*denominator)))))))+(x*((y*denominator*((z*denominator*denominator*((denominator*denominator)+(t*denominator)))+(z*z*denominator*((t*denominator)))))+(y*y*((z*z*denominator*((t*denominator)))))))),
((denominator*((denominator*denominator*((z*denominator*denominator*((t*denominator)))))+(y*denominator*((z*denominator*denominator*((t*denominator)))+(z*z*denominator*((t*denominator)+(t*t)))))))+(x*((y*denominator*((z*z*denominator*((t*denominator)+(t*t)))))+(y*y*((z*z*denominator*((t*denominator)+(t*t)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem v8 : tensor s8 7 = 255799943382828 := by decide +kernel

def s9 (x y z t : ℕ) : ℕ × ℕ := (((denominator*((denominator*denominator*((denominator*denominator*denominator*((denominator*denominator)))+(z*denominator*denominator*((denominator*denominator)+(t*denominator)))))+(y*denominator*((z*denominator*denominator*((t*denominator)))+(z*z*denominator*((t*denominator)))))))+(x*((y*denominator*((z*denominator*denominator*((denominator*denominator)))+(z*z*denominator*((t*denominator)))))+(y*y*((z*z*denominator*((t*denominator)))))))),
((denominator*((y*denominator*((z*denominator*denominator*((t*denominator)))+(z*z*denominator*((t*denominator)+(t*t)))))))+(x*((y*denominator*((z*denominator*denominator*((t*denominator)))+(z*z*denominator*((t*denominator)+(t*t)))))+(y*y*((z*z*denominator*((t*denominator)+(t*t)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem v9 : tensor s9 7 = 238258266365285 := by decide +kernel

def s10 (x y z t : ℕ) : ℕ × ℕ := (((denominator*((denominator*denominator*((denominator*denominator*denominator*((denominator*denominator)))+(z*denominator*denominator*((denominator*denominator)))))+(y*denominator*((z*denominator*denominator*((denominator*denominator)+(t*denominator)))+(z*z*denominator*((t*denominator)))))))+(x*((y*denominator*((z*denominator*denominator*((t*denominator)))+(z*z*denominator*((t*denominator)))))+(y*y*((z*z*denominator*((t*denominator)))))))),
((denominator*((denominator*denominator*((z*denominator*denominator*((t*denominator)))))+(y*denominator*((z*z*denominator*((t*denominator)+(t*t)))))))+(x*((y*denominator*((z*denominator*denominator*((t*denominator)))+(z*z*denominator*((t*denominator)+(t*t)))))+(y*y*((z*z*denominator*((t*denominator)+(t*t)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem v10 : tensor s10 7 = 238689900962216 := by decide +kernel

def s11 (x y z t : ℕ) : ℕ × ℕ := (((denominator*((denominator*denominator*((denominator*denominator*denominator*((denominator*denominator)))+(z*denominator*denominator*((denominator*denominator)+(t*denominator)))))+(y*denominator*((z*denominator*denominator*((denominator*denominator)))+(z*z*denominator*((t*denominator)))))))+(x*((y*denominator*((z*denominator*denominator*((t*denominator)))+(z*z*denominator*((t*denominator)))))+(y*y*((z*z*denominator*((t*denominator)))))))),
((denominator*((y*denominator*((z*denominator*denominator*((t*denominator)))+(z*z*denominator*((t*denominator)+(t*t)))))))+(x*((y*denominator*((z*denominator*denominator*((t*denominator)))+(z*z*denominator*((t*denominator)+(t*t)))))+(y*y*((z*z*denominator*((t*denominator)+(t*t)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem v11 : tensor s11 7 = 229585564316721 := by decide +kernel

def s12 (x y z t : ℕ) : ℕ × ℕ := (((denominator*((denominator*denominator*((denominator*denominator*denominator*((denominator*denominator)))+(z*denominator*denominator*((t*denominator)))))+(y*denominator*((z*denominator*denominator*((denominator*denominator)))+(z*z*denominator*((t*denominator)))))))+(x*((y*denominator*((z*denominator*denominator*((denominator*denominator)+(t*denominator)))+(z*z*denominator*((t*denominator)))))+(y*y*((z*z*denominator*((t*denominator)))))))),
((denominator*((denominator*denominator*((z*denominator*denominator*((t*denominator)))))+(y*denominator*((z*denominator*denominator*((t*denominator)))+(z*z*denominator*((t*denominator)+(t*t)))))))+(x*((y*denominator*((z*denominator*denominator*((t*denominator)))+(z*z*denominator*((t*denominator)))))+(y*y*((z*z*denominator*((t*t)))+(z*z*z*((t*t)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem v12 : tensor s12 7 = 266070441456809 := by decide +kernel

def s13 (x y z t : ℕ) : ℕ × ℕ := (((denominator*((denominator*denominator*((denominator*denominator*denominator*((denominator*denominator)))+(z*denominator*denominator*((t*denominator)))))+(y*denominator*((z*denominator*denominator*((denominator*denominator)+(t*denominator)))+(z*z*denominator*((t*denominator)))))))+(x*((y*denominator*((z*denominator*denominator*((denominator*denominator)+(t*denominator)))+(z*z*denominator*((t*denominator)))))))),
((denominator*((denominator*denominator*((z*denominator*denominator*((t*denominator)))))+(y*denominator*((z*z*denominator*((t*denominator)+(t*t)))))))+(x*((y*denominator*((z*denominator*denominator*((t*denominator)))+(z*z*denominator*((t*denominator)))))+(y*y*((z*z*denominator*((t*denominator)+(t*t)))+(z*z*z*((t*t)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem v13 : tensor s13 7 = 251923767772495 := by decide +kernel

def s14 (x y z t : ℕ) : ℕ × ℕ := (((denominator*((denominator*denominator*((denominator*denominator*denominator*((denominator*denominator)))+(z*denominator*denominator*((denominator*denominator)))))+(y*denominator*((z*denominator*denominator*((t*denominator)))+(z*z*denominator*((t*denominator)))))))+(x*((y*denominator*((z*denominator*denominator*((denominator*denominator)+(t*denominator)))+(z*z*denominator*((t*denominator)))))+(y*y*((z*z*denominator*((t*denominator)))))))),
((denominator*((denominator*denominator*((z*denominator*denominator*((t*denominator)))))+(y*denominator*((z*denominator*denominator*((t*denominator)))+(z*z*denominator*((t*denominator)+(t*t)))))))+(x*((y*denominator*((z*denominator*denominator*((t*denominator)))+(z*z*denominator*((t*t)))))+(y*y*((z*z*denominator*((t*denominator)))+(z*z*z*((t*t)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem v14 : tensor s14 7 = 253294101919355 := by decide +kernel

def s15 (x y z t : ℕ) : ℕ × ℕ := (((denominator*((denominator*denominator*((denominator*denominator*denominator*((denominator*denominator)))+(z*denominator*denominator*((denominator*denominator)+(t*denominator)))))+(y*denominator*((z*denominator*denominator*((t*denominator)))+(z*z*denominator*((t*denominator)))))))+(x*((y*denominator*((z*denominator*denominator*((denominator*denominator)+(t*denominator)))))+(y*y*((z*z*denominator*((t*denominator)))))))),
((denominator*((y*denominator*((z*denominator*denominator*((t*denominator)))+(z*z*denominator*((t*denominator)+(t*t)))))))+(x*((y*denominator*((z*denominator*denominator*((t*denominator)))+(z*z*denominator*((t*denominator)+(t*t)))))+(y*y*((z*z*denominator*((t*denominator)))+(z*z*z*((t*t)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem v15 : tensor s15 7 = 232964830697532 := by decide +kernel

def s16 (x y z t : ℕ) : ℕ × ℕ := (((denominator*((denominator*denominator*((denominator*denominator*denominator*((denominator*denominator)))+(z*denominator*denominator*((denominator*denominator)))))+(y*denominator*((z*denominator*denominator*((denominator*denominator)+(t*denominator)))+(z*z*denominator*((t*denominator)))))))+(x*((y*denominator*((z*denominator*denominator*((denominator*denominator)+(t*denominator)))+(z*z*denominator*((t*denominator)))))))),
((denominator*((denominator*denominator*((z*denominator*denominator*((t*denominator)))))+(y*denominator*((z*z*denominator*((t*denominator)+(t*t)))))))+(x*((y*denominator*((z*denominator*denominator*((t*denominator)))+(z*z*denominator*((t*t)))))+(y*y*((z*z*denominator*((t*denominator)+(t*t)))+(z*z*z*((t*t)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem v16 : tensor s16 7 = 220873432825302 := by decide +kernel

def s17 (x y z t : ℕ) : ℕ × ℕ := (((denominator*((denominator*denominator*((denominator*denominator*denominator*((denominator*denominator)))+(z*denominator*denominator*((denominator*denominator)+(t*denominator)))))+(y*denominator*((z*denominator*denominator*((denominator*denominator)))+(z*z*denominator*((t*denominator)))))))+(x*((y*denominator*((z*denominator*denominator*((denominator*denominator)+(t*denominator)))))+(y*y*((z*z*denominator*((t*denominator)))))))),
((denominator*((y*denominator*((z*denominator*denominator*((t*denominator)))+(z*z*denominator*((t*denominator)+(t*t)))))))+(x*((y*denominator*((z*denominator*denominator*((t*denominator)))+(z*z*denominator*((t*denominator)+(t*t)))))+(y*y*((z*z*denominator*((t*t)))+(z*z*z*((t*t)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem v17 : tensor s17 7 = 214451299640643 := by decide +kernel

def s18 (x y z t : ℕ) : ℕ × ℕ := (((denominator*((denominator*denominator*((denominator*denominator*denominator*((denominator*denominator)))+(z*denominator*denominator*((t*denominator)))))+(y*denominator*((z*denominator*denominator*((denominator*denominator)+(t*denominator)))+(z*z*denominator*((t*denominator)))))))+(x*((y*denominator*((z*denominator*denominator*((denominator*denominator)))+(z*z*denominator*((t*denominator)))))+(y*y*((z*z*denominator*((t*denominator)))))))),
((denominator*((denominator*denominator*((z*denominator*denominator*((t*denominator)))))+(y*denominator*((z*denominator*denominator*((t*denominator)))+(z*z*denominator*((t*denominator)))))))+(x*((y*denominator*((z*denominator*denominator*((t*denominator)))+(z*z*denominator*((t*denominator)+(t*t)))))+(y*y*((z*z*denominator*((t*t)))+(z*z*z*((t*t)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem v18 : tensor s18 7 = 253477493813966 := by decide +kernel

def s19 (x y z t : ℕ) : ℕ × ℕ := (((denominator*((denominator*denominator*((denominator*denominator*denominator*((denominator*denominator)))+(z*denominator*denominator*((t*denominator)))))+(y*denominator*((z*denominator*denominator*((denominator*denominator)+(t*denominator)))+(z*z*denominator*((t*denominator)))))))+(x*((y*denominator*((z*denominator*denominator*((denominator*denominator)+(t*denominator)))+(z*z*denominator*((t*denominator)))))))),
((denominator*((denominator*denominator*((z*denominator*denominator*((t*denominator)))))+(y*denominator*((z*denominator*denominator*((t*denominator)))+(z*z*denominator*((t*denominator)))))))+(x*((y*denominator*((z*z*denominator*((t*denominator)+(t*t)))))+(y*y*((z*z*denominator*((t*denominator)+(t*t)))+(z*z*z*((t*t)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem v19 : tensor s19 7 = 247882690743712 := by decide +kernel

def s20 (x y z t : ℕ) : ℕ × ℕ := (((denominator*((denominator*denominator*((denominator*denominator*denominator*((denominator*denominator)))+(z*denominator*denominator*((denominator*denominator)))))+(y*denominator*((z*denominator*denominator*((denominator*denominator)+(t*denominator)))+(z*z*denominator*((t*denominator)))))))+(x*((y*denominator*((z*denominator*denominator*((t*denominator)))+(z*z*denominator*((t*denominator)))))+(y*y*((z*z*denominator*((t*denominator)))))))),
((denominator*((denominator*denominator*((z*denominator*denominator*((t*denominator)))))+(y*denominator*((z*denominator*denominator*((t*denominator)))+(z*z*denominator*((t*t)))))))+(x*((y*denominator*((z*denominator*denominator*((t*denominator)))+(z*z*denominator*((t*denominator)+(t*t)))))+(y*y*((z*z*denominator*((t*denominator)))+(z*z*z*((t*t)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem v20 : tensor s20 7 = 234246981366261 := by decide +kernel

def s21 (x y z t : ℕ) : ℕ × ℕ := (((denominator*((denominator*denominator*((denominator*denominator*denominator*((denominator*denominator)))+(z*denominator*denominator*((denominator*denominator)+(t*denominator)))))+(y*denominator*((z*denominator*denominator*((denominator*denominator)+(t*denominator)))))))+(x*((y*denominator*((z*denominator*denominator*((t*denominator)))+(z*z*denominator*((t*denominator)))))+(y*y*((z*z*denominator*((t*denominator)))))))),
((denominator*((y*denominator*((z*denominator*denominator*((t*denominator)))+(z*z*denominator*((t*denominator)+(t*t)))))))+(x*((y*denominator*((z*denominator*denominator*((t*denominator)))+(z*z*denominator*((t*denominator)+(t*t)))))+(y*y*((z*z*denominator*((t*denominator)))+(z*z*z*((t*t)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem v21 : tensor s21 7 = 220764177009706 := by decide +kernel

def s22 (x y z t : ℕ) : ℕ × ℕ := (((denominator*((denominator*denominator*((denominator*denominator*denominator*((denominator*denominator)))+(z*denominator*denominator*((denominator*denominator)))))+(y*denominator*((z*denominator*denominator*((denominator*denominator)+(t*denominator)))+(z*z*denominator*((t*denominator)))))))+(x*((y*denominator*((z*denominator*denominator*((denominator*denominator)+(t*denominator)))+(z*z*denominator*((t*denominator)))))))),
((denominator*((denominator*denominator*((z*denominator*denominator*((t*denominator)))))+(y*denominator*((z*denominator*denominator*((t*denominator)))+(z*z*denominator*((t*t)))))))+(x*((y*denominator*((z*z*denominator*((t*denominator)+(t*t)))))+(y*y*((z*z*denominator*((t*denominator)+(t*t)))+(z*z*z*((t*t)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem v22 : tensor s22 7 = 218910875895377 := by decide +kernel

def s23 (x y z t : ℕ) : ℕ × ℕ := (((denominator*((denominator*denominator*((denominator*denominator*denominator*((denominator*denominator)))+(z*denominator*denominator*((denominator*denominator)+(t*denominator)))))+(y*denominator*((z*denominator*denominator*((denominator*denominator)+(t*denominator)))))))+(x*((y*denominator*((z*denominator*denominator*((denominator*denominator)))+(z*z*denominator*((t*denominator)))))+(y*y*((z*z*denominator*((t*denominator)))))))),
((denominator*((y*denominator*((z*denominator*denominator*((t*denominator)))+(z*z*denominator*((t*denominator)+(t*t)))))))+(x*((y*denominator*((z*denominator*denominator*((t*denominator)))+(z*z*denominator*((t*denominator)+(t*t)))))+(y*y*((z*z*denominator*((t*t)))+(z*z*z*((t*t)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem v23 : tensor s23 7 = 210892800320801 := by decide +kernel

def s24 (x y z t : ℕ) : ℕ × ℕ := (((denominator*((denominator*denominator*((denominator*denominator*denominator*((denominator*denominator)))+(z*denominator*denominator*((denominator*denominator)+(t*denominator)))))+(y*denominator*((z*denominator*denominator*((t*denominator)))+(z*z*denominator*((t*denominator)))))))+(x*((y*denominator*((z*denominator*denominator*((denominator*denominator)))+(z*z*denominator*((t*denominator)))))+(y*y*((z*z*denominator*((t*denominator)))))))),
((denominator*((denominator*denominator*((z*denominator*denominator*((t*denominator)))))+(y*denominator*((z*denominator*denominator*((t*denominator)))+(z*z*denominator*((t*denominator)))))))+(x*((y*denominator*((z*denominator*denominator*((t*denominator)))+(z*z*denominator*((t*t)))))+(y*y*((z*z*denominator*((t*denominator)+(t*t)))+(z*z*z*((t*t)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem v24 : tensor s24 7 = 224603823378805 := by decide +kernel

def s25 (x y z t : ℕ) : ℕ × ℕ := (((denominator*((denominator*denominator*((denominator*denominator*denominator*((denominator*denominator)))+(z*denominator*denominator*((denominator*denominator)+(t*denominator)))))+(y*denominator*((z*denominator*denominator*((t*denominator)))+(z*z*denominator*((t*denominator)))))))+(x*((y*denominator*((z*denominator*denominator*((denominator*denominator)+(t*denominator)))))+(y*y*((z*z*denominator*((t*denominator)))))))),
((denominator*((denominator*denominator*((z*denominator*denominator*((t*denominator)))))+(y*denominator*((z*denominator*denominator*((t*denominator)))+(z*z*denominator*((t*denominator)))))))+(x*((y*denominator*((z*z*denominator*((t*denominator)+(t*t)))))+(y*y*((z*z*denominator*((t*denominator)+(t*t)))+(z*z*z*((t*t)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem v25 : tensor s25 7 = 221791746837371 := by decide +kernel

def s26 (x y z t : ℕ) : ℕ × ℕ := (((denominator*((denominator*denominator*((denominator*denominator*denominator*((denominator*denominator)))+(z*denominator*denominator*((denominator*denominator)+(t*denominator)))))+(y*denominator*((z*denominator*denominator*((denominator*denominator)))+(z*z*denominator*((t*denominator)))))))+(x*((y*denominator*((z*denominator*denominator*((t*denominator)))+(z*z*denominator*((t*denominator)))))+(y*y*((z*z*denominator*((t*denominator)))))))),
((denominator*((denominator*denominator*((z*denominator*denominator*((t*denominator)))))+(y*denominator*((z*denominator*denominator*((t*denominator)))+(z*z*denominator*((t*t)))))))+(x*((y*denominator*((z*denominator*denominator*((t*denominator)))+(z*z*denominator*((t*denominator)))))+(y*y*((z*z*denominator*((t*denominator)+(t*t)))+(z*z*z*((t*t)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem v26 : tensor s26 7 = 217952343506044 := by decide +kernel

def s27 (x y z t : ℕ) : ℕ × ℕ := (((denominator*((denominator*denominator*((denominator*denominator*denominator*((denominator*denominator)))+(z*denominator*denominator*((denominator*denominator)+(t*denominator)))))+(y*denominator*((z*denominator*denominator*((denominator*denominator)+(t*denominator)))))))+(x*((y*denominator*((z*denominator*denominator*((t*denominator)))+(z*z*denominator*((t*denominator)))))+(y*y*((z*z*denominator*((t*denominator)))))))),
((denominator*((denominator*denominator*((z*denominator*denominator*((t*denominator)))))+(y*denominator*((z*z*denominator*((t*denominator)+(t*t)))))))+(x*((y*denominator*((z*denominator*denominator*((t*denominator)))+(z*z*denominator*((t*denominator)))))+(y*y*((z*z*denominator*((t*denominator)+(t*t)))+(z*z*z*((t*t)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem v27 : tensor s27 7 = 213549847823612 := by decide +kernel

def s28 (x y z t : ℕ) : ℕ × ℕ := (((denominator*((denominator*denominator*((denominator*denominator*denominator*((denominator*denominator)))+(z*denominator*denominator*((denominator*denominator)+(t*denominator)))))+(y*denominator*((z*denominator*denominator*((denominator*denominator)))+(z*z*denominator*((t*denominator)))))))+(x*((y*denominator*((z*denominator*denominator*((denominator*denominator)+(t*denominator)))))+(y*y*((z*z*denominator*((t*denominator)))))))),
((denominator*((denominator*denominator*((z*denominator*denominator*((t*denominator)))))+(y*denominator*((z*denominator*denominator*((t*denominator)))+(z*z*denominator*((t*t)))))))+(x*((y*denominator*((z*z*denominator*((t*denominator)+(t*t)))))+(y*y*((z*z*denominator*((t*denominator)+(t*t)))+(z*z*z*((t*t)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem v28 : tensor s28 7 = 206105950156803 := by decide +kernel

def s29 (x y z t : ℕ) : ℕ × ℕ := (((denominator*((denominator*denominator*((denominator*denominator*denominator*((denominator*denominator)))+(z*denominator*denominator*((denominator*denominator)+(t*denominator)))))+(y*denominator*((z*denominator*denominator*((denominator*denominator)+(t*denominator)))))))+(x*((y*denominator*((z*denominator*denominator*((denominator*denominator)))+(z*z*denominator*((t*denominator)))))+(y*y*((z*z*denominator*((t*denominator)))))))),
((denominator*((denominator*denominator*((z*denominator*denominator*((t*denominator)))))+(y*denominator*((z*z*denominator*((t*denominator)+(t*t)))))))+(x*((y*denominator*((z*denominator*denominator*((t*denominator)))+(z*z*denominator*((t*t)))))+(y*y*((z*z*denominator*((t*denominator)+(t*t)))+(z*z*z*((t*t)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem v29 : tensor s29 7 = 204502849685694 := by decide +kernel

/-- Sum of the upper-directed rational tensor evaluations for the 30 labeled sectors. -/
def tensorTotal : ℕ := tensor s0 3+tensor s1 3+tensor s2 3+tensor s3 3+tensor s4 3+tensor s5 3+tensor s6 7+tensor s7 7+tensor s8 7+tensor s9 7+tensor s10 7+tensor s11 7+tensor s12 7+tensor s13 7+tensor s14 7+tensor s15 7+tensor s16 7+tensor s17 7+tensor s18 7+tensor s19 7+tensor s20 7+tensor s21 7+tensor s22 7+tensor s23 7+tensor s24 7+tensor s25 7+tensor s26 7+tensor s27 7+tensor s28 7+tensor s29 7
private theorem add_checked (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 : ℕ)
    (h0 : a0 = 338296642579484)
    (h1 : a1 = 330612373899133)
    (h2 : a2 = 337268490317085)
    (h3 : a3 = 326484845398193)
    (h4 : a4 = 327273361777458)
    (h5 : a5 = 324172932232145)
    (h6 : a6 = 269514443803470)
    (h7 : a7 = 260953930531887)
    (h8 : a8 = 255799943382828)
    (h9 : a9 = 238258266365285)
    (h10 : a10 = 238689900962216)
    (h11 : a11 = 229585564316721)
    (h12 : a12 = 266070441456809)
    (h13 : a13 = 251923767772495)
    (h14 : a14 = 253294101919355)
    (h15 : a15 = 232964830697532)
    (h16 : a16 = 220873432825302)
    (h17 : a17 = 214451299640643)
    (h18 : a18 = 253477493813966)
    (h19 : a19 = 247882690743712)
    (h20 : a20 = 234246981366261)
    (h21 : a21 = 220764177009706)
    (h22 : a22 = 218910875895377)
    (h23 : a23 = 210892800320801)
    (h24 : a24 = 224603823378805)
    (h25 : a25 = 221791746837371)
    (h26 : a26 = 217952343506044)
    (h27 : a27 = 213549847823612)
    (h28 : a28 = 206105950156803)
    (h29 : a29 = 204502849685694) :
    a0+a1+a2+a3+a4+a5+a6+a7+a8+a9+a10+a11+a12+a13+a14+a15+a16+a17+a18+a19+a20+a21+a22+a23+a24+a25+a26+a27+a28+a29 = 7591170150416193 := by omega
set_option maxHeartbeats 20000000 in
theorem tensorTotal_exact : tensorTotal = 7591170150416193 :=
  add_checked _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29

/-- Packed cubature value, including the 24 orders in each sector and the
normalization 8/π. Every summand was rounded upwards at scale 2^65. -/
noncomputable def cubatureUpper : ℝ := 8*24*tensorTotal/(Real.pi*unit)
theorem certified_upper_below_prediction : cubatureUpper < 2880/(229024:ℝ) := by
  unfold cubatureUpper
  rw [tensorTotal_exact]
  apply (div_lt_div_iff₀ (mul_pos Real.pi_pos (by norm_num [unit])) (by norm_num)).mpr
  have hp := Real.pi_gt_d6
  norm_num [unit] at *
  linarith

/-- The same tensor product before upward rounding, scaled by `unit`.
The first four coordinates use homogeneous degrees 1,2,3,2. In the last
coordinate the two tree numerators are the constant and linear terms.
The tree denominator is 2^(48·9) and the denominator of the six-term
edge sum is 2^(48·5). The product of five node weights accounts for
the remaining five powers in the factor 2^(48·28). -/
noncomputable def exactScaled (f : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ) (d : ℕ) : ℝ :=
  (((rows 5).map fun (x,u) => (((rows 6).map fun (y,v) =>
    (((rows d).map fun (z,w) => (((rows 4).map fun (t,g) =>
      let h := f x y z t
      let B := denominator
      let e := ((((B+x)*B+x*y)*B+x*y*z)*B+x*y*z*t)*B
      let e' := x*y*z*t
      let n := u*v*w*g*unit*B^28
      (((rows 1).map fun (s,b) =>
        ((n*b:ℕ):ℝ) / (((h.1*B+h.2*s)^2*(e+e'*s)^3:ℕ):ℝ))).sum
      )).sum)).sum)).sum)).sum

private theorem bound_up (n b : ℕ) : (n:ℝ)/b ≤ (positiveCeiling n b : ℝ) := by
  by_cases hh : b = 0
  · simp [hh,positiveCeiling]
  have hb : 0 < b := by omega
  apply (div_le_iff₀ (by exact_mod_cast hb : 0<(b:ℝ))).mpr
  have hd := Nat.div_add_mod (n+(b-1)) b
  have hm := Nat.mod_lt (n+(b-1)) hb
  have hx : n ≤ positiveCeiling n b * b := by
    dsimp [positiveCeiling]; rw [Nat.mul_comm]; omega
  exact_mod_cast hx

private lemma list_cast_sum {α : Type*} (ls : List α) {a : α → ℝ} {b : α → ℕ}
    (h : ∀ v ∈ ls, a v ≤ (b v : ℝ)) : (ls.map a).sum ≤ ((ls.map b).sum:ℕ) := by
  induction ls with
  | nil => simp
  | cons v l ih =>
    simp only [List.map_cons,List.sum_cons,Nat.cast_add]
    exact add_le_add (h v (by simp)) (ih (fun y hy => h y (by simp [hy])))

theorem directed_rounding (f : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ) (d : ℕ) :
    exactScaled f d ≤ (tensor f d : ℝ) := by
  unfold exactScaled tensor
  apply list_cast_sum
  rintro ⟨x,u⟩ _
  apply list_cast_sum
  rintro ⟨y,v⟩ _
  apply list_cast_sum
  rintro ⟨z,w⟩ _
  apply list_cast_sum
  rintro ⟨t,g⟩ _
  apply list_cast_sum
  rintro ⟨s,b⟩ _
  exact bound_up _ _

private def allRules : List ((ℕ → ℕ → ℕ → ℕ → ℕ × ℕ) × ℕ) := [
    (s0, 3),
    (s1, 3),
    (s2, 3),
    (s3, 3),
    (s4, 3),
    (s5, 3),
    (s6, 7),
    (s7, 7),
    (s8, 7),
    (s9, 7),
    (s10, 7),
    (s11, 7),
    (s12, 7),
    (s13, 7),
    (s14, 7),
    (s15, 7),
    (s16, 7),
    (s17, 7),
    (s18, 7),
    (s19, 7),
    (s20, 7),
    (s21, 7),
    (s22, 7),
    (s23, 7),
    (s24, 7),
    (s25, 7),
    (s26, 7),
    (s27, 7),
    (s28, 7),
    (s29, 7)]

/-- The actual rational cubature value, with all divisions exact in ℝ
and with the multiplicities and the 8/π normalization restored. -/
noncomputable def exactCubature : ℝ :=
  8*24*((allRules.map fun p => exactScaled p.1 p.2).sum)/(Real.pi*unit)

private theorem normalize_le {a b : ℝ} (h : a ≤ b) :
    8*24*a/(Real.pi*unit) ≤ 8*24*b/(Real.pi*unit) :=
  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (by norm_num))
    (mul_nonneg Real.pi_pos.le (by exact_mod_cast Nat.zero_le unit))

private theorem sum_rule_apply (F : (ℕ → ℕ → ℕ → ℕ → ℕ × ℕ) → ℕ → ℕ) :
    (allRules.map (fun p => F p.1 p.2)).sum = F s0 3+F s1 3+F s2 3+F s3 3+F s4 3+F s5 3+F s6 7+F s7 7+F s8 7+F s9 7+F s10 7+F s11 7+F s12 7+F s13 7+F s14 7+F s15 7+F s16 7+F s17 7+F s18 7+F s19 7+F s20 7+F s21 7+F s22 7+F s23 7+F s24 7+F s25 7+F s26 7+F s27 7+F s28 7+F s29 7 := by
  simp only [allRules,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,Nat.add_assoc]

set_option maxHeartbeats 6000000 in
theorem exact_cubature_below_prediction :
    exactCubature < 2880/(229024:ℝ) := by
  have h := list_cast_sum allRules (a:=fun p => exactScaled p.1 p.2)
    (b:=fun p => tensor p.1 p.2) (fun p _ => directed_rounding p.1 p.2)
  have hc := congrArg (fun n : ℕ => (n:ℝ)) (sum_rule_apply tensor)
  exact lt_of_le_of_lt (normalize_le (h.trans hc.le)) certified_upper_below_prediction

end TetrahedronQuadrature


namespace TetrahedronSectors
open Matrix
def laplacian {K : Type*} [CommRing K] (a b c d e f : K) : Matrix (Fin 3) (Fin 3) K :=
  !![b+c+f, -c, -b; -c, a+c+e, -a; -b, -a, a+b+d]

theorem det_laplacian {K : Type*} [CommRing K] (a b c d e f : K) :
    (laplacian a b c d e f).det=treeSum a b c d e f := by
  simp [laplacian,treeSum,Matrix.det_fin_three]
  ring

private def constantPresent (o : List ℕ) : Bool :=
  (terms o).any fun t => (List.range 5).all fun j => expAt t (j+1)==minimum o (j+1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem has_constants :
    (representatives.all fun r => constantPresent r.2)=true := by decide +kernel

theorem reducedTree_ge_one {o : List ℕ} {code : ℕ} (ho : (code,o)∈representatives)
    (x : Fin 5 → ℝ) (hx : ∀ j, 0 ≤ x j) : 1 ≤ reducedTree o x := by
  have h := List.all_eq_true.mp has_constants (code,o) ho
  obtain ⟨t,ht,he⟩ := List.any_eq_true.mp h
  have hone : reducedMon o t x=1 := by
    unfold reducedMon
    apply Finset.prod_eq_one
    intro j _
    have hi := of_decide_eq_true (List.all_eq_true.mp he j.val (List.mem_range.mpr j.isLt))
    rw [hi,Nat.sub_self,pow_zero]
  have hn (v : Triple) : 0 ≤ reducedMon o v x := Finset.prod_nonneg (fun j _ => pow_nonneg (hx j) _)
  change 1 ≤ ((terms o).map fun v => reducedMon o v x).sum
  have aux (l : List Triple) (hm : t∈l) : 1 ≤ (l.map fun v => reducedMon o v x).sum := by
    induction l with
    | nil => simp at hm
    | cons a l ih =>
      simp only [List.map_cons,List.sum_cons]
      rcases List.mem_cons.mp hm with rfl|hh
      · rw [hone]
        exact le_add_of_nonneg_right (List.sum_nonneg (fun v hv => by
          obtain ⟨w,_,rfl⟩ := List.mem_map.mp hv; exact hn w))
      · exact (ih hh).trans (le_add_of_nonneg_left (hn _))
  exact aux _ ht

open scoped ComplexOrder
private noncomputable def atom (v : Fin 3 → ℂ) := vecMulVec v (star v)
private noncomputable def off (a b c : ℝ) :=
  a • atom ![0,1,-1] + b • atom ![1,0,-1] + c • atom ![1,-1,0]
private theorem decomposition (a b c d e f : ℝ) :
    laplacian (a:ℂ) b c d e f =
      off a b c+diagonal ![(f:ℂ),(e:ℂ),(d:ℂ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [laplacian,off,atom,vecMulVec,diagonal,Complex.real_smul]

private theorem off_psd {a b c : ℝ} (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) :
    (off a b c).PosSemidef :=
  (((posSemidef_vecMulVec_self_star _).smul ha).add
    ((posSemidef_vecMulVec_self_star _).smul hb)).add ((posSemidef_vecMulVec_self_star _).smul hc)

theorem laplacian_psd {a b c d e f : ℝ} (ha : 0≤a) (hb : 0≤b) (hc : 0≤c)
    (hd : 0≤d) (he : 0≤e) (hf : 0≤f) : (laplacian (a:ℂ) b c d e f).PosSemidef := by
  rw [decomposition]
  apply (off_psd ha hb hc).add
  apply PosSemidef.diagonal
  intro i
  fin_cases i <;> simpa

theorem laplacian_pd {a b c d e f : ℝ} (ha : 0≤a) (hb : 0≤b) (hc : 0≤c)
    (hd : 0<d) (he : 0<e) (hf : 0<f) : (laplacian (a:ℂ) b c d e f).PosDef := by
  rw [decomposition]
  apply Matrix.PosDef.posSemidef_add (off_psd ha hb hc)
  apply PosDef.diagonal
  intro i
  fin_cases i <;> simpa

/-- Linearity of the reduced Laplacian in all edge weights. A slice in
one ordered sector variable multiplies a suffix of the weights by z. -/
theorem pencil_linearity (a b c d e f A B C D E F z : ℂ) :
    laplacian (a+z*A) (b+z*B) (c+z*C) (d+z*D) (e+z*E) (f+z*F) =
      laplacian a b c d e f + z • laplacian A B C D E F := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [laplacian] <;> ring

end TetrahedronSectors

namespace TetrahedronSectors
open Polynomial TetrahedronQuadrature
open scoped Matrix ComplexOrder

def sixTree (v : Fin 6 → ℂ) := treeSum (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)
private def sixLap (v : Fin 6 → ℝ) := laplacian ((v 0):ℂ) (v 1) (v 2) (v 3) (v 4) (v 5)

/-- A coordinate slice of the K4 spanning-tree polynomial has only
nonpositive real roots when all edge weights are positive at x=1. -/
theorem tree_section_zeros (v w : Fin 6 → ℝ) (hv : ∀ i, 0 ≤ v i)
    (hw : ∀ i, 0 ≤ w i) (hpos : ∀ i, 0 < v i+w i) (z : ℂ)
    (hzero : sixTree (fun i => (v i:ℂ)+z*(w i:ℂ))=0) :
    z.im=0 ∧ z.re≤0 := by
  have ha : (sixLap v).PosSemidef := laplacian_psd (hv _) (hv _) (hv _) (hv _) (hv _) (hv _)
  have hb : (sixLap w).PosSemidef := laplacian_psd (hw _) (hw _) (hw _) (hw _) (hw _) (hw _)
  have he (t : ℂ) : (sixLap v+t • sixLap w).det=sixTree (fun i => (v i:ℂ)+t*(w i:ℂ)) := by
    unfold sixLap sixTree
    rw [←pencil_linearity,det_laplacian]
  have hab : (sixLap v+sixLap w).PosDef := by
    have hh := laplacian_pd (hpos 0).le (hpos 1).le (hpos 2).le (hpos 3) (hpos 4) (hpos 5)
    unfold sixLap
    have hl := pencil_linearity (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)
      (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) 1
    simp only [one_mul,one_smul] at hl
    rw [←hl]
    simpa only [Complex.ofReal_add] using hh
  exact pencil_zeros _ _ ha hb hab z ((he z).trans hzero)

/-- Scalar cubature comparison for the actual kind of sector integrand.
Here `D` is the reduced spanning-tree polynomial and `a+b*x` is the
sum of the normalized edge lengths in that slice. The identity at
`hD` allows the extracted monomial and the other positive ratios. -/
theorem tree_section_integral_upper {d r : ℕ} (hd : d ∈ exponents)
    (D : ℝ[X]) (h0 : 0 < D.eval 0) (v w : Fin 6 → ℝ)
    (hv : ∀ i, 0 ≤ v i) (hw : ∀ i, 0 ≤ w i) (hpos : ∀ i, 0 < v i+w i)
    (constant : ℂ) (hD : ∀ z : ℂ, sixTree (fun i => (v i:ℂ)+z*(w i:ℂ))=
      constant*z^r*aeval z D) (a b : ℝ) (ha : 0<a) (hb : 0≤b) :
    (∫ y in (0:ℝ)..1, 2*y^(d+1)*(1/(D.eval (y^2)^2*(a+b*y^2)^3))) ≤
      nodeEval (rows d) (fun x => 1/(D.eval x^2*(a+b*x)^3)) := by
  let E : ℝ[X] := C a+C b*X
  let p := D^2*E^3
  have hroot (z : ℂ) (hz : aeval z D=0) : z.im=0 ∧ z.re<0 := by
    obtain ⟨h₁,h₂⟩ := tree_section_zeros v w hv hw hpos z (by rw [hD,hz,mul_zero])
    refine ⟨h₁,lt_of_le_of_ne h₂ ?_⟩
    intro hh
    have he : z=0 := Complex.ext (by simpa) (by simpa)
    subst z
    have hh : D.eval₂ Complex.ofRealHom (Complex.ofRealHom 0)=0 := hz
    rw [eval₂_at_apply] at hh
    exact h0.ne' (Complex.ofReal_eq_zero.mp hh)
  have hroot' (z : ℂ) (hz : aeval z p=0) : z.im=0 ∧ z.re<0 := by
    simp only [p,map_mul,map_pow,mul_eq_zero,pow_eq_zero_iff (by decide : 2≠0),pow_eq_zero_iff (by decide : 3≠0)] at hz
    rcases hz with h|h
    · exact hroot z h
    · change aeval z (C a+C b*X)=0 at h
      simp only [map_add,map_mul,aeval_C,aeval_X] at h
      change (a:ℂ)+(b:ℂ)*z=0 at h
      have hr := congrArg Complex.re h
      have hi := congrArg Complex.im h
      simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
        Complex.ofReal_im,zero_mul,sub_zero,zero_add,add_zero,Complex.zero_re,Complex.zero_im] at hr hi
      have hb' : 0 < b := by by_contra! h; have : b=0 := le_antisymm h hb; rw [this] at hr; linarith
      refine ⟨(mul_eq_zero.mp hi).resolve_left hb'.ne',?_⟩
      by_contra! h
      linarith only [ha,hr,mul_nonneg hb h]
  have heval (x : ℝ) : p.eval x=D.eval x^2*(a+b*x)^3 := by simp [p,E]
  have h00 : 0 < p.eval 0 := by rw [heval]; simp; positivity
  simpa only [heval] using upper_negative_root_polynomial hd p h00 hroot'
end TetrahedronSectors

namespace TetrahedronSectors
open Polynomial

private def headMono {K : Type*} [CommSemiring K] (y : Fin 5→K) (j : Fin 5) (e : Fin 5 → ℕ) :=
  ∏ i ∈ Finset.univ.erase j,y i^e i
private lemma prodReplace {K : Type*} [CommSemiring K] (y : Fin 5→K) (j : Fin 5) (u : K) (e : Fin 5→ℕ) :
    (∏ i,Function.update y j u i^e i)=headMono y j e*u^(e j) := by
  rw [←Finset.prod_erase_mul Finset.univ (fun i=>Function.update y j u i^e i) (Finset.mem_univ j)]
  simp only [Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]

private lemma mapReduced {K L : Type*} [CommSemiring K] [CommSemiring L]
    (f : K →+* L) (o : List ℕ) (y : Fin 5 → K) : f (reducedTree o y)=reducedTree o (fun j=>f (y j)) := by
  unfold reducedTree
  rw [map_list_sum]
  simp [List.map_map,Function.comp_def,reducedMon,map_prod]

private noncomputable def polSlice (o : List ℕ) (y : Fin 5→ℝ) (j : Fin 5) : ℝ[X] :=
  reducedTree o (Function.update (fun i => C (y i)) j X)

private theorem evalSlice (o : List ℕ) (y : Fin 5→ℝ) (j : Fin 5) (u : ℝ) :
    (polSlice o y j).eval u=reducedTree o (Function.update y j u) := by
  change Polynomial.evalRingHom u (reducedTree o _)=_
  rw [mapReduced]
  congr 1
  funext i
  by_cases hi : i=j
  · subst i; simp
  · simp [Function.update_of_ne hi]

private theorem aevalSlice (o : List ℕ) (y : Fin 5→ℝ) (j : Fin 5) (u : ℂ) :
    aeval u (polSlice o y j)=reducedTree o (Function.update (fun i=>(y i:ℂ)) j u) := by
  change (aeval u).toRingHom (reducedTree o _)=_
  rw [mapReduced]
  congr 1
  funext i
  by_cases hi : i=j
  · subst i; simp
  · simp [Function.update_of_ne hi]

private def pexp (k : ℕ) (i : Fin 5) : ℕ := if i.val+1≤k then 1 else 0
private def linA (y : Fin 5→ℝ) (j : Fin 5) (k : ℕ) := if j.val+1≤k then 0 else headMono y j (pexp k)
private def linB (y : Fin 5→ℝ) (j : Fin 5) (k : ℕ) := if j.val+1≤k then headMono y j (pexp k) else 0
private lemma aPlusB (y : Fin 5→ℝ) (j : Fin 5) (k : ℕ) :
    linA y j k + linB y j k=headMono y j (pexp k) := by
  by_cases h:j.val+1≤k <;> simp [linA,linB,h]
private lemma realHead (y : Fin 5→ℝ) (j : Fin 5) (e : Fin 5→ℕ) :
    headMono (fun i=>(y i:ℂ)) j e=((headMono y j e:ℝ):ℂ) := by simp [headMono]
private lemma complexLine (y : Fin 5→ℝ) (j : Fin 5) (k : ℕ) (u : ℂ) :
    rankProd (Function.update (fun i=>(y i:ℂ)) j u) k=(linA y j k:ℂ)+u*(linB y j k:ℂ) := by
  change (∏ i,Function.update (fun i=>(y i:ℂ)) j u i^(pexp k i))=_
  rw [prodReplace,realHead]
  by_cases h:j.val+1≤k <;> simp [linA,linB,pexp,h,mul_comm]

private lemma realLine (y : Fin 5→ℝ) (j : Fin 5) (k : ℕ) (u : ℝ) :
    rankProd (Function.update y j u) k=linA y j k+u*linB y j k := by
  change (∏ i,Function.update y j u i^(pexp k i))=_
  rw [prodReplace]
  by_cases h:j.val+1≤k <;> simp [linA,linB,pexp,h,mul_comm]

/-- A slice of the original K4 Symanzik polynomial is exactly the
univariate reduced polynomial times the monomial removed by the ordered chart. -/
theorem actual_tree_slice (o : Equiv.Perm (Fin 6)) (y : Fin 5→ℝ) (j : Fin 5) (u : ℂ) :
    let v (i : Fin 6) := linA y j (o.symm i).val
    let w (i : Fin 6) := linB y j (o.symm i).val
    treeSum ((v 0:ℂ)+u*(w 0:ℂ)) ((v 1:ℂ)+u*(w 1:ℂ)) ((v 2:ℂ)+u*(w 2:ℂ))
      ((v 3:ℂ)+u*(w 3:ℂ)) ((v 4:ℂ)+u*(w 4:ℂ)) ((v 5:ℂ)+u*(w 5:ℂ))=
    ((headMono y j (fun i=>minimum (orderList o) (i.val+1)):ℝ):ℂ)*u^(minimum (orderList o) (j.val+1))*
      aeval u (polSlice (orderList o) y j) := by
  have h:=tree_at_ratios o (Function.update (fun i=>(y i:ℂ)) j u)
  dsimp only at h ⊢
  simp only [complexLine] at h
  rw [h,aevalSlice]
  unfold factorMin
  rw [prodReplace,realHead]
end TetrahedronSectors

namespace TetrahedronSectors
open Polynomial MeasureTheory TetrahedronQuadrature
private def edgeE (y : Fin 5→ℝ) := ∑ k : Fin 6,rankProd y k.val
private noncomputable def cubeKernel (o : List ℕ) (y : Fin 5→ℝ) : ℝ :=
  1/(reducedTree o y^2*edgeE y^3)

theorem interior_slice_bound (o : Equiv.Perm (Fin 6)) {code d : ℕ}
    (hr : (code,orderList o)∈representatives) (hd : d∈exponents) (j : Fin 5)
    (y : Fin 5→ℝ) (hy : ∀ i,0<y i) :
    (∫ w in (0:ℝ)..1,2*w^(d+1)*cubeKernel (orderList o) (Function.update y j (w^2))) ≤
    nodeEval (rows d) (fun z=>cubeKernel (orderList o) (Function.update y j z)) := by
  let A (i : Fin 6):=linA y j (o.symm i).val
  let B (i : Fin 6):=linB y j (o.symm i).val
  let a:=∑ k : Fin 6,linA y j k.val
  let b:=∑ k : Fin 6,linB y j k.val
  have hh (e : Fin 5→ℕ) : 0<headMono y j e := Finset.prod_pos (fun i _=>pow_pos (hy i) _)
  have hA (k : ℕ) : 0≤linA y j k := by unfold linA; split <;> first | rfl | exact (hh _).le
  have hB (k : ℕ) : 0≤linB y j k := by unfold linB; split <;> first | rfl | exact (hh _).le
  have ha : 0<a := by
    apply Finset.sum_pos'
    · exact fun i _=>hA _
    · refine ⟨0,Finset.mem_univ _,?_⟩
      have hj : ¬j.val+1≤(0:Fin 6).val := by omega
      simpa [linA,hj] using hh (pexp 0)
  have hb : 0≤b := Finset.sum_nonneg (fun i _=>hB _)
  have hD : 0<(polSlice (orderList o) y j).eval 0 := by
    rw [evalSlice]
    apply lt_of_lt_of_le zero_lt_one (reducedTree_ge_one hr _ ?_)
    intro i
    by_cases hi : i=j
    · subst i; simp
    · simp [Function.update_of_ne hi,(hy i).le]
  have hE (u : ℝ) : edgeE (Function.update y j u)=a+b*u := by
    simp only [edgeE,realLine,Finset.sum_add_distrib,←Finset.mul_sum]
    dsimp [a,b]
    ring
  have h:=tree_section_integral_upper hd _ hD A B (fun i=>hA _) (fun i=>hB _)
    (fun i=>(aPlusB y j (o.symm i).val) ▸ hh _)
    ((headMono y j (fun k=>minimum (orderList o) (k.val+1)):ℝ):ℂ)
    (fun z=>actual_tree_slice o y j z) a b ha hb
  simpa only [cubeKernel,evalSlice,hE] using h
end TetrahedronSectors

namespace TetrahedronSectors
open Set Filter MeasureTheory TetrahedronQuadrature
private noncomputable def safeK (o : List ℕ) (y : Fin 5→ℝ) :=
  1/((max 1 (reducedTree o y))^2*(max 1 (edgeE y))^3)
private lemma continuous_tree (o : List ℕ) : Continuous (reducedTree o : (Fin 5→ℝ)→ℝ) := by
  unfold reducedTree
  induction terms o with
  | nil => exact continuous_const
  | cons t l ih =>
    simp only [List.map_cons,List.sum_cons]
    apply Continuous.add _ ih
    unfold reducedMon
    fun_prop
private lemma continuous_e : Continuous edgeE := by unfold edgeE rankProd; fun_prop
private lemma safeContinuous (o : List ℕ) : Continuous (safeK o) := by
  unfold safeK
  apply Continuous.div continuous_const
  · exact (((continuous_const.max (continuous_tree o)).pow 2).mul ((continuous_const.max continuous_e).pow 3))
  · intro y
    have hd : 0 < max 1 (reducedTree o y):=zero_lt_one.trans_le (le_max_left _ _)
    have he : 0 < max 1 (edgeE y):=zero_lt_one.trans_le (le_max_left _ _)
    positivity
private lemma edgeE_ge_one (y : Fin 5→ℝ) (hy : ∀i,0≤y i) : 1≤edgeE y := by
  have h : rankProd y 0=1 := by apply Finset.prod_eq_one; intro i _; simp
  rw [←h]
  exact Finset.single_le_sum (f:=fun i : Fin 6=>rankProd y i.val) (fun i _=>Finset.prod_nonneg (fun l _=>pow_nonneg (hy l) _)) (Finset.mem_univ (0:Fin 6))
private lemma safe_eq {k : ℕ} {o : List ℕ} (hr : (k,o)∈representatives) (y : Fin 5→ℝ) (hy : ∀i,0≤y i) :
    safeK o y=cubeKernel o y := by
  simp [safeK,cubeKernel,max_eq_right (reducedTree_ge_one hr _ hy),max_eq_right (edgeE_ge_one _ hy)]
private lemma safe_nonnegative (o : List ℕ) (y : Fin 5→ℝ) : 0 ≤ safeK o y := by
  have h : 0 < max 1 (edgeE y):=zero_lt_one.trans_le (le_max_left _ _)
  unfold safeK; positivity
private lemma upd_nonnegative (y : Fin 5→ℝ) (hy : ∀i,0≤y i) (j : Fin 5) {z : ℝ} (hz : 0≤z) :
    ∀i,0≤Function.update y j z i := by
  intro i
  by_cases hi : i=j
  · subst i; simpa using hz
  · simpa [Function.update_of_ne hi] using hy i

/-- The true one-coordinate comparison extends to all faces of the positive
orthant. This includes every zero abscissa of the Radau rules. -/
theorem closed_slice_bound (o : Equiv.Perm (Fin 6)) {code d : ℕ}
    (hr : (code,orderList o)∈representatives) (hd : d∈exponents) (j : Fin 5)
    (y : Fin 5→ℝ) (hy : ∀ i,0≤y i) :
    (∫ w in (0:ℝ)..1,2*w^(d+1)*safeK (orderList o) (Function.update y j (w^2))) ≤
    nodeEval (rows d) (fun z=>safeK (orderList o) (Function.update y j z)) := by
  let param (a : ℝ) (i : Fin 5) := y i+a
  let left (a : ℝ) := ∫ w in (0:ℝ)..1,2*w^(d+1)*safeK (orderList o) (Function.update (param a) j (w^2))
  let right (a : ℝ) := nodeEval (rows d) (fun z=>safeK (orderList o) (Function.update (param a) j z))
  have hl : Continuous left := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    apply Continuous.mul (by fun_prop)
    apply (safeContinuous _).comp
    apply Continuous.update _ j (by fun_prop)
    exact continuous_pi fun i=>continuous_const.add continuous_fst
  have hr' : Continuous right := by
    dsimp only [right,nodeEval]
    induction rows d with
    | nil=>exact continuous_const
    | cons p t ih=>
      simp only [List.map_cons,List.sum_cons]
      apply Continuous.add _ ih
      apply Continuous.mul continuous_const
      apply (safeContinuous _).comp
      apply Continuous.update _ j continuous_const
      exact continuous_pi fun i=>continuous_const.add continuous_id
  have hpos {a : ℝ} (ha : 0<a) : left a ≤ right a := by
    have hp (i : Fin 5) : 0<param a i := add_pos_of_nonneg_of_pos (hy i) ha
    have hi:=interior_slice_bound o hr hd j (param a) hp
    have he (z : ℝ) (hz : 0≤z) := safe_eq hr _ (upd_nonnegative (param a) (fun i=>(hp i).le) j hz)
    have hl' : left a=∫ w in (0:ℝ)..1,2*w^(d+1)*cubeKernel (orderList o) (Function.update (param a) j (w^2)) := by
      apply intervalIntegral.integral_congr; intro w _; exact congrArg (fun z=>2*w^(d+1)*z) (he _ (sq_nonneg w))
    have hr'' : right a=nodeEval (rows d) (fun z=>cubeKernel (orderList o) (Function.update (param a) j z)) := by
      unfold right nodeEval
      congr 1
      apply List.map_congr_left; intro x _; exact congrArg (fun z=>(x.2:ℝ)/denominator*z) (he ((x.1:ℝ)/denominator) (by positivity))
    rwa [hl',hr'']
  have h0 : (0:ℝ)∈closure (Ioi 0) := by simp
  have hsub : Ioi (0:ℝ) ⊆ {a | left a≤right a} := fun {_} ha=>hpos ha
  have hh : (0:ℝ)∈{a | left a≤right a} := closure_minimal hsub (isClosed_le hl hr') h0
  simpa [left,right,param] using hh
end TetrahedronSectors

namespace TetrahedronWeights
open MeasureTheory Set
open scoped ENNReal
private noncomputable def unitMeasure : Measure ℝ := volume.restrict (Ioo 0 1)
private instance : IsFiniteMeasure unitMeasure := by
  apply isFiniteMeasure_restrict.mpr
  simp [Real.volume_Ioo]
private def density (d : ℕ) (t : ℝ) := ENNReal.ofReal (2*t^(d+1))
private noncomputable def mu (d : ℕ) : Measure ℝ := unitMeasure.withDensity (density d)
private instance (d : ℕ) : IsFiniteMeasure (mu d) := by
  apply isFiniteMeasure_withDensity
  have h : ∫⁻ x,density d x ∂unitMeasure ≤ ∫⁻ _ : ℝ,(2:ℝ≥0∞) ∂unitMeasure := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=(0:ℝ)) (b:=1))] with x hx
    have hp : x^(d+1) ≤ 1:=pow_le_one₀ hx.1.le hx.2.le
    simpa [density] using (ENNReal.ofReal_le_ofReal (show 2*x^(d+1)≤(2:ℝ) by linarith))
  apply ne_top_of_le_ne_top _ h
  rw [lintegral_const]
  exact ENNReal.mul_ne_top (by norm_num) (measure_ne_top _ _)
private theorem product_density {n : ℕ} (d : Fin n→ℕ) :
    Measure.pi (fun i=>mu (d i))=(Measure.pi (fun _ : Fin n=>unitMeasure)).withDensity
      (fun x=> ∏ i,density (d i) (x i)) := by
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),Measure.restrict_pi_pi]
  rw [TetrahedronTransform.product_integral]
  · simp only [mu,withDensity_apply _ (hs _)]
  · intro i; unfold density; fun_prop

theorem unit_cube_weights {n : ℕ} (d : Fin n→ℕ) (F : (Fin n→ℝ)→ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ x in univ.pi (fun _ : Fin n => Ioo (0:ℝ) 1), (∏ i,density (d i) (x i))*F x)=
      ∫⁻ x,F x ∂Measure.pi (fun i=>mu (d i)) := by
  have hW : Measurable (fun x : Fin n→ℝ => ∏ i,density (d i) (x i)) :=
    Finset.measurable_prod _ (fun i _=> by unfold density; fun_prop)
  rw [product_density,lintegral_withDensity_eq_lintegral_mul _ hW hF]
  change (∫⁻ x, _ ∂(Measure.pi (fun _ : Fin n=>(volume : Measure ℝ))).restrict _)=_
  rw [Measure.restrict_pi_pi]
  rfl
end TetrahedronWeights

namespace TetrahedronWeights
open MeasureTheory Real Set TetrahedronQuadrature
open scoped ENNReal
private noncomputable def normNode (n : ℕ) : ℝ := (n:ℝ)/denominator
private lemma norm_nonneg (n : ℕ) : 0≤normNode n := by unfold normNode; positivity
private noncomputable def atoms : List Node→Measure ℝ
  | [] => 0
  | (k,w)::ls => (ENNReal.ofReal (normNode w)) • Measure.dirac (Real.sqrt (normNode k)) + atoms ls
private instance finiteAtoms (ls : List Node) : IsFiniteMeasure (atoms ls) := by
  induction ls with
  | nil=>change IsFiniteMeasure (0:Measure ℝ); infer_instance
  | cons a l ih=>
    rcases a with ⟨k,w⟩
    change IsFiniteMeasure ((ENNReal.ofReal (normNode w)) • Measure.dirac (Real.sqrt (normNode k)) + atoms l)
    constructor
    simp [Measure.add_apply,Measure.smul_apply,lt_top_iff_ne_top,(measure_ne_top (atoms l) univ)]
private noncomputable def nu (d : ℕ) := atoms (rows d)
private instance (d : ℕ) : IsFiniteMeasure (nu d) := finiteAtoms _

private lemma eval_nf (ls : List Node) (F : ℝ→ℝ) (hn : ∀x,0≤F x) : 0≤nodeEval ls F := by
  unfold nodeEval
  apply List.sum_nonneg
  intro a ha
  obtain ⟨v,_,rfl⟩:=List.mem_map.mp ha
  exact mul_nonneg (norm_nonneg _) (hn _)

private lemma atoms_square (ls : List Node) (F : ℝ→ℝ) (hn : ∀x,0≤F x) :
    (∫⁻ t,ENNReal.ofReal (F (t^2)) ∂atoms ls)=ENNReal.ofReal (nodeEval ls F) := by
  induction ls with
  | nil=>simp [atoms,nodeEval]
  | cons a l ih=>
    rcases a with ⟨k,w⟩
    rw [atoms,lintegral_add_measure,lintegral_smul_measure,lintegral_dirac,Real.sq_sqrt (norm_nonneg _),ih]
    change _=ENNReal.ofReal ((normNode w)*F (normNode k)+nodeEval l F)
    rw [ENNReal.ofReal_add (mul_nonneg (norm_nonneg _) (hn _)) (eval_nf _ F hn),ENNReal.ofReal_mul (norm_nonneg _)]
    rfl

private lemma actual_interval (d : ℕ) (F : ℝ→ℝ) (hc : Continuous F) (hn : ∀x,0≤F x) :
    (∫⁻ t, ENNReal.ofReal (F (t^2)) ∂mu d)=ENNReal.ofReal (∫ w in (0:ℝ)..1,2*w^(d+1)*F (w^2)) := by
  rw [mu,lintegral_withDensity_eq_lintegral_mul _ (show Measurable (density d) by unfold density; fun_prop)
    (show Measurable (fun t : ℝ=>ENNReal.ofReal (F (t^2))) by fun_prop)]
  rw [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo]
  let g (t : ℝ):=2*t^(d+1)*F (t^2)
  have hco : Continuous g := by unfold g; fun_prop
  have hnn : ∀ᵐ t ∂unitMeasure,0≤g t := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=(0:ℝ)) (b:=1))] with t ht
    exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ht.1.le _)) (hn _)
  have hi : Integrable g unitMeasure := hco.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  rw [show (∫ w in Ioo (0:ℝ) 1,2*w^(d+1)*F (w^2))=∫ w,g w ∂unitMeasure from rfl,
      ofReal_integral_eq_lintegral_ofReal hi hnn]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro w hw
  dsimp only [Pi.mul_apply,density,g]
  rw [ENNReal.ofReal_mul (mul_nonneg (by norm_num) (pow_nonneg hw.1.le _))]
end TetrahedronWeights

namespace TetrahedronWeights
open MeasureTheory TetrahedronQuadrature Set
open scoped ENNReal
private noncomputable def tensorValue : {n : ℕ}→(Fin n→ℕ)→((Fin n→ℝ)→ℝ)→ℝ
  | 0,_,F=> F Fin.elim0
  | n+1,d,F=> nodeEval (rows (d 0)) (fun a=> tensorValue (fun j : Fin n=>d j.succ) (fun y=>F (Fin.cons a y)))
private theorem tensor_nonnegative {n : ℕ} (d : Fin n→ℕ) (F : (Fin n→ℝ)→ℝ) (h : ∀y,0≤F y) :
    0≤tensorValue d F := by
  induction n with
  | zero=>exact h _
  | succ n ih=>exact eval_nf _ _ (fun a=>ih _ _ (fun y=>h _))
private lemma split_first {n : ℕ} (measures : Fin (n+1)→Measure ℝ) [∀ i,SigmaFinite (measures i)]
    (G : (Fin (n+1)→ℝ)→ℝ≥0∞) (hg : Measurable G) :
    (∫⁻ x,G x ∂Measure.pi measures)=∫⁻ t,∫⁻ v,G (Fin.cons t v) ∂Measure.pi (fun j=>measures j.succ) ∂measures 0 := by
  let E := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm
  have hm := (measurePreserving_piFinSuccAbove measures 0).symm
  rw [←hm.lintegral_comp_emb E.measurableEmbedding]
  rw [lintegral_prod (fun z=>G (E z)) (hg.comp E.measurable).aemeasurable]
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,Fin.insertNth_zero,Fin.zero_succAbove,Equiv.coe_fn_mk,cast_eq,E]

private theorem pi_atomic_tensor {n : ℕ} (d : Fin n→ℕ) (F : (Fin n→ℝ)→ℝ) (hF : Measurable F) (hn : ∀x,0≤F x) :
    (∫⁻ w,ENNReal.ofReal (F (fun i=>w i^2)) ∂Measure.pi (fun i=>nu (d i)))=ENNReal.ofReal (tensorValue d F) := by
  induction n with
  | zero=>
    have h (w : Fin 0→ℝ) : (fun i=>w i^2)=Fin.elim0 := funext (fun j => j.elim0)
    simp [h,tensorValue]
  | succ n ih=>
    rw [split_first _ _ (by fun_prop)]
    have he (t : ℝ) (v : Fin n→ℝ) : (fun i=> (Fin.cons t v : Fin (n+1)→ℝ) i^2)=Fin.cons (t^2) (fun j=>v j^2) :=
      funext (Fin.cases (by simp) (fun k=>by simp))
    simp_rw [he]
    have hi (a : ℝ) := ih (fun j=>d j.succ) (fun v=>F (Fin.cons a v)) (by fun_prop) (fun v=>hn _)
    simp_rw [hi]
    exact atoms_square _ _ (fun a=>tensor_nonnegative _ _ (fun y=>hn _))
end TetrahedronWeights



/-!
# Coordinatewise upper quadrature on a product measure

Hrishikesh Huilgolkar. The one-dimensional Radau bounds may be applied
successively, even though no joint mixed-derivative test has been imposed.
-/
namespace TetrahedronProduct
open MeasureTheory
open scoped ENNReal

private lemma split {n : ℕ} {X : Type*} [MeasurableSpace X]
    (μ : Fin (n+1) → Measure X) [∀ i, SigmaFinite (μ i)]
    (i : Fin (n+1)) (F : (Fin (n+1) → X) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ x, F x ∂Measure.pi μ) =
      ∫⁻ y, ∫⁻ t, F (i.insertNth t y) ∂μ i ∂Measure.pi (fun j => μ (i.succAbove j)) := by
  let E := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => X) i).symm
  have hm := (measurePreserving_piFinSuccAbove μ i).symm
  rw [←hm.lintegral_comp_emb E.measurableEmbedding]
  exact lintegral_prod_symm' (fun z => F (E z)) (hF.comp E.measurable)

/-- A separate one-dimensional integral comparison in every coordinate
implies the corresponding product integral comparison. The underlying
space can be the closed unit interval, including the zero Radau node. -/
theorem iterated_bound {n : ℕ} {X : Type*} [MeasurableSpace X]
    (μ ν : Fin (n+1) → Measure X) [∀ i, IsFiniteMeasure (μ i)] [∀ i, IsFiniteMeasure (ν i)]
    (F : (Fin (n+1) → X) → ℝ≥0∞) (hF : Measurable F)
    (h : ∀ (i : Fin (n+1)) (y : Fin n → X),
      (∫⁻ t, F (i.insertNth t y) ∂μ i) ≤ ∫⁻ t, F (i.insertNth t y) ∂ν i) :
    (∫⁻ x, F x ∂Measure.pi μ) ≤ ∫⁻ x, F x ∂Measure.pi ν := by
  classical
  let K (s : Finset (Fin (n+1))) (i : Fin (n+1)) := if i∈s then ν i else μ i
  have hK (s : Finset (Fin (n+1))) (i : Fin (n+1)) : IsFiniteMeasure (K s i) := by
    unfold K
    split <;> infer_instance
  have general (s : Finset (Fin (n+1))) :
      (∫⁻ x, F x ∂Measure.pi μ) ≤ ∫⁻ x, F x ∂Measure.pi (K s) := by
    induction s using Finset.induction_on with
    | empty => simp [K]
    | insert i s hi ih =>
      apply ih.trans
      rw [split (K s) i _ hF,split (K (insert i s)) i _ hF]
      have he : (fun j => K (insert i s) (i.succAbove j))=
          (fun j => K s (i.succAbove j)) := by
        funext j
        simp [K,Fin.succAbove_ne]
      rw [he]
      apply lintegral_mono
      intro y
      simpa [K,hi] using h i y
  simpa [K] using general Finset.univ

end TetrahedronProduct


namespace TetrahedronWeights
open TetrahedronSectors TetrahedronQuadrature MeasureTheory Set
open scoped ENNReal
private def squareArgs {n : ℕ} (x : Fin n→ℝ) := fun i=>x i^2
private def sectionArgs (j : Fin 5) (y : Fin 4→ℝ) : Fin 5→ℝ := j.insertNth 0 (squareArgs y)
private lemma sectionEq (j : Fin 5) (y : Fin 4→ℝ) (t : ℝ) :
    squareArgs (j.insertNth t y : Fin 5→ℝ)=Function.update (sectionArgs j y) j (t^2) := by
  funext i
  refine j.succAboveCases ?_ (fun k=>?_) i
  · simp [squareArgs]
  · simp [squareArgs,sectionArgs]
private lemma section_nonneg (j : Fin 5) (y : Fin 4→ℝ) (i : Fin 5) : 0 ≤ sectionArgs j y i := by
  refine j.succAboveCases ?_ (fun k=>?_) i
  · simp [sectionArgs]
  · simpa [sectionArgs,squareArgs] using sq_nonneg (y k)

theorem actual_product_upper (o : Equiv.Perm (Fin 6)) {code : ℕ}
    (hr : (code,orderList o)∈representatives) (ds : Fin 5→ℕ) (hd : ∀ i,ds i∈exponents) :
    (∫⁻ w,ENNReal.ofReal (safeK (orderList o) (squareArgs w)) ∂Measure.pi (fun i=>mu (ds i))) ≤
      ENNReal.ofReal (tensorValue ds (safeK (orderList o))) := by
  rw [←pi_atomic_tensor _ _ (safeContinuous _).measurable (safe_nonnegative _)]
  apply TetrahedronProduct.iterated_bound
  · exact ENNReal.measurable_ofReal.comp ((safeContinuous _).measurable.comp (by unfold squareArgs; fun_prop))
  · intro j y
    simp_rw [sectionEq]
    let f (t : ℝ) := safeK (orderList o) (Function.update (sectionArgs j y) j t)
    have hc : Continuous f := (safeContinuous _).comp (continuous_const.update _ continuous_id)
    have hn (v : ℝ) : 0≤f v := safe_nonnegative _ _
    change (∫⁻ t,ENNReal.ofReal (f (t^2)) ∂mu (ds j)) ≤ ∫⁻ t,ENNReal.ofReal (f (t^2)) ∂atoms (rows (ds j))
    rw [actual_interval _ f hc hn,atoms_square _ f hn]
    exact ENNReal.ofReal_le_ofReal (closed_slice_bound o hr (hd j) j _ (section_nonneg j y))
end TetrahedronWeights

namespace TetrahedronSectorIdentity
open TetrahedronSectors TetrahedronQuadrature
abbrev Five := ℕ × ℕ × ℕ × ℕ × ℕ
def degreeVec (o : List ℕ) (t : Triple) : Five :=
  (expAt t 1-minimum o 1,expAt t 2-minimum o 2,expAt t 3-minimum o 3,
   expAt t 4-minimum o 4,expAt t 5-minimum o 5)
def degrees (o : List ℕ) := (terms o).map (degreeVec o)
def packedTerm (B x y z t s : ℕ) (m : Five) :=
  x^m.1*B^(1-m.1)*y^m.2.1*B^(2-m.2.1)*z^m.2.2.1*B^(3-m.2.2.1)*
    t^m.2.2.2.1*B^(2-m.2.2.2.1)*s^m.2.2.2.2*B^(1-m.2.2.2.2)
def table : List (List Five) := [
[(0,0,0,0,0),(0,0,0,1,0),(0,0,0,1,1),(0,1,0,0,0),(0,1,0,1,0),(0,1,0,1,1),(0,1,1,1,1),(0,1,1,2,1),(1,1,0,0,0),(1,1,0,1,0),(1,1,0,1,1),(1,1,1,1,0),(1,1,1,2,1),(1,2,1,1,0),(1,2,1,1,1),(1,2,2,2,1)],
[(0,0,0,0,0),(0,0,0,1,0),(0,0,0,1,1),(0,1,0,0,0),(0,1,0,1,0),(0,1,0,1,1),(0,1,1,1,0),(0,1,1,2,1),(1,1,0,0,0),(1,1,0,1,0),(1,1,0,1,1),(1,1,1,1,1),(1,1,1,2,1),(1,2,1,1,0),(1,2,1,1,1),(1,2,2,2,1)],
[(0,0,0,0,0),(0,0,0,1,0),(0,0,0,1,1),(0,1,0,0,0),(0,1,0,1,0),(0,1,0,1,1),(0,1,1,1,1),(0,1,1,2,1),(1,1,0,0,0),(1,1,0,1,0),(1,1,0,1,1),(1,1,1,1,0),(1,1,1,1,1),(1,2,1,1,0),(1,2,1,2,1),(1,2,2,2,1)],
[(0,0,0,0,0),(0,0,0,1,0),(0,0,0,1,1),(0,1,0,0,0),(0,1,0,1,0),(0,1,0,1,1),(0,1,1,1,0),(0,1,1,2,1),(1,1,0,0,0),(1,1,0,1,0),(1,1,0,1,1),(1,1,1,1,0),(1,1,1,1,1),(1,2,1,1,1),(1,2,1,2,1),(1,2,2,2,1)],
[(0,0,0,0,0),(0,0,0,1,0),(0,0,0,1,1),(0,1,0,0,0),(0,1,0,1,0),(0,1,0,1,1),(0,1,1,1,0),(0,1,1,1,1),(1,1,0,0,0),(1,1,0,1,0),(1,1,0,1,1),(1,1,1,1,1),(1,1,1,2,1),(1,2,1,1,0),(1,2,1,2,1),(1,2,2,2,1)],
[(0,0,0,0,0),(0,0,0,1,0),(0,0,0,1,1),(0,1,0,0,0),(0,1,0,1,0),(0,1,0,1,1),(0,1,1,1,0),(0,1,1,1,1),(1,1,0,0,0),(1,1,0,1,0),(1,1,0,1,1),(1,1,1,1,0),(1,1,1,2,1),(1,2,1,1,1),(1,2,1,2,1),(1,2,2,2,1)],
[(0,0,0,0,0),(0,0,1,1,0),(0,0,1,1,1),(0,1,1,0,0),(0,1,1,1,1),(0,1,2,1,0),(0,1,2,1,1),(0,1,2,2,1),(1,1,1,0,0),(1,1,1,1,0),(1,1,2,1,0),(1,1,2,1,1),(1,1,2,2,1),(1,2,2,1,0),(1,2,2,1,1),(1,2,2,2,1)],
[(0,0,0,0,0),(0,0,1,1,0),(0,0,1,1,1),(0,1,1,0,0),(0,1,1,1,0),(0,1,2,1,0),(0,1,2,1,1),(0,1,2,2,1),(1,1,1,0,0),(1,1,1,1,1),(1,1,2,1,0),(1,1,2,1,1),(1,1,2,2,1),(1,2,2,1,0),(1,2,2,1,1),(1,2,2,2,1)],
[(0,0,0,0,0),(0,0,1,0,0),(0,0,1,1,1),(0,1,1,1,0),(0,1,1,1,1),(0,1,2,1,0),(0,1,2,1,1),(0,1,2,2,1),(1,1,1,0,0),(1,1,1,1,0),(1,1,2,1,0),(1,1,2,1,1),(1,1,2,2,1),(1,2,2,1,0),(1,2,2,1,1),(1,2,2,2,1)],
[(0,0,0,0,0),(0,0,1,0,0),(0,0,1,1,0),(0,1,1,1,0),(0,1,1,1,1),(0,1,2,1,0),(0,1,2,1,1),(0,1,2,2,1),(1,1,1,0,0),(1,1,1,1,1),(1,1,2,1,0),(1,1,2,1,1),(1,1,2,2,1),(1,2,2,1,0),(1,2,2,1,1),(1,2,2,2,1)],
[(0,0,0,0,0),(0,0,1,0,0),(0,0,1,1,1),(0,1,1,0,0),(0,1,1,1,0),(0,1,2,1,0),(0,1,2,1,1),(0,1,2,2,1),(1,1,1,1,0),(1,1,1,1,1),(1,1,2,1,0),(1,1,2,1,1),(1,1,2,2,1),(1,2,2,1,0),(1,2,2,1,1),(1,2,2,2,1)],
[(0,0,0,0,0),(0,0,1,0,0),(0,0,1,1,0),(0,1,1,0,0),(0,1,1,1,1),(0,1,2,1,0),(0,1,2,1,1),(0,1,2,2,1),(1,1,1,1,0),(1,1,1,1,1),(1,1,2,1,0),(1,1,2,1,1),(1,1,2,2,1),(1,2,2,1,0),(1,2,2,1,1),(1,2,2,2,1)],
[(0,0,0,0,0),(0,0,1,1,0),(0,0,1,1,1),(0,1,1,0,0),(0,1,1,1,1),(0,1,2,1,0),(0,1,2,1,1),(0,1,2,2,1),(1,1,1,0,0),(1,1,1,1,0),(1,1,1,1,1),(1,1,2,1,0),(1,1,2,1,1),(1,2,2,1,0),(1,2,2,2,1),(1,2,3,2,1)],
[(0,0,0,0,0),(0,0,1,1,0),(0,0,1,1,1),(0,1,1,0,0),(0,1,1,1,0),(0,1,2,1,0),(0,1,2,1,1),(0,1,2,2,1),(1,1,1,0,0),(1,1,1,1,0),(1,1,1,1,1),(1,1,2,1,0),(1,1,2,1,1),(1,2,2,1,1),(1,2,2,2,1),(1,2,3,2,1)],
[(0,0,0,0,0),(0,0,1,0,0),(0,0,1,1,1),(0,1,1,1,0),(0,1,1,1,1),(0,1,2,1,0),(0,1,2,1,1),(0,1,2,2,1),(1,1,1,0,0),(1,1,1,1,0),(1,1,1,1,1),(1,1,2,1,0),(1,1,2,2,1),(1,2,2,1,0),(1,2,2,1,1),(1,2,3,2,1)],
[(0,0,0,0,0),(0,0,1,0,0),(0,0,1,1,0),(0,1,1,1,0),(0,1,1,1,1),(0,1,2,1,0),(0,1,2,1,1),(0,1,2,2,1),(1,1,1,0,0),(1,1,1,1,0),(1,1,1,1,1),(1,1,2,1,1),(1,1,2,2,1),(1,2,2,1,0),(1,2,2,1,1),(1,2,3,2,1)],
[(0,0,0,0,0),(0,0,1,0,0),(0,0,1,1,1),(0,1,1,0,0),(0,1,1,1,0),(0,1,2,1,0),(0,1,2,1,1),(0,1,2,2,1),(1,1,1,0,0),(1,1,1,1,0),(1,1,1,1,1),(1,1,2,1,0),(1,1,2,2,1),(1,2,2,1,1),(1,2,2,2,1),(1,2,3,2,1)],
[(0,0,0,0,0),(0,0,1,0,0),(0,0,1,1,0),(0,1,1,0,0),(0,1,1,1,1),(0,1,2,1,0),(0,1,2,1,1),(0,1,2,2,1),(1,1,1,0,0),(1,1,1,1,0),(1,1,1,1,1),(1,1,2,1,1),(1,1,2,2,1),(1,2,2,1,0),(1,2,2,2,1),(1,2,3,2,1)],
[(0,0,0,0,0),(0,0,1,1,0),(0,0,1,1,1),(0,1,1,0,0),(0,1,1,1,0),(0,1,1,1,1),(0,1,2,1,0),(0,1,2,1,1),(1,1,1,0,0),(1,1,1,1,1),(1,1,2,1,0),(1,1,2,1,1),(1,1,2,2,1),(1,2,2,1,0),(1,2,2,2,1),(1,2,3,2,1)],
[(0,0,0,0,0),(0,0,1,1,0),(0,0,1,1,1),(0,1,1,0,0),(0,1,1,1,0),(0,1,1,1,1),(0,1,2,1,0),(0,1,2,1,1),(1,1,1,0,0),(1,1,1,1,0),(1,1,2,1,0),(1,1,2,1,1),(1,1,2,2,1),(1,2,2,1,1),(1,2,2,2,1),(1,2,3,2,1)],
[(0,0,0,0,0),(0,0,1,0,0),(0,0,1,1,1),(0,1,1,0,0),(0,1,1,1,0),(0,1,1,1,1),(0,1,2,1,0),(0,1,2,2,1),(1,1,1,1,0),(1,1,1,1,1),(1,1,2,1,0),(1,1,2,1,1),(1,1,2,2,1),(1,2,2,1,0),(1,2,2,1,1),(1,2,3,2,1)],
[(0,0,0,0,0),(0,0,1,0,0),(0,0,1,1,0),(0,1,1,0,0),(0,1,1,1,0),(0,1,1,1,1),(0,1,2,1,1),(0,1,2,2,1),(1,1,1,1,0),(1,1,1,1,1),(1,1,2,1,0),(1,1,2,1,1),(1,1,2,2,1),(1,2,2,1,0),(1,2,2,1,1),(1,2,3,2,1)],
[(0,0,0,0,0),(0,0,1,0,0),(0,0,1,1,1),(0,1,1,0,0),(0,1,1,1,0),(0,1,1,1,1),(0,1,2,1,0),(0,1,2,2,1),(1,1,1,0,0),(1,1,1,1,0),(1,1,2,1,0),(1,1,2,1,1),(1,1,2,2,1),(1,2,2,1,1),(1,2,2,2,1),(1,2,3,2,1)],
[(0,0,0,0,0),(0,0,1,0,0),(0,0,1,1,0),(0,1,1,0,0),(0,1,1,1,0),(0,1,1,1,1),(0,1,2,1,1),(0,1,2,2,1),(1,1,1,0,0),(1,1,1,1,1),(1,1,2,1,0),(1,1,2,1,1),(1,1,2,2,1),(1,2,2,1,0),(1,2,2,2,1),(1,2,3,2,1)],
[(0,0,0,0,0),(0,0,1,0,0),(0,0,1,1,0),(0,0,1,1,1),(0,1,1,1,0),(0,1,1,1,1),(0,1,2,1,0),(0,1,2,1,1),(1,1,1,0,0),(1,1,1,1,1),(1,1,2,1,0),(1,1,2,2,1),(1,2,2,1,0),(1,2,2,1,1),(1,2,2,2,1),(1,2,3,2,1)],
[(0,0,0,0,0),(0,0,1,0,0),(0,0,1,1,0),(0,0,1,1,1),(0,1,1,1,0),(0,1,1,1,1),(0,1,2,1,0),(0,1,2,1,1),(1,1,1,0,0),(1,1,1,1,0),(1,1,2,1,1),(1,1,2,2,1),(1,2,2,1,0),(1,2,2,1,1),(1,2,2,2,1),(1,2,3,2,1)],
[(0,0,0,0,0),(0,0,1,0,0),(0,0,1,1,0),(0,0,1,1,1),(0,1,1,0,0),(0,1,1,1,1),(0,1,2,1,0),(0,1,2,2,1),(1,1,1,1,0),(1,1,1,1,1),(1,1,2,1,0),(1,1,2,1,1),(1,2,2,1,0),(1,2,2,1,1),(1,2,2,2,1),(1,2,3,2,1)],
[(0,0,0,0,0),(0,0,1,0,0),(0,0,1,1,0),(0,0,1,1,1),(0,1,1,0,0),(0,1,1,1,0),(0,1,2,1,1),(0,1,2,2,1),(1,1,1,1,0),(1,1,1,1,1),(1,1,2,1,0),(1,1,2,1,1),(1,2,2,1,0),(1,2,2,1,1),(1,2,2,2,1),(1,2,3,2,1)],
[(0,0,0,0,0),(0,0,1,0,0),(0,0,1,1,0),(0,0,1,1,1),(0,1,1,0,0),(0,1,1,1,1),(0,1,2,1,0),(0,1,2,2,1),(1,1,1,0,0),(1,1,1,1,0),(1,1,2,1,1),(1,1,2,2,1),(1,2,2,1,0),(1,2,2,1,1),(1,2,2,2,1),(1,2,3,2,1)],
[(0,0,0,0,0),(0,0,1,0,0),(0,0,1,1,0),(0,0,1,1,1),(0,1,1,0,0),(0,1,1,1,0),(0,1,2,1,1),(0,1,2,2,1),(1,1,1,0,0),(1,1,1,1,1),(1,1,2,1,0),(1,1,2,2,1),(1,2,2,1,0),(1,2,2,1,1),(1,2,2,2,1),(1,2,3,2,1)]]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 20000 in
theorem tree_coefficients : representatives.map (fun p => degrees p.2)=table := by decide +kernel


end TetrahedronSectorIdentity
namespace TetrahedronSectorIdentity
open TetrahedronSectors TetrahedronQuadrature
abbrev SixDegree := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
inductive Expr where
  | var (i : Fin 6)
  | add (u v : Expr)
  | mul (u v : Expr)
deriving Repr
private def singleDegree (i : Fin 6) : SixDegree :=
  ![(1,0,0,0,0,0),(0,1,0,0,0,0),(0,0,1,0,0,0),(0,0,0,1,0,0),(0,0,0,0,1,0),(0,0,0,0,0,1)] i
private def addDegree (u v : SixDegree) : SixDegree :=
  (u.1+v.1,u.2.1+v.2.1,u.2.2.1+v.2.2.1,u.2.2.2.1+v.2.2.2.1,
    u.2.2.2.2.1+v.2.2.2.2.1,u.2.2.2.2.2+v.2.2.2.2.2)
private def polyEval (B x y z t s : ℕ) (m : SixDegree) :=
  B^m.1*x^m.2.1*y^m.2.2.1*z^m.2.2.2.1*t^m.2.2.2.2.1*s^m.2.2.2.2.2
private def addBox (m : Five) : SixDegree :=
  ((1-m.1)+(2-m.2.1)+(3-m.2.2.1)+(2-m.2.2.2.1)+(1-m.2.2.2.2),m)
private theorem padded (B x y z t s : ℕ) (m : Five) :
    polyEval B x y z t s (addBox m)=packedTerm B x y z t s m := by
  simp only [polyEval,addBox,packedTerm,pow_add]
  ac_rfl
private theorem multiply (B x y z t s : ℕ) (u v : SixDegree) :
    polyEval B x y z t s (addDegree u v)=polyEval B x y z t s u*polyEval B x y z t s v := by
  simp only [polyEval,addDegree,pow_add]
  ac_rfl
private def canon : Expr→List SixDegree
  | .var i => [singleDegree i]
  | .add u v => canon u ++ canon v
  | .mul u v => (canon u).flatMap fun k => (canon v).map (addDegree k)
private def interpret (B x y z t s : ℕ) : Expr→ℕ
  | .var i => ![B,x,y,z,t,s] i
  | .add u v => interpret B x y z t s u+interpret B x y z t s v
  | .mul u v => interpret B x y z t s u*interpret B x y z t s v
private theorem cumul (B x y z t s : ℕ) (u : Expr) :
    ((canon u).map (polyEval B x y z t s)).sum = interpret B x y z t s u := by
  let ev:=polyEval B x y z t s
  have inner (a : SixDegree) (l : List SixDegree) :
      ((l.map (addDegree a)).map ev).sum=ev a*(l.map ev).sum := by
    induction l with
    | nil => simp
    | cons v l ih =>
      simp only [List.map_cons,List.sum_cons,ih,Nat.mul_add]
      rw [show ev (addDegree a v)=ev a*ev v from multiply ..]
  have outer (k l : List SixDegree) :
      ((k.flatMap fun a=>l.map (addDegree a)).map ev).sum=(k.map ev).sum*(l.map ev).sum := by
    induction k with
    | nil => simp
    | cons a k ih => simp only [List.flatMap_cons,List.map_append,List.sum_append,inner,ih,List.map_cons,List.sum_cons,Nat.add_mul]
  induction u with
  | var i => fin_cases i <;> simp [canon,singleDegree,polyEval,interpret]
  | add u v hu hv => simp [canon,interpret,hu,hv]
  | mul u v hu hv => exact (outer _ _).trans (congrArg₂ _ hu hv)

private def insertBy {α : Type*} (le : α → α → Bool) (a : α) : List α → List α
  | [] => [a]
  | b::l => if le a b then a::b::l else b::insertBy le a l
private def sortBy {α : Type*} (le : α → α → Bool) (l : List α) := l.foldr (insertBy le) []
private theorem permInsert {α : Type*} (le : α → α → Bool) (a : α) (l : List α) :
    (insertBy le a l).Perm (a::l) := by
  induction l with
  | nil => exact .refl _
  | cons b l ih =>
    rw [insertBy]
    split
    · exact .refl _
    · exact (ih.cons b).trans (.swap _ _ _)
private theorem permSort {α : Type*} (le : α → α → Bool) (l : List α) : (sortBy le l).Perm l := by
  induction l with
  | nil => exact .refl _
  | cons a l ih => exact (permInsert le a _).trans (ih.cons a)
private def prio (m : SixDegree) := (((((m.1*4+m.2.1)*4+m.2.2.1)*4+m.2.2.2.1)*4+m.2.2.2.2.1)*4+m.2.2.2.2.2)
private def sortDegrees := sortBy (fun u v => decide (prio u≤prio v))
private theorem verified (ex : Expr) (row : List Five)
    (h : sortDegrees (canon ex)=sortDegrees (row.map addBox)) (B x y z t s : ℕ) :
    interpret B x y z t s ex=(row.map (packedTerm B x y z t s)).sum := by
  have hp : (canon ex).Perm (row.map addBox) := by
    apply (permSort _ _).symm.trans
    change (sortDegrees (canon ex)).Perm _
    rw [h]
    exact permSort _ _
  rw [←cumul]
  simpa [List.map_map,Function.comp_def,padded] using (hp.map (polyEval B x y z t s)).sum_eq



set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private def expression0 : Expr := (.add (.mul (.add (.mul (.var 0) (.add (.mul (.mul (.var 0) (.var 0)) (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.add (.mul (.var 0) (.var 0)) (.mul (.var 4) (.var 0))))) (.mul (.mul (.var 2) (.var 0)) (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.add (.mul (.var 0) (.var 0)) (.mul (.var 4) (.var 0))))))) (.mul (.var 1) (.add (.mul (.mul (.var 2) (.var 0)) (.add (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.add (.mul (.var 0) (.var 0)) (.mul (.var 4) (.var 0)))) (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.mul (.var 4) (.var 0))))) (.mul (.mul (.var 2) (.var 2)) (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.mul (.var 4) (.var 0))))))) (.var 0)) (.mul (.add (.mul (.var 0) (.add (.mul (.mul (.var 0) (.var 0)) (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.mul (.var 4) (.var 0)))) (.mul (.mul (.var 2) (.var 0)) (.add (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.mul (.var 4) (.var 0))) (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.add (.mul (.var 4) (.var 0)) (.mul (.var 4) (.var 4)))))))) (.mul (.var 1) (.add (.mul (.mul (.var 2) (.var 0)) (.add (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.mul (.var 4) (.var 0))) (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.mul (.var 4) (.var 4))))) (.mul (.mul (.var 2) (.var 2)) (.add (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.mul (.var 4) (.var 0))) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.mul (.var 4) (.var 4)))))))) (.var 5)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem numerator0 (x y z t s : ℕ) :
    (s0 x y z t).1*denominator+(s0 x y z t).2*s =
    (([(0,0,0,0,0),(0,0,0,1,0),(0,0,0,1,1),(0,1,0,0,0),(0,1,0,1,0),(0,1,0,1,1),(0,1,1,1,1),(0,1,1,2,1),(1,1,0,0,0),(1,1,0,1,0),(1,1,0,1,1),(1,1,1,1,0),(1,1,1,2,1),(1,2,1,1,0),(1,2,1,1,1),(1,2,2,2,1)] : List Five).map (packedTerm denominator x y z t s)).sum := by
  change interpret denominator x y z t s expression0=_
  apply verified
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private def expression1 : Expr := (.add (.mul (.add (.mul (.var 0) (.add (.mul (.mul (.var 0) (.var 0)) (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.add (.mul (.var 0) (.var 0)) (.mul (.var 4) (.var 0))))) (.mul (.mul (.var 2) (.var 0)) (.add (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.add (.mul (.var 0) (.var 0)) (.mul (.var 4) (.var 0)))) (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.mul (.var 4) (.var 0))))))) (.mul (.var 1) (.add (.mul (.mul (.var 2) (.var 0)) (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.add (.mul (.var 0) (.var 0)) (.mul (.var 4) (.var 0))))) (.mul (.mul (.var 2) (.var 2)) (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.mul (.var 4) (.var 0))))))) (.var 0)) (.mul (.add (.mul (.var 0) (.add (.mul (.mul (.var 0) (.var 0)) (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.mul (.var 4) (.var 0)))) (.mul (.mul (.var 2) (.var 0)) (.add (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.mul (.var 4) (.var 0))) (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.mul (.var 4) (.var 4))))))) (.mul (.var 1) (.add (.mul (.mul (.var 2) (.var 0)) (.add (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.mul (.var 4) (.var 0))) (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.add (.mul (.var 4) (.var 0)) (.mul (.var 4) (.var 4)))))) (.mul (.mul (.var 2) (.var 2)) (.add (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.mul (.var 4) (.var 0))) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.mul (.var 4) (.var 4)))))))) (.var 5)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem numerator1 (x y z t s : ℕ) :
    (s1 x y z t).1*denominator+(s1 x y z t).2*s =
    (([(0,0,0,0,0),(0,0,0,1,0),(0,0,0,1,1),(0,1,0,0,0),(0,1,0,1,0),(0,1,0,1,1),(0,1,1,1,0),(0,1,1,2,1),(1,1,0,0,0),(1,1,0,1,0),(1,1,0,1,1),(1,1,1,1,1),(1,1,1,2,1),(1,2,1,1,0),(1,2,1,1,1),(1,2,2,2,1)] : List Five).map (packedTerm denominator x y z t s)).sum := by
  change interpret denominator x y z t s expression1=_
  apply verified
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private def expression2 : Expr := (.add (.mul (.add (.mul (.var 0) (.add (.mul (.mul (.var 0) (.var 0)) (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.add (.mul (.var 0) (.var 0)) (.mul (.var 4) (.var 0))))) (.mul (.mul (.var 2) (.var 0)) (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.add (.mul (.var 0) (.var 0)) (.mul (.var 4) (.var 0))))))) (.mul (.var 1) (.add (.mul (.mul (.var 2) (.var 0)) (.add (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.add (.mul (.var 0) (.var 0)) (.mul (.var 4) (.var 0)))) (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.mul (.var 4) (.var 0))))) (.mul (.mul (.var 2) (.var 2)) (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.mul (.var 4) (.var 0))))))) (.var 0)) (.mul (.add (.mul (.var 0) (.add (.mul (.mul (.var 0) (.var 0)) (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.mul (.var 4) (.var 0)))) (.mul (.mul (.var 2) (.var 0)) (.add (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.mul (.var 4) (.var 0))) (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.add (.mul (.var 4) (.var 0)) (.mul (.var 4) (.var 4)))))))) (.mul (.var 1) (.add (.mul (.mul (.var 2) (.var 0)) (.add (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.mul (.var 4) (.var 0))) (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.mul (.var 4) (.var 0))))) (.mul (.mul (.var 2) (.var 2)) (.add (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.mul (.var 4) (.var 4))) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.mul (.var 4) (.var 4)))))))) (.var 5)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem numerator2 (x y z t s : ℕ) :
    (s2 x y z t).1*denominator+(s2 x y z t).2*s =
    (([(0,0,0,0,0),(0,0,0,1,0),(0,0,0,1,1),(0,1,0,0,0),(0,1,0,1,0),(0,1,0,1,1),(0,1,1,1,1),(0,1,1,2,1),(1,1,0,0,0),(1,1,0,1,0),(1,1,0,1,1),(1,1,1,1,0),(1,1,1,1,1),(1,2,1,1,0),(1,2,1,2,1),(1,2,2,2,1)] : List Five).map (packedTerm denominator x y z t s)).sum := by
  change interpret denominator x y z t s expression2=_
  apply verified
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private def expression3 : Expr := (.add (.mul (.add (.mul (.var 0) (.add (.mul (.mul (.var 0) (.var 0)) (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.add (.mul (.var 0) (.var 0)) (.mul (.var 4) (.var 0))))) (.mul (.mul (.var 2) (.var 0)) (.add (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.add (.mul (.var 0) (.var 0)) (.mul (.var 4) (.var 0)))) (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.mul (.var 4) (.var 0))))))) (.mul (.var 1) (.mul (.mul (.var 2) (.var 0)) (.add (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.add (.mul (.var 0) (.var 0)) (.mul (.var 4) (.var 0)))) (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.mul (.var 4) (.var 0))))))) (.var 0)) (.mul (.add (.mul (.var 0) (.add (.mul (.mul (.var 0) (.var 0)) (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.mul (.var 4) (.var 0)))) (.mul (.mul (.var 2) (.var 0)) (.add (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.mul (.var 4) (.var 0))) (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.mul (.var 4) (.var 4))))))) (.mul (.var 1) (.add (.mul (.mul (.var 2) (.var 0)) (.add (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.mul (.var 4) (.var 0))) (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.mul (.var 4) (.var 0))))) (.mul (.mul (.var 2) (.var 2)) (.add (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.add (.mul (.var 4) (.var 0)) (.mul (.var 4) (.var 4)))) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.mul (.var 4) (.var 4)))))))) (.var 5)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem numerator3 (x y z t s : ℕ) :
    (s3 x y z t).1*denominator+(s3 x y z t).2*s =
    (([(0,0,0,0,0),(0,0,0,1,0),(0,0,0,1,1),(0,1,0,0,0),(0,1,0,1,0),(0,1,0,1,1),(0,1,1,1,0),(0,1,1,2,1),(1,1,0,0,0),(1,1,0,1,0),(1,1,0,1,1),(1,1,1,1,0),(1,1,1,1,1),(1,2,1,1,1),(1,2,1,2,1),(1,2,2,2,1)] : List Five).map (packedTerm denominator x y z t s)).sum := by
  change interpret denominator x y z t s expression3=_
  apply verified
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private def expression4 : Expr := (.add (.mul (.add (.mul (.var 0) (.add (.mul (.mul (.var 0) (.var 0)) (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.add (.mul (.var 0) (.var 0)) (.mul (.var 4) (.var 0))))) (.mul (.mul (.var 2) (.var 0)) (.add (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.add (.mul (.var 0) (.var 0)) (.mul (.var 4) (.var 0)))) (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.mul (.var 4) (.var 0))))))) (.mul (.var 1) (.add (.mul (.mul (.var 2) (.var 0)) (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.add (.mul (.var 0) (.var 0)) (.mul (.var 4) (.var 0))))) (.mul (.mul (.var 2) (.var 2)) (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.mul (.var 4) (.var 0))))))) (.var 0)) (.mul (.add (.mul (.var 0) (.add (.mul (.mul (.var 0) (.var 0)) (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.mul (.var 4) (.var 0)))) (.mul (.mul (.var 2) (.var 0)) (.add (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.mul (.var 4) (.var 0))) (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.mul (.var 4) (.var 0))))))) (.mul (.var 1) (.add (.mul (.mul (.var 2) (.var 0)) (.add (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.mul (.var 4) (.var 0))) (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.add (.mul (.var 4) (.var 0)) (.mul (.var 4) (.var 4)))))) (.mul (.mul (.var 2) (.var 2)) (.add (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.mul (.var 4) (.var 4))) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.mul (.var 4) (.var 4)))))))) (.var 5)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem numerator4 (x y z t s : ℕ) :
    (s4 x y z t).1*denominator+(s4 x y z t).2*s =
    (([(0,0,0,0,0),(0,0,0,1,0),(0,0,0,1,1),(0,1,0,0,0),(0,1,0,1,0),(0,1,0,1,1),(0,1,1,1,0),(0,1,1,1,1),(1,1,0,0,0),(1,1,0,1,0),(1,1,0,1,1),(1,1,1,1,1),(1,1,1,2,1),(1,2,1,1,0),(1,2,1,2,1),(1,2,2,2,1)] : List Five).map (packedTerm denominator x y z t s)).sum := by
  change interpret denominator x y z t s expression4=_
  apply verified
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private def expression5 : Expr := (.add (.mul (.add (.mul (.var 0) (.add (.mul (.mul (.var 0) (.var 0)) (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.add (.mul (.var 0) (.var 0)) (.mul (.var 4) (.var 0))))) (.mul (.mul (.var 2) (.var 0)) (.add (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.add (.mul (.var 0) (.var 0)) (.mul (.var 4) (.var 0)))) (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.mul (.var 4) (.var 0))))))) (.mul (.var 1) (.mul (.mul (.var 2) (.var 0)) (.add (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.add (.mul (.var 0) (.var 0)) (.mul (.var 4) (.var 0)))) (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.mul (.var 4) (.var 0))))))) (.var 0)) (.mul (.add (.mul (.var 0) (.add (.mul (.mul (.var 0) (.var 0)) (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.mul (.var 4) (.var 0)))) (.mul (.mul (.var 2) (.var 0)) (.add (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.mul (.var 4) (.var 0))) (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.mul (.var 4) (.var 0))))))) (.mul (.var 1) (.add (.mul (.mul (.var 2) (.var 0)) (.add (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.mul (.var 4) (.var 0))) (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.mul (.var 4) (.var 4))))) (.mul (.mul (.var 2) (.var 2)) (.add (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.add (.mul (.var 4) (.var 0)) (.mul (.var 4) (.var 4)))) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.mul (.var 4) (.var 4)))))))) (.var 5)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem numerator5 (x y z t s : ℕ) :
    (s5 x y z t).1*denominator+(s5 x y z t).2*s =
    (([(0,0,0,0,0),(0,0,0,1,0),(0,0,0,1,1),(0,1,0,0,0),(0,1,0,1,0),(0,1,0,1,1),(0,1,1,1,0),(0,1,1,1,1),(1,1,0,0,0),(1,1,0,1,0),(1,1,0,1,1),(1,1,1,1,0),(1,1,1,2,1),(1,2,1,1,1),(1,2,1,2,1),(1,2,2,2,1)] : List Five).map (packedTerm denominator x y z t s)).sum := by
  change interpret denominator x y z t s expression5=_
  apply verified
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private def expression6 : Expr := (.add (.mul (.add (.mul (.var 0) (.add (.mul (.mul (.var 0) (.var 0)) (.add (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.mul (.var 0) (.var 0))) (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.mul (.var 4) (.var 0))))) (.mul (.mul (.var 2) (.var 0)) (.add (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.mul (.var 0) (.var 0))) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.mul (.var 4) (.var 0))))))) (.mul (.var 1) (.add (.mul (.mul (.var 2) (.var 0)) (.add (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.add (.mul (.var 0) (.var 0)) (.mul (.var 4) (.var 0)))) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.mul (.var 4) (.var 0))))) (.mul (.mul (.var 2) (.var 2)) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.mul (.var 4) (.var 0))))))) (.var 0)) (.mul (.add (.mul (.var 0) (.add (.mul (.mul (.var 0) (.var 0)) (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.mul (.var 4) (.var 0)))) (.mul (.mul (.var 2) (.var 0)) (.add (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.mul (.var 4) (.var 0))) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.add (.mul (.var 4) (.var 0)) (.mul (.var 4) (.var 4)))))))) (.mul (.var 1) (.add (.mul (.mul (.var 2) (.var 0)) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.add (.mul (.var 4) (.var 0)) (.mul (.var 4) (.var 4))))) (.mul (.mul (.var 2) (.var 2)) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.add (.mul (.var 4) (.var 0)) (.mul (.var 4) (.var 4)))))))) (.var 5)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem numerator6 (x y z t s : ℕ) :
    (s6 x y z t).1*denominator+(s6 x y z t).2*s =
    (([(0,0,0,0,0),(0,0,1,1,0),(0,0,1,1,1),(0,1,1,0,0),(0,1,1,1,1),(0,1,2,1,0),(0,1,2,1,1),(0,1,2,2,1),(1,1,1,0,0),(1,1,1,1,0),(1,1,2,1,0),(1,1,2,1,1),(1,1,2,2,1),(1,2,2,1,0),(1,2,2,1,1),(1,2,2,2,1)] : List Five).map (packedTerm denominator x y z t s)).sum := by
  change interpret denominator x y z t s expression6=_
  apply verified
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private def expression7 : Expr := (.add (.mul (.add (.mul (.var 0) (.add (.mul (.mul (.var 0) (.var 0)) (.add (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.mul (.var 0) (.var 0))) (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.mul (.var 4) (.var 0))))) (.mul (.mul (.var 2) (.var 0)) (.add (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.add (.mul (.var 0) (.var 0)) (.mul (.var 4) (.var 0)))) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.mul (.var 4) (.var 0))))))) (.mul (.var 1) (.add (.mul (.mul (.var 2) (.var 0)) (.add (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.mul (.var 0) (.var 0))) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.mul (.var 4) (.var 0))))) (.mul (.mul (.var 2) (.var 2)) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.mul (.var 4) (.var 0))))))) (.var 0)) (.mul (.add (.mul (.var 0) (.add (.mul (.mul (.var 0) (.var 0)) (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.mul (.var 4) (.var 0)))) (.mul (.mul (.var 2) (.var 0)) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.add (.mul (.var 4) (.var 0)) (.mul (.var 4) (.var 4))))))) (.mul (.var 1) (.add (.mul (.mul (.var 2) (.var 0)) (.add (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.mul (.var 4) (.var 0))) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.add (.mul (.var 4) (.var 0)) (.mul (.var 4) (.var 4)))))) (.mul (.mul (.var 2) (.var 2)) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.add (.mul (.var 4) (.var 0)) (.mul (.var 4) (.var 4)))))))) (.var 5)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem numerator7 (x y z t s : ℕ) :
    (s7 x y z t).1*denominator+(s7 x y z t).2*s =
    (([(0,0,0,0,0),(0,0,1,1,0),(0,0,1,1,1),(0,1,1,0,0),(0,1,1,1,0),(0,1,2,1,0),(0,1,2,1,1),(0,1,2,2,1),(1,1,1,0,0),(1,1,1,1,1),(1,1,2,1,0),(1,1,2,1,1),(1,1,2,2,1),(1,2,2,1,0),(1,2,2,1,1),(1,2,2,2,1)] : List Five).map (packedTerm denominator x y z t s)).sum := by
  change interpret denominator x y z t s expression7=_
  apply verified
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private def expression8 : Expr := (.add (.mul (.add (.mul (.var 0) (.add (.mul (.mul (.var 0) (.var 0)) (.add (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.mul (.var 0) (.var 0))) (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.mul (.var 0) (.var 0))))) (.mul (.mul (.var 2) (.var 0)) (.add (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.mul (.var 4) (.var 0))) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.mul (.var 4) (.var 0))))))) (.mul (.var 1) (.add (.mul (.mul (.var 2) (.var 0)) (.add (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.add (.mul (.var 0) (.var 0)) (.mul (.var 4) (.var 0)))) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.mul (.var 4) (.var 0))))) (.mul (.mul (.var 2) (.var 2)) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.mul (.var 4) (.var 0))))))) (.var 0)) (.mul (.add (.mul (.var 0) (.add (.mul (.mul (.var 0) (.var 0)) (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.mul (.var 4) (.var 0)))) (.mul (.mul (.var 2) (.var 0)) (.add (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.mul (.var 4) (.var 0))) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.add (.mul (.var 4) (.var 0)) (.mul (.var 4) (.var 4)))))))) (.mul (.var 1) (.add (.mul (.mul (.var 2) (.var 0)) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.add (.mul (.var 4) (.var 0)) (.mul (.var 4) (.var 4))))) (.mul (.mul (.var 2) (.var 2)) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.add (.mul (.var 4) (.var 0)) (.mul (.var 4) (.var 4)))))))) (.var 5)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem numerator8 (x y z t s : ℕ) :
    (s8 x y z t).1*denominator+(s8 x y z t).2*s =
    (([(0,0,0,0,0),(0,0,1,0,0),(0,0,1,1,1),(0,1,1,1,0),(0,1,1,1,1),(0,1,2,1,0),(0,1,2,1,1),(0,1,2,2,1),(1,1,1,0,0),(1,1,1,1,0),(1,1,2,1,0),(1,1,2,1,1),(1,1,2,2,1),(1,2,2,1,0),(1,2,2,1,1),(1,2,2,2,1)] : List Five).map (packedTerm denominator x y z t s)).sum := by
  change interpret denominator x y z t s expression8=_
  apply verified
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private def expression9 : Expr := (.add (.mul (.add (.mul (.var 0) (.add (.mul (.mul (.var 0) (.var 0)) (.add (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.mul (.var 0) (.var 0))) (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.add (.mul (.var 0) (.var 0)) (.mul (.var 4) (.var 0)))))) (.mul (.mul (.var 2) (.var 0)) (.add (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.mul (.var 4) (.var 0))) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.mul (.var 4) (.var 0))))))) (.mul (.var 1) (.add (.mul (.mul (.var 2) (.var 0)) (.add (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.mul (.var 0) (.var 0))) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.mul (.var 4) (.var 0))))) (.mul (.mul (.var 2) (.var 2)) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.mul (.var 4) (.var 0))))))) (.var 0)) (.mul (.add (.mul (.var 0) (.mul (.mul (.var 2) (.var 0)) (.add (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.mul (.var 4) (.var 0))) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.add (.mul (.var 4) (.var 0)) (.mul (.var 4) (.var 4))))))) (.mul (.var 1) (.add (.mul (.mul (.var 2) (.var 0)) (.add (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.mul (.var 4) (.var 0))) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.add (.mul (.var 4) (.var 0)) (.mul (.var 4) (.var 4)))))) (.mul (.mul (.var 2) (.var 2)) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.add (.mul (.var 4) (.var 0)) (.mul (.var 4) (.var 4)))))))) (.var 5)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem numerator9 (x y z t s : ℕ) :
    (s9 x y z t).1*denominator+(s9 x y z t).2*s =
    (([(0,0,0,0,0),(0,0,1,0,0),(0,0,1,1,0),(0,1,1,1,0),(0,1,1,1,1),(0,1,2,1,0),(0,1,2,1,1),(0,1,2,2,1),(1,1,1,0,0),(1,1,1,1,1),(1,1,2,1,0),(1,1,2,1,1),(1,1,2,2,1),(1,2,2,1,0),(1,2,2,1,1),(1,2,2,2,1)] : List Five).map (packedTerm denominator x y z t s)).sum := by
  change interpret denominator x y z t s expression9=_
  apply verified
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private def expression10 : Expr := (.add (.mul (.add (.mul (.var 0) (.add (.mul (.mul (.var 0) (.var 0)) (.add (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.mul (.var 0) (.var 0))) (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.mul (.var 0) (.var 0))))) (.mul (.mul (.var 2) (.var 0)) (.add (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.add (.mul (.var 0) (.var 0)) (.mul (.var 4) (.var 0)))) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.mul (.var 4) (.var 0))))))) (.mul (.var 1) (.add (.mul (.mul (.var 2) (.var 0)) (.add (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.mul (.var 4) (.var 0))) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.mul (.var 4) (.var 0))))) (.mul (.mul (.var 2) (.var 2)) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.mul (.var 4) (.var 0))))))) (.var 0)) (.mul (.add (.mul (.var 0) (.add (.mul (.mul (.var 0) (.var 0)) (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.mul (.var 4) (.var 0)))) (.mul (.mul (.var 2) (.var 0)) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.add (.mul (.var 4) (.var 0)) (.mul (.var 4) (.var 4))))))) (.mul (.var 1) (.add (.mul (.mul (.var 2) (.var 0)) (.add (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.mul (.var 4) (.var 0))) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.add (.mul (.var 4) (.var 0)) (.mul (.var 4) (.var 4)))))) (.mul (.mul (.var 2) (.var 2)) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.add (.mul (.var 4) (.var 0)) (.mul (.var 4) (.var 4)))))))) (.var 5)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem numerator10 (x y z t s : ℕ) :
    (s10 x y z t).1*denominator+(s10 x y z t).2*s =
    (([(0,0,0,0,0),(0,0,1,0,0),(0,0,1,1,1),(0,1,1,0,0),(0,1,1,1,0),(0,1,2,1,0),(0,1,2,1,1),(0,1,2,2,1),(1,1,1,1,0),(1,1,1,1,1),(1,1,2,1,0),(1,1,2,1,1),(1,1,2,2,1),(1,2,2,1,0),(1,2,2,1,1),(1,2,2,2,1)] : List Five).map (packedTerm denominator x y z t s)).sum := by
  change interpret denominator x y z t s expression10=_
  apply verified
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private def expression11 : Expr := (.add (.mul (.add (.mul (.var 0) (.add (.mul (.mul (.var 0) (.var 0)) (.add (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.mul (.var 0) (.var 0))) (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.add (.mul (.var 0) (.var 0)) (.mul (.var 4) (.var 0)))))) (.mul (.mul (.var 2) (.var 0)) (.add (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.mul (.var 0) (.var 0))) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.mul (.var 4) (.var 0))))))) (.mul (.var 1) (.add (.mul (.mul (.var 2) (.var 0)) (.add (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.mul (.var 4) (.var 0))) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.mul (.var 4) (.var 0))))) (.mul (.mul (.var 2) (.var 2)) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.mul (.var 4) (.var 0))))))) (.var 0)) (.mul (.add (.mul (.var 0) (.mul (.mul (.var 2) (.var 0)) (.add (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.mul (.var 4) (.var 0))) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.add (.mul (.var 4) (.var 0)) (.mul (.var 4) (.var 4))))))) (.mul (.var 1) (.add (.mul (.mul (.var 2) (.var 0)) (.add (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.mul (.var 4) (.var 0))) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.add (.mul (.var 4) (.var 0)) (.mul (.var 4) (.var 4)))))) (.mul (.mul (.var 2) (.var 2)) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.add (.mul (.var 4) (.var 0)) (.mul (.var 4) (.var 4)))))))) (.var 5)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem numerator11 (x y z t s : ℕ) :
    (s11 x y z t).1*denominator+(s11 x y z t).2*s =
    (([(0,0,0,0,0),(0,0,1,0,0),(0,0,1,1,0),(0,1,1,0,0),(0,1,1,1,1),(0,1,2,1,0),(0,1,2,1,1),(0,1,2,2,1),(1,1,1,1,0),(1,1,1,1,1),(1,1,2,1,0),(1,1,2,1,1),(1,1,2,2,1),(1,2,2,1,0),(1,2,2,1,1),(1,2,2,2,1)] : List Five).map (packedTerm denominator x y z t s)).sum := by
  change interpret denominator x y z t s expression11=_
  apply verified
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private def expression12 : Expr := (.add (.mul (.add (.mul (.var 0) (.add (.mul (.mul (.var 0) (.var 0)) (.add (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.mul (.var 0) (.var 0))) (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.mul (.var 4) (.var 0))))) (.mul (.mul (.var 2) (.var 0)) (.add (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.mul (.var 0) (.var 0))) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.mul (.var 4) (.var 0))))))) (.mul (.var 1) (.add (.mul (.mul (.var 2) (.var 0)) (.add (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.add (.mul (.var 0) (.var 0)) (.mul (.var 4) (.var 0)))) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.mul (.var 4) (.var 0))))) (.mul (.mul (.var 2) (.var 2)) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.mul (.var 4) (.var 0))))))) (.var 0)) (.mul (.add (.mul (.var 0) (.add (.mul (.mul (.var 0) (.var 0)) (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.mul (.var 4) (.var 0)))) (.mul (.mul (.var 2) (.var 0)) (.add (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.mul (.var 4) (.var 0))) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.add (.mul (.var 4) (.var 0)) (.mul (.var 4) (.var 4)))))))) (.mul (.var 1) (.add (.mul (.mul (.var 2) (.var 0)) (.add (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.mul (.var 4) (.var 0))) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.mul (.var 4) (.var 0))))) (.mul (.mul (.var 2) (.var 2)) (.add (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.mul (.var 4) (.var 4))) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 3)) (.mul (.var 4) (.var 4)))))))) (.var 5)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem numerator12 (x y z t s : ℕ) :
    (s12 x y z t).1*denominator+(s12 x y z t).2*s =
    (([(0,0,0,0,0),(0,0,1,1,0),(0,0,1,1,1),(0,1,1,0,0),(0,1,1,1,1),(0,1,2,1,0),(0,1,2,1,1),(0,1,2,2,1),(1,1,1,0,0),(1,1,1,1,0),(1,1,1,1,1),(1,1,2,1,0),(1,1,2,1,1),(1,2,2,1,0),(1,2,2,2,1),(1,2,3,2,1)] : List Five).map (packedTerm denominator x y z t s)).sum := by
  change interpret denominator x y z t s expression12=_
  apply verified
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private def expression13 : Expr := (.add (.mul (.add (.mul (.var 0) (.add (.mul (.mul (.var 0) (.var 0)) (.add (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.mul (.var 0) (.var 0))) (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.mul (.var 4) (.var 0))))) (.mul (.mul (.var 2) (.var 0)) (.add (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.add (.mul (.var 0) (.var 0)) (.mul (.var 4) (.var 0)))) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.mul (.var 4) (.var 0))))))) (.mul (.var 1) (.mul (.mul (.var 2) (.var 0)) (.add (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.add (.mul (.var 0) (.var 0)) (.mul (.var 4) (.var 0)))) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.mul (.var 4) (.var 0))))))) (.var 0)) (.mul (.add (.mul (.var 0) (.add (.mul (.mul (.var 0) (.var 0)) (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.mul (.var 4) (.var 0)))) (.mul (.mul (.var 2) (.var 0)) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.add (.mul (.var 4) (.var 0)) (.mul (.var 4) (.var 4))))))) (.mul (.var 1) (.add (.mul (.mul (.var 2) (.var 0)) (.add (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.mul (.var 4) (.var 0))) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.mul (.var 4) (.var 0))))) (.mul (.mul (.var 2) (.var 2)) (.add (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.add (.mul (.var 4) (.var 0)) (.mul (.var 4) (.var 4)))) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 3)) (.mul (.var 4) (.var 4)))))))) (.var 5)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem numerator13 (x y z t s : ℕ) :
    (s13 x y z t).1*denominator+(s13 x y z t).2*s =
    (([(0,0,0,0,0),(0,0,1,1,0),(0,0,1,1,1),(0,1,1,0,0),(0,1,1,1,0),(0,1,2,1,0),(0,1,2,1,1),(0,1,2,2,1),(1,1,1,0,0),(1,1,1,1,0),(1,1,1,1,1),(1,1,2,1,0),(1,1,2,1,1),(1,2,2,1,1),(1,2,2,2,1),(1,2,3,2,1)] : List Five).map (packedTerm denominator x y z t s)).sum := by
  change interpret denominator x y z t s expression13=_
  apply verified
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private def expression14 : Expr := (.add (.mul (.add (.mul (.var 0) (.add (.mul (.mul (.var 0) (.var 0)) (.add (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.mul (.var 0) (.var 0))) (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.mul (.var 0) (.var 0))))) (.mul (.mul (.var 2) (.var 0)) (.add (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.mul (.var 4) (.var 0))) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.mul (.var 4) (.var 0))))))) (.mul (.var 1) (.add (.mul (.mul (.var 2) (.var 0)) (.add (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.add (.mul (.var 0) (.var 0)) (.mul (.var 4) (.var 0)))) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.mul (.var 4) (.var 0))))) (.mul (.mul (.var 2) (.var 2)) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.mul (.var 4) (.var 0))))))) (.var 0)) (.mul (.add (.mul (.var 0) (.add (.mul (.mul (.var 0) (.var 0)) (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.mul (.var 4) (.var 0)))) (.mul (.mul (.var 2) (.var 0)) (.add (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.mul (.var 4) (.var 0))) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.add (.mul (.var 4) (.var 0)) (.mul (.var 4) (.var 4)))))))) (.mul (.var 1) (.add (.mul (.mul (.var 2) (.var 0)) (.add (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.mul (.var 4) (.var 0))) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.mul (.var 4) (.var 4))))) (.mul (.mul (.var 2) (.var 2)) (.add (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.mul (.var 4) (.var 0))) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 3)) (.mul (.var 4) (.var 4)))))))) (.var 5)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem numerator14 (x y z t s : ℕ) :
    (s14 x y z t).1*denominator+(s14 x y z t).2*s =
    (([(0,0,0,0,0),(0,0,1,0,0),(0,0,1,1,1),(0,1,1,1,0),(0,1,1,1,1),(0,1,2,1,0),(0,1,2,1,1),(0,1,2,2,1),(1,1,1,0,0),(1,1,1,1,0),(1,1,1,1,1),(1,1,2,1,0),(1,1,2,2,1),(1,2,2,1,0),(1,2,2,1,1),(1,2,3,2,1)] : List Five).map (packedTerm denominator x y z t s)).sum := by
  change interpret denominator x y z t s expression14=_
  apply verified
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private def expression15 : Expr := (.add (.mul (.add (.mul (.var 0) (.add (.mul (.mul (.var 0) (.var 0)) (.add (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.mul (.var 0) (.var 0))) (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.add (.mul (.var 0) (.var 0)) (.mul (.var 4) (.var 0)))))) (.mul (.mul (.var 2) (.var 0)) (.add (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.mul (.var 4) (.var 0))) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.mul (.var 4) (.var 0))))))) (.mul (.var 1) (.add (.mul (.mul (.var 2) (.var 0)) (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.add (.mul (.var 0) (.var 0)) (.mul (.var 4) (.var 0))))) (.mul (.mul (.var 2) (.var 2)) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.mul (.var 4) (.var 0))))))) (.var 0)) (.mul (.add (.mul (.var 0) (.mul (.mul (.var 2) (.var 0)) (.add (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.mul (.var 4) (.var 0))) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.add (.mul (.var 4) (.var 0)) (.mul (.var 4) (.var 4))))))) (.mul (.var 1) (.add (.mul (.mul (.var 2) (.var 0)) (.add (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.mul (.var 4) (.var 0))) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.add (.mul (.var 4) (.var 0)) (.mul (.var 4) (.var 4)))))) (.mul (.mul (.var 2) (.var 2)) (.add (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.mul (.var 4) (.var 0))) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 3)) (.mul (.var 4) (.var 4)))))))) (.var 5)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem numerator15 (x y z t s : ℕ) :
    (s15 x y z t).1*denominator+(s15 x y z t).2*s =
    (([(0,0,0,0,0),(0,0,1,0,0),(0,0,1,1,0),(0,1,1,1,0),(0,1,1,1,1),(0,1,2,1,0),(0,1,2,1,1),(0,1,2,2,1),(1,1,1,0,0),(1,1,1,1,0),(1,1,1,1,1),(1,1,2,1,1),(1,1,2,2,1),(1,2,2,1,0),(1,2,2,1,1),(1,2,3,2,1)] : List Five).map (packedTerm denominator x y z t s)).sum := by
  change interpret denominator x y z t s expression15=_
  apply verified
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private def expression16 : Expr := (.add (.mul (.add (.mul (.var 0) (.add (.mul (.mul (.var 0) (.var 0)) (.add (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.mul (.var 0) (.var 0))) (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.mul (.var 0) (.var 0))))) (.mul (.mul (.var 2) (.var 0)) (.add (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.add (.mul (.var 0) (.var 0)) (.mul (.var 4) (.var 0)))) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.mul (.var 4) (.var 0))))))) (.mul (.var 1) (.mul (.mul (.var 2) (.var 0)) (.add (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.add (.mul (.var 0) (.var 0)) (.mul (.var 4) (.var 0)))) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.mul (.var 4) (.var 0))))))) (.var 0)) (.mul (.add (.mul (.var 0) (.add (.mul (.mul (.var 0) (.var 0)) (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.mul (.var 4) (.var 0)))) (.mul (.mul (.var 2) (.var 0)) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.add (.mul (.var 4) (.var 0)) (.mul (.var 4) (.var 4))))))) (.mul (.var 1) (.add (.mul (.mul (.var 2) (.var 0)) (.add (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.mul (.var 4) (.var 0))) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.mul (.var 4) (.var 4))))) (.mul (.mul (.var 2) (.var 2)) (.add (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.add (.mul (.var 4) (.var 0)) (.mul (.var 4) (.var 4)))) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 3)) (.mul (.var 4) (.var 4)))))))) (.var 5)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem numerator16 (x y z t s : ℕ) :
    (s16 x y z t).1*denominator+(s16 x y z t).2*s =
    (([(0,0,0,0,0),(0,0,1,0,0),(0,0,1,1,1),(0,1,1,0,0),(0,1,1,1,0),(0,1,2,1,0),(0,1,2,1,1),(0,1,2,2,1),(1,1,1,0,0),(1,1,1,1,0),(1,1,1,1,1),(1,1,2,1,0),(1,1,2,2,1),(1,2,2,1,1),(1,2,2,2,1),(1,2,3,2,1)] : List Five).map (packedTerm denominator x y z t s)).sum := by
  change interpret denominator x y z t s expression16=_
  apply verified
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private def expression17 : Expr := (.add (.mul (.add (.mul (.var 0) (.add (.mul (.mul (.var 0) (.var 0)) (.add (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.mul (.var 0) (.var 0))) (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.add (.mul (.var 0) (.var 0)) (.mul (.var 4) (.var 0)))))) (.mul (.mul (.var 2) (.var 0)) (.add (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.mul (.var 0) (.var 0))) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.mul (.var 4) (.var 0))))))) (.mul (.var 1) (.add (.mul (.mul (.var 2) (.var 0)) (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.add (.mul (.var 0) (.var 0)) (.mul (.var 4) (.var 0))))) (.mul (.mul (.var 2) (.var 2)) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.mul (.var 4) (.var 0))))))) (.var 0)) (.mul (.add (.mul (.var 0) (.mul (.mul (.var 2) (.var 0)) (.add (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.mul (.var 4) (.var 0))) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.add (.mul (.var 4) (.var 0)) (.mul (.var 4) (.var 4))))))) (.mul (.var 1) (.add (.mul (.mul (.var 2) (.var 0)) (.add (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.mul (.var 4) (.var 0))) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.add (.mul (.var 4) (.var 0)) (.mul (.var 4) (.var 4)))))) (.mul (.mul (.var 2) (.var 2)) (.add (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.mul (.var 4) (.var 4))) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 3)) (.mul (.var 4) (.var 4)))))))) (.var 5)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem numerator17 (x y z t s : ℕ) :
    (s17 x y z t).1*denominator+(s17 x y z t).2*s =
    (([(0,0,0,0,0),(0,0,1,0,0),(0,0,1,1,0),(0,1,1,0,0),(0,1,1,1,1),(0,1,2,1,0),(0,1,2,1,1),(0,1,2,2,1),(1,1,1,0,0),(1,1,1,1,0),(1,1,1,1,1),(1,1,2,1,1),(1,1,2,2,1),(1,2,2,1,0),(1,2,2,2,1),(1,2,3,2,1)] : List Five).map (packedTerm denominator x y z t s)).sum := by
  change interpret denominator x y z t s expression17=_
  apply verified
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private def expression18 : Expr := (.add (.mul (.add (.mul (.var 0) (.add (.mul (.mul (.var 0) (.var 0)) (.add (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.mul (.var 0) (.var 0))) (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.mul (.var 4) (.var 0))))) (.mul (.mul (.var 2) (.var 0)) (.add (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.add (.mul (.var 0) (.var 0)) (.mul (.var 4) (.var 0)))) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.mul (.var 4) (.var 0))))))) (.mul (.var 1) (.add (.mul (.mul (.var 2) (.var 0)) (.add (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.mul (.var 0) (.var 0))) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.mul (.var 4) (.var 0))))) (.mul (.mul (.var 2) (.var 2)) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.mul (.var 4) (.var 0))))))) (.var 0)) (.mul (.add (.mul (.var 0) (.add (.mul (.mul (.var 0) (.var 0)) (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.mul (.var 4) (.var 0)))) (.mul (.mul (.var 2) (.var 0)) (.add (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.mul (.var 4) (.var 0))) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.mul (.var 4) (.var 0))))))) (.mul (.var 1) (.add (.mul (.mul (.var 2) (.var 0)) (.add (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.mul (.var 4) (.var 0))) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.add (.mul (.var 4) (.var 0)) (.mul (.var 4) (.var 4)))))) (.mul (.mul (.var 2) (.var 2)) (.add (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.mul (.var 4) (.var 4))) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 3)) (.mul (.var 4) (.var 4)))))))) (.var 5)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem numerator18 (x y z t s : ℕ) :
    (s18 x y z t).1*denominator+(s18 x y z t).2*s =
    (([(0,0,0,0,0),(0,0,1,1,0),(0,0,1,1,1),(0,1,1,0,0),(0,1,1,1,0),(0,1,1,1,1),(0,1,2,1,0),(0,1,2,1,1),(1,1,1,0,0),(1,1,1,1,1),(1,1,2,1,0),(1,1,2,1,1),(1,1,2,2,1),(1,2,2,1,0),(1,2,2,2,1),(1,2,3,2,1)] : List Five).map (packedTerm denominator x y z t s)).sum := by
  change interpret denominator x y z t s expression18=_
  apply verified
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private def expression19 : Expr := (.add (.mul (.add (.mul (.var 0) (.add (.mul (.mul (.var 0) (.var 0)) (.add (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.mul (.var 0) (.var 0))) (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.mul (.var 4) (.var 0))))) (.mul (.mul (.var 2) (.var 0)) (.add (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.add (.mul (.var 0) (.var 0)) (.mul (.var 4) (.var 0)))) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.mul (.var 4) (.var 0))))))) (.mul (.var 1) (.mul (.mul (.var 2) (.var 0)) (.add (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.add (.mul (.var 0) (.var 0)) (.mul (.var 4) (.var 0)))) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.mul (.var 4) (.var 0))))))) (.var 0)) (.mul (.add (.mul (.var 0) (.add (.mul (.mul (.var 0) (.var 0)) (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.mul (.var 4) (.var 0)))) (.mul (.mul (.var 2) (.var 0)) (.add (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.mul (.var 4) (.var 0))) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.mul (.var 4) (.var 0))))))) (.mul (.var 1) (.add (.mul (.mul (.var 2) (.var 0)) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.add (.mul (.var 4) (.var 0)) (.mul (.var 4) (.var 4))))) (.mul (.mul (.var 2) (.var 2)) (.add (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.add (.mul (.var 4) (.var 0)) (.mul (.var 4) (.var 4)))) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 3)) (.mul (.var 4) (.var 4)))))))) (.var 5)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem numerator19 (x y z t s : ℕ) :
    (s19 x y z t).1*denominator+(s19 x y z t).2*s =
    (([(0,0,0,0,0),(0,0,1,1,0),(0,0,1,1,1),(0,1,1,0,0),(0,1,1,1,0),(0,1,1,1,1),(0,1,2,1,0),(0,1,2,1,1),(1,1,1,0,0),(1,1,1,1,0),(1,1,2,1,0),(1,1,2,1,1),(1,1,2,2,1),(1,2,2,1,1),(1,2,2,2,1),(1,2,3,2,1)] : List Five).map (packedTerm denominator x y z t s)).sum := by
  change interpret denominator x y z t s expression19=_
  apply verified
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private def expression20 : Expr := (.add (.mul (.add (.mul (.var 0) (.add (.mul (.mul (.var 0) (.var 0)) (.add (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.mul (.var 0) (.var 0))) (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.mul (.var 0) (.var 0))))) (.mul (.mul (.var 2) (.var 0)) (.add (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.add (.mul (.var 0) (.var 0)) (.mul (.var 4) (.var 0)))) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.mul (.var 4) (.var 0))))))) (.mul (.var 1) (.add (.mul (.mul (.var 2) (.var 0)) (.add (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.mul (.var 4) (.var 0))) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.mul (.var 4) (.var 0))))) (.mul (.mul (.var 2) (.var 2)) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.mul (.var 4) (.var 0))))))) (.var 0)) (.mul (.add (.mul (.var 0) (.add (.mul (.mul (.var 0) (.var 0)) (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.mul (.var 4) (.var 0)))) (.mul (.mul (.var 2) (.var 0)) (.add (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.mul (.var 4) (.var 0))) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.mul (.var 4) (.var 4))))))) (.mul (.var 1) (.add (.mul (.mul (.var 2) (.var 0)) (.add (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.mul (.var 4) (.var 0))) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.add (.mul (.var 4) (.var 0)) (.mul (.var 4) (.var 4)))))) (.mul (.mul (.var 2) (.var 2)) (.add (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.mul (.var 4) (.var 0))) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 3)) (.mul (.var 4) (.var 4)))))))) (.var 5)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem numerator20 (x y z t s : ℕ) :
    (s20 x y z t).1*denominator+(s20 x y z t).2*s =
    (([(0,0,0,0,0),(0,0,1,0,0),(0,0,1,1,1),(0,1,1,0,0),(0,1,1,1,0),(0,1,1,1,1),(0,1,2,1,0),(0,1,2,2,1),(1,1,1,1,0),(1,1,1,1,1),(1,1,2,1,0),(1,1,2,1,1),(1,1,2,2,1),(1,2,2,1,0),(1,2,2,1,1),(1,2,3,2,1)] : List Five).map (packedTerm denominator x y z t s)).sum := by
  change interpret denominator x y z t s expression20=_
  apply verified
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private def expression21 : Expr := (.add (.mul (.add (.mul (.var 0) (.add (.mul (.mul (.var 0) (.var 0)) (.add (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.mul (.var 0) (.var 0))) (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.add (.mul (.var 0) (.var 0)) (.mul (.var 4) (.var 0)))))) (.mul (.mul (.var 2) (.var 0)) (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.add (.mul (.var 0) (.var 0)) (.mul (.var 4) (.var 0))))))) (.mul (.var 1) (.add (.mul (.mul (.var 2) (.var 0)) (.add (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.mul (.var 4) (.var 0))) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.mul (.var 4) (.var 0))))) (.mul (.mul (.var 2) (.var 2)) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.mul (.var 4) (.var 0))))))) (.var 0)) (.mul (.add (.mul (.var 0) (.mul (.mul (.var 2) (.var 0)) (.add (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.mul (.var 4) (.var 0))) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.add (.mul (.var 4) (.var 0)) (.mul (.var 4) (.var 4))))))) (.mul (.var 1) (.add (.mul (.mul (.var 2) (.var 0)) (.add (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.mul (.var 4) (.var 0))) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.add (.mul (.var 4) (.var 0)) (.mul (.var 4) (.var 4)))))) (.mul (.mul (.var 2) (.var 2)) (.add (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.mul (.var 4) (.var 0))) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 3)) (.mul (.var 4) (.var 4)))))))) (.var 5)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem numerator21 (x y z t s : ℕ) :
    (s21 x y z t).1*denominator+(s21 x y z t).2*s =
    (([(0,0,0,0,0),(0,0,1,0,0),(0,0,1,1,0),(0,1,1,0,0),(0,1,1,1,0),(0,1,1,1,1),(0,1,2,1,1),(0,1,2,2,1),(1,1,1,1,0),(1,1,1,1,1),(1,1,2,1,0),(1,1,2,1,1),(1,1,2,2,1),(1,2,2,1,0),(1,2,2,1,1),(1,2,3,2,1)] : List Five).map (packedTerm denominator x y z t s)).sum := by
  change interpret denominator x y z t s expression21=_
  apply verified
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private def expression22 : Expr := (.add (.mul (.add (.mul (.var 0) (.add (.mul (.mul (.var 0) (.var 0)) (.add (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.mul (.var 0) (.var 0))) (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.mul (.var 0) (.var 0))))) (.mul (.mul (.var 2) (.var 0)) (.add (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.add (.mul (.var 0) (.var 0)) (.mul (.var 4) (.var 0)))) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.mul (.var 4) (.var 0))))))) (.mul (.var 1) (.mul (.mul (.var 2) (.var 0)) (.add (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.add (.mul (.var 0) (.var 0)) (.mul (.var 4) (.var 0)))) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.mul (.var 4) (.var 0))))))) (.var 0)) (.mul (.add (.mul (.var 0) (.add (.mul (.mul (.var 0) (.var 0)) (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.mul (.var 4) (.var 0)))) (.mul (.mul (.var 2) (.var 0)) (.add (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.mul (.var 4) (.var 0))) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.mul (.var 4) (.var 4))))))) (.mul (.var 1) (.add (.mul (.mul (.var 2) (.var 0)) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.add (.mul (.var 4) (.var 0)) (.mul (.var 4) (.var 4))))) (.mul (.mul (.var 2) (.var 2)) (.add (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.add (.mul (.var 4) (.var 0)) (.mul (.var 4) (.var 4)))) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 3)) (.mul (.var 4) (.var 4)))))))) (.var 5)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem numerator22 (x y z t s : ℕ) :
    (s22 x y z t).1*denominator+(s22 x y z t).2*s =
    (([(0,0,0,0,0),(0,0,1,0,0),(0,0,1,1,1),(0,1,1,0,0),(0,1,1,1,0),(0,1,1,1,1),(0,1,2,1,0),(0,1,2,2,1),(1,1,1,0,0),(1,1,1,1,0),(1,1,2,1,0),(1,1,2,1,1),(1,1,2,2,1),(1,2,2,1,1),(1,2,2,2,1),(1,2,3,2,1)] : List Five).map (packedTerm denominator x y z t s)).sum := by
  change interpret denominator x y z t s expression22=_
  apply verified
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private def expression23 : Expr := (.add (.mul (.add (.mul (.var 0) (.add (.mul (.mul (.var 0) (.var 0)) (.add (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.mul (.var 0) (.var 0))) (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.add (.mul (.var 0) (.var 0)) (.mul (.var 4) (.var 0)))))) (.mul (.mul (.var 2) (.var 0)) (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.add (.mul (.var 0) (.var 0)) (.mul (.var 4) (.var 0))))))) (.mul (.var 1) (.add (.mul (.mul (.var 2) (.var 0)) (.add (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.mul (.var 0) (.var 0))) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.mul (.var 4) (.var 0))))) (.mul (.mul (.var 2) (.var 2)) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.mul (.var 4) (.var 0))))))) (.var 0)) (.mul (.add (.mul (.var 0) (.mul (.mul (.var 2) (.var 0)) (.add (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.mul (.var 4) (.var 0))) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.add (.mul (.var 4) (.var 0)) (.mul (.var 4) (.var 4))))))) (.mul (.var 1) (.add (.mul (.mul (.var 2) (.var 0)) (.add (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.mul (.var 4) (.var 0))) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.add (.mul (.var 4) (.var 0)) (.mul (.var 4) (.var 4)))))) (.mul (.mul (.var 2) (.var 2)) (.add (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.mul (.var 4) (.var 4))) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 3)) (.mul (.var 4) (.var 4)))))))) (.var 5)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem numerator23 (x y z t s : ℕ) :
    (s23 x y z t).1*denominator+(s23 x y z t).2*s =
    (([(0,0,0,0,0),(0,0,1,0,0),(0,0,1,1,0),(0,1,1,0,0),(0,1,1,1,0),(0,1,1,1,1),(0,1,2,1,1),(0,1,2,2,1),(1,1,1,0,0),(1,1,1,1,1),(1,1,2,1,0),(1,1,2,1,1),(1,1,2,2,1),(1,2,2,1,0),(1,2,2,2,1),(1,2,3,2,1)] : List Five).map (packedTerm denominator x y z t s)).sum := by
  change interpret denominator x y z t s expression23=_
  apply verified
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private def expression24 : Expr := (.add (.mul (.add (.mul (.var 0) (.add (.mul (.mul (.var 0) (.var 0)) (.add (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.mul (.var 0) (.var 0))) (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.add (.mul (.var 0) (.var 0)) (.mul (.var 4) (.var 0)))))) (.mul (.mul (.var 2) (.var 0)) (.add (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.mul (.var 4) (.var 0))) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.mul (.var 4) (.var 0))))))) (.mul (.var 1) (.add (.mul (.mul (.var 2) (.var 0)) (.add (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.mul (.var 0) (.var 0))) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.mul (.var 4) (.var 0))))) (.mul (.mul (.var 2) (.var 2)) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.mul (.var 4) (.var 0))))))) (.var 0)) (.mul (.add (.mul (.var 0) (.add (.mul (.mul (.var 0) (.var 0)) (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.mul (.var 4) (.var 0)))) (.mul (.mul (.var 2) (.var 0)) (.add (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.mul (.var 4) (.var 0))) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.mul (.var 4) (.var 0))))))) (.mul (.var 1) (.add (.mul (.mul (.var 2) (.var 0)) (.add (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.mul (.var 4) (.var 0))) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.mul (.var 4) (.var 4))))) (.mul (.mul (.var 2) (.var 2)) (.add (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.add (.mul (.var 4) (.var 0)) (.mul (.var 4) (.var 4)))) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 3)) (.mul (.var 4) (.var 4)))))))) (.var 5)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem numerator24 (x y z t s : ℕ) :
    (s24 x y z t).1*denominator+(s24 x y z t).2*s =
    (([(0,0,0,0,0),(0,0,1,0,0),(0,0,1,1,0),(0,0,1,1,1),(0,1,1,1,0),(0,1,1,1,1),(0,1,2,1,0),(0,1,2,1,1),(1,1,1,0,0),(1,1,1,1,1),(1,1,2,1,0),(1,1,2,2,1),(1,2,2,1,0),(1,2,2,1,1),(1,2,2,2,1),(1,2,3,2,1)] : List Five).map (packedTerm denominator x y z t s)).sum := by
  change interpret denominator x y z t s expression24=_
  apply verified
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private def expression25 : Expr := (.add (.mul (.add (.mul (.var 0) (.add (.mul (.mul (.var 0) (.var 0)) (.add (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.mul (.var 0) (.var 0))) (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.add (.mul (.var 0) (.var 0)) (.mul (.var 4) (.var 0)))))) (.mul (.mul (.var 2) (.var 0)) (.add (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.mul (.var 4) (.var 0))) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.mul (.var 4) (.var 0))))))) (.mul (.var 1) (.add (.mul (.mul (.var 2) (.var 0)) (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.add (.mul (.var 0) (.var 0)) (.mul (.var 4) (.var 0))))) (.mul (.mul (.var 2) (.var 2)) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.mul (.var 4) (.var 0))))))) (.var 0)) (.mul (.add (.mul (.var 0) (.add (.mul (.mul (.var 0) (.var 0)) (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.mul (.var 4) (.var 0)))) (.mul (.mul (.var 2) (.var 0)) (.add (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.mul (.var 4) (.var 0))) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.mul (.var 4) (.var 0))))))) (.mul (.var 1) (.add (.mul (.mul (.var 2) (.var 0)) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.add (.mul (.var 4) (.var 0)) (.mul (.var 4) (.var 4))))) (.mul (.mul (.var 2) (.var 2)) (.add (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.add (.mul (.var 4) (.var 0)) (.mul (.var 4) (.var 4)))) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 3)) (.mul (.var 4) (.var 4)))))))) (.var 5)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem numerator25 (x y z t s : ℕ) :
    (s25 x y z t).1*denominator+(s25 x y z t).2*s =
    (([(0,0,0,0,0),(0,0,1,0,0),(0,0,1,1,0),(0,0,1,1,1),(0,1,1,1,0),(0,1,1,1,1),(0,1,2,1,0),(0,1,2,1,1),(1,1,1,0,0),(1,1,1,1,0),(1,1,2,1,1),(1,1,2,2,1),(1,2,2,1,0),(1,2,2,1,1),(1,2,2,2,1),(1,2,3,2,1)] : List Five).map (packedTerm denominator x y z t s)).sum := by
  change interpret denominator x y z t s expression25=_
  apply verified
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private def expression26 : Expr := (.add (.mul (.add (.mul (.var 0) (.add (.mul (.mul (.var 0) (.var 0)) (.add (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.mul (.var 0) (.var 0))) (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.add (.mul (.var 0) (.var 0)) (.mul (.var 4) (.var 0)))))) (.mul (.mul (.var 2) (.var 0)) (.add (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.mul (.var 0) (.var 0))) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.mul (.var 4) (.var 0))))))) (.mul (.var 1) (.add (.mul (.mul (.var 2) (.var 0)) (.add (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.mul (.var 4) (.var 0))) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.mul (.var 4) (.var 0))))) (.mul (.mul (.var 2) (.var 2)) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.mul (.var 4) (.var 0))))))) (.var 0)) (.mul (.add (.mul (.var 0) (.add (.mul (.mul (.var 0) (.var 0)) (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.mul (.var 4) (.var 0)))) (.mul (.mul (.var 2) (.var 0)) (.add (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.mul (.var 4) (.var 0))) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.mul (.var 4) (.var 4))))))) (.mul (.var 1) (.add (.mul (.mul (.var 2) (.var 0)) (.add (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.mul (.var 4) (.var 0))) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.mul (.var 4) (.var 0))))) (.mul (.mul (.var 2) (.var 2)) (.add (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.add (.mul (.var 4) (.var 0)) (.mul (.var 4) (.var 4)))) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 3)) (.mul (.var 4) (.var 4)))))))) (.var 5)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem numerator26 (x y z t s : ℕ) :
    (s26 x y z t).1*denominator+(s26 x y z t).2*s =
    (([(0,0,0,0,0),(0,0,1,0,0),(0,0,1,1,0),(0,0,1,1,1),(0,1,1,0,0),(0,1,1,1,1),(0,1,2,1,0),(0,1,2,2,1),(1,1,1,1,0),(1,1,1,1,1),(1,1,2,1,0),(1,1,2,1,1),(1,2,2,1,0),(1,2,2,1,1),(1,2,2,2,1),(1,2,3,2,1)] : List Five).map (packedTerm denominator x y z t s)).sum := by
  change interpret denominator x y z t s expression26=_
  apply verified
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private def expression27 : Expr := (.add (.mul (.add (.mul (.var 0) (.add (.mul (.mul (.var 0) (.var 0)) (.add (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.mul (.var 0) (.var 0))) (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.add (.mul (.var 0) (.var 0)) (.mul (.var 4) (.var 0)))))) (.mul (.mul (.var 2) (.var 0)) (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.add (.mul (.var 0) (.var 0)) (.mul (.var 4) (.var 0))))))) (.mul (.var 1) (.add (.mul (.mul (.var 2) (.var 0)) (.add (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.mul (.var 4) (.var 0))) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.mul (.var 4) (.var 0))))) (.mul (.mul (.var 2) (.var 2)) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.mul (.var 4) (.var 0))))))) (.var 0)) (.mul (.add (.mul (.var 0) (.add (.mul (.mul (.var 0) (.var 0)) (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.mul (.var 4) (.var 0)))) (.mul (.mul (.var 2) (.var 0)) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.add (.mul (.var 4) (.var 0)) (.mul (.var 4) (.var 4))))))) (.mul (.var 1) (.add (.mul (.mul (.var 2) (.var 0)) (.add (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.mul (.var 4) (.var 0))) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.mul (.var 4) (.var 0))))) (.mul (.mul (.var 2) (.var 2)) (.add (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.add (.mul (.var 4) (.var 0)) (.mul (.var 4) (.var 4)))) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 3)) (.mul (.var 4) (.var 4)))))))) (.var 5)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem numerator27 (x y z t s : ℕ) :
    (s27 x y z t).1*denominator+(s27 x y z t).2*s =
    (([(0,0,0,0,0),(0,0,1,0,0),(0,0,1,1,0),(0,0,1,1,1),(0,1,1,0,0),(0,1,1,1,0),(0,1,2,1,1),(0,1,2,2,1),(1,1,1,1,0),(1,1,1,1,1),(1,1,2,1,0),(1,1,2,1,1),(1,2,2,1,0),(1,2,2,1,1),(1,2,2,2,1),(1,2,3,2,1)] : List Five).map (packedTerm denominator x y z t s)).sum := by
  change interpret denominator x y z t s expression27=_
  apply verified
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private def expression28 : Expr := (.add (.mul (.add (.mul (.var 0) (.add (.mul (.mul (.var 0) (.var 0)) (.add (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.mul (.var 0) (.var 0))) (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.add (.mul (.var 0) (.var 0)) (.mul (.var 4) (.var 0)))))) (.mul (.mul (.var 2) (.var 0)) (.add (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.mul (.var 0) (.var 0))) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.mul (.var 4) (.var 0))))))) (.mul (.var 1) (.add (.mul (.mul (.var 2) (.var 0)) (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.add (.mul (.var 0) (.var 0)) (.mul (.var 4) (.var 0))))) (.mul (.mul (.var 2) (.var 2)) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.mul (.var 4) (.var 0))))))) (.var 0)) (.mul (.add (.mul (.var 0) (.add (.mul (.mul (.var 0) (.var 0)) (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.mul (.var 4) (.var 0)))) (.mul (.mul (.var 2) (.var 0)) (.add (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.mul (.var 4) (.var 0))) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.mul (.var 4) (.var 4))))))) (.mul (.var 1) (.add (.mul (.mul (.var 2) (.var 0)) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.add (.mul (.var 4) (.var 0)) (.mul (.var 4) (.var 4))))) (.mul (.mul (.var 2) (.var 2)) (.add (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.add (.mul (.var 4) (.var 0)) (.mul (.var 4) (.var 4)))) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 3)) (.mul (.var 4) (.var 4)))))))) (.var 5)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem numerator28 (x y z t s : ℕ) :
    (s28 x y z t).1*denominator+(s28 x y z t).2*s =
    (([(0,0,0,0,0),(0,0,1,0,0),(0,0,1,1,0),(0,0,1,1,1),(0,1,1,0,0),(0,1,1,1,1),(0,1,2,1,0),(0,1,2,2,1),(1,1,1,0,0),(1,1,1,1,0),(1,1,2,1,1),(1,1,2,2,1),(1,2,2,1,0),(1,2,2,1,1),(1,2,2,2,1),(1,2,3,2,1)] : List Five).map (packedTerm denominator x y z t s)).sum := by
  change interpret denominator x y z t s expression28=_
  apply verified
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private def expression29 : Expr := (.add (.mul (.add (.mul (.var 0) (.add (.mul (.mul (.var 0) (.var 0)) (.add (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.mul (.var 0) (.var 0))) (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.add (.mul (.var 0) (.var 0)) (.mul (.var 4) (.var 0)))))) (.mul (.mul (.var 2) (.var 0)) (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.add (.mul (.var 0) (.var 0)) (.mul (.var 4) (.var 0))))))) (.mul (.var 1) (.add (.mul (.mul (.var 2) (.var 0)) (.add (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.mul (.var 0) (.var 0))) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.mul (.var 4) (.var 0))))) (.mul (.mul (.var 2) (.var 2)) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.mul (.var 4) (.var 0))))))) (.var 0)) (.mul (.add (.mul (.var 0) (.add (.mul (.mul (.var 0) (.var 0)) (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.mul (.var 4) (.var 0)))) (.mul (.mul (.var 2) (.var 0)) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.add (.mul (.var 4) (.var 0)) (.mul (.var 4) (.var 4))))))) (.mul (.var 1) (.add (.mul (.mul (.var 2) (.var 0)) (.add (.mul (.mul (.mul (.var 3) (.var 0)) (.var 0)) (.mul (.var 4) (.var 0))) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.mul (.var 4) (.var 4))))) (.mul (.mul (.var 2) (.var 2)) (.add (.mul (.mul (.mul (.var 3) (.var 3)) (.var 0)) (.add (.mul (.var 4) (.var 0)) (.mul (.var 4) (.var 4)))) (.mul (.mul (.mul (.var 3) (.var 3)) (.var 3)) (.mul (.var 4) (.var 4)))))))) (.var 5)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem numerator29 (x y z t s : ℕ) :
    (s29 x y z t).1*denominator+(s29 x y z t).2*s =
    (([(0,0,0,0,0),(0,0,1,0,0),(0,0,1,1,0),(0,0,1,1,1),(0,1,1,0,0),(0,1,1,1,0),(0,1,2,1,1),(0,1,2,2,1),(1,1,1,0,0),(1,1,1,1,1),(1,1,2,1,0),(1,1,2,2,1),(1,2,2,1,0),(1,2,2,1,1),(1,2,2,2,1),(1,2,3,2,1)] : List Five).map (packedTerm denominator x y z t s)).sum := by
  change interpret denominator x y z t s expression29=_
  apply verified
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
def numerators : List (ℕ → ℕ → ℕ → ℕ → ℕ × ℕ) := [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, s28, s29]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
theorem all_sector_numerators (x y z t s : ℕ) :
    (numerators.map fun f => (f x y z t).1*denominator+(f x y z t).2*s) =
    representatives.map (fun r => ((degrees r.2).map (packedTerm denominator x y z t s)).sum) := by
  change _ = representatives.map ((fun ms => (ms.map (packedTerm denominator x y z t s)).sum) ∘ (fun r : ℕ × List ℕ => degrees r.2))
  rw [←List.map_map,tree_coefficients]
  simp only [numerators,table,List.map_cons,List.map_nil,numerator0,numerator1,numerator2,numerator3,numerator4,numerator5,numerator6,numerator7,numerator8,numerator9,numerator10,numerator11,numerator12,numerator13,numerator14,numerator15,numerator16,numerator17,numerator18,numerator19,numerator20,numerator21,numerator22,numerator23,numerator24,numerator25,numerator26,numerator27,numerator28,numerator29]
end TetrahedronSectorIdentity

namespace TetrahedronSectorIdentity
def exponentBox (m : Five) : Prop := m.1≤1 ∧ m.2.1≤2 ∧ m.2.2.1≤3 ∧ m.2.2.2.1≤2 ∧ m.2.2.2.2≤1
private noncomputable def nodes (B x y z t s : ℕ) : Fin 5 → ℝ := ![(x:ℝ)/B,(y:ℝ)/B,(z:ℝ)/B,(t:ℝ)/B,(s:ℝ)/B]
private def monom (m : Five) (v : Fin 5 → ℝ) : ℝ :=
    v 0^m.1 * v 1^m.2.1 * v 2^m.2.2.1 * v 3^m.2.2.2.1 * v 4^m.2.2.2.2
private lemma hom (x B : ℝ) (hB : B≠0) {i j : ℕ} (hij : i≤j) :
    x^i*B^(j-i)=B^j*(x/B)^i := by
  calc
    _ = B^(j-i)*B^i*(x/B)^i := by rw [div_pow]; field_simp
    _ = _ := by rw [←pow_add,Nat.sub_add_cancel hij]
theorem hom_term (B x y z t s : ℕ) (hB : 0<B) (m : Five) (hm : exponentBox m) :
    (packedTerm B x y z t s m:ℝ)=(B:ℝ)^9*monom m (nodes B x y z t s) := by
  obtain ⟨h1,h2,h3,h4,h5⟩:=hm
  have hn : (B:ℝ)≠0 := by exact_mod_cast hB.ne'
  simp only [packedTerm,Nat.cast_mul,Nat.cast_pow,monom,nodes]
  change _=(B:ℝ)^9*((x/B)^m.1*(y/B)^m.2.1*(z/B)^m.2.2.1*(t/B)^m.2.2.2.1*(s/B)^m.2.2.2.2)
  calc
    _ = ((x:ℝ)^m.1*B^(1-m.1)) * ((y:ℝ)^m.2.1*B^(2-m.2.1)) *
      ((z:ℝ)^m.2.2.1*B^(3-m.2.2.1)) * ((t:ℝ)^m.2.2.2.1*B^(2-m.2.2.2.1)) *
      ((s:ℝ)^m.2.2.2.2*B^(1-m.2.2.2.2)) := by ring
    _ = _ := by rw [hom x B hn h1,hom y B hn h2,hom z B hn h3,hom t B hn h4,hom s B hn h5]; ring
private def eNumer (B x y z t s : ℕ) := ((((B+x)*B+x*y)*B+x*y*z)*B+x*y*z*t)*B+x*y*z*t*s
private def eSum (v : Fin 5 → ℝ) := 1+v 0+v 0*v 1+v 0*v 1*v 2+v 0*v 1*v 2*v 3+v 0*v 1*v 2*v 3*v 4
theorem hom_edge_sum (B x y z t s : ℕ) (hB : 0<B) :
    (eNumer B x y z t s:ℝ)=(B:ℝ)^5*eSum (nodes B x y z t s) := by
  have hn : (B:ℝ)≠0 := by exact_mod_cast hB.ne'
  simp [eNumer,eSum,nodes]
  field_simp
end TetrahedronSectorIdentity


namespace TetrahedronSectorIdentity
open TetrahedronSectors TetrahedronQuadrature
private def fits (m : Five) := decide (m.1≤1 ∧ m.2.1≤2 ∧ m.2.2.1≤3 ∧ m.2.2.2.1≤2 ∧ m.2.2.2.2≤1)
private theorem boundedRow (o : List ℕ) (k : ℕ) (hr : (k,o)∈representatives) (m : Five)
    (hm : m∈degrees o) : exponentBox m := by
  have h0 : (table.all fun row=>row.all fits)=true := by decide +kernel
  rw [←tree_coefficients] at h0
  unfold exponentBox
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h0 _ (List.mem_map.mpr ⟨(k,o),hr,rfl⟩)) _ hm)
private lemma evalFive (r : List ℕ) (t : Triple) (v : Fin 5→ℝ) :
    monom (degreeVec r t) v = reducedMon r t v := by
  simp [monom,degreeVec,reducedMon,Fin.prod_univ_succ]
  ring
private theorem rowValue (o : List ℕ) (k : ℕ) (hr : (k,o)∈representatives) (B x y z t s : ℕ) (hB : 0<B) :
    (((degrees o).map (packedTerm B x y z t s)).sum:ℝ)=
      (B:ℝ)^9*reducedTree o (nodes B x y z t s) := by
  let v:=nodes B x y z t s
  have aux (l : List Five) (hl : ∀m∈l,m∈degrees o) :
      ((l.map (packedTerm B x y z t s)).sum:ℝ) = (B:ℝ)^9*(l.map (fun m=>monom m v)).sum := by
    induction l with
    | nil=>simp
    | cons a l ih=>
      simp only [List.map_cons,List.sum_cons,Nat.cast_add,mul_add]
      rw [hom_term _ _ _ _ _ _ hB _ (boundedRow o k hr a (hl _ (by simp))),ih (fun m hm=>hl m (by simp [hm]))]
  rw [aux _ (by simp)]
  simp [reducedTree,degrees,v,List.map_map,Function.comp_def,evalFive]

/-- All thirty exact integer numerators are the reduced K4 tree polynomials
at the dyadic abscissas multiplied by the common ninth denominator power. -/
theorem geometric_horner_values (x y z t s : ℕ) :
    numerators.map (fun f => ((((f x y z t).1*denominator+(f x y z t).2*s):ℕ):ℝ)) =
      representatives.map (fun r => (denominator:ℝ)^9*reducedTree r.2 (nodes denominator x y z t s)) := by
  have h:=congrArg (List.map (fun n : ℕ => (n:ℝ))) (all_sector_numerators x y z t s)
  simp only [List.map_map,Function.comp_def] at h
  rw [h]
  apply List.map_congr_left
  rintro ⟨k,r⟩ hr
  exact rowValue r k hr _ _ _ _ _ _ (by norm_num [denominator])
end TetrahedronSectorIdentity

namespace TetrahedronFinal
open TetrahedronSectorIdentity TetrahedronQuadrature TetrahedronSectors TetrahedronWeights
private abbrev Rule := (ℕ → ℕ → ℕ → ℕ → ℕ × ℕ) × ℕ
private def chartRules := representatives.zip allRules
private lemma zipEq {A B C : Type*} (a : List A) (b : List B) (f : A→C) (g : B→C)
    (he : a.map f=b.map g) (p : A×B) (hp : p∈a.zip b) : f p.1=g p.2 := by
  induction a generalizing b with
  | nil=>simp at hp
  | cons a l ih=>
    cases b with
    | nil=>simp at hp
    | cons b m=>
      simp only [List.map_cons,List.cons.injEq] at he
      rcases List.mem_cons.mp hp with h|h
      · subst p; exact he.1
      · exact ih m he.2 h

private lemma pairValue (r : ℕ × List ℕ) (p : Rule) (hp : (r,p)∈chartRules) (x y z t s : ℕ) :
    ((((p.1 x y z t).1*denominator+(p.1 x y z t).2*s):ℕ):ℝ)=
      (denominator:ℝ)^9*reducedTree r.2 (nodes denominator x y z t s) := by
  apply Eq.symm
  apply zipEq representatives allRules (fun u=>(denominator:ℝ)^9*reducedTree u.2 (nodes denominator x y z t s))
    (fun v=>((((v.1 x y z t).1*denominator+(v.1 x y z t).2*s):ℕ):ℝ)) _ (r,p) hp
  have he:=geometric_horner_values x y z t s
  have ht : allRules.map Prod.fst=numerators := rfl
  rw [←ht,List.map_map] at he
  exact he.symm
private lemma sample_edge_sum (v : Fin 5→ℝ) : edgeE v=eSum v := by
  unfold edgeE rankProd eSum
  norm_num [Fin.sum_univ_succ,Fin.prod_univ_succ]
  ring_nf
  rfl

private lemma push_weight {A : Type*} (k : ℝ) (l : List A) (f g : A→ℝ) (h : ∀a∈l,k*f a=g a) :
    k*(l.map f).sum=(l.map g).sum := by
  rw [←List.sum_map_mul_left]
  congr 1
  exact List.map_congr_left h

private lemma tensor_matches (r : ℕ × List ℕ) (p : Rule) (hp : (r,p)∈chartRules) :
    (unit:ℝ)*tensorValue ![5,6,p.2,4,1] (safeK r.2) = exactScaled p.1 p.2 := by
  have hrep := (List.of_mem_zip hp).1
  let F := safeK r.2
  change (unit:ℝ)*nodeEval (rows 5) (fun x=>nodeEval (rows 6) (fun y=>nodeEval (rows p.2) (fun z=>
    nodeEval (rows 4) (fun t=>nodeEval (rows 1) (fun s=>F ![x,y,z,t,s])))))=_
  unfold nodeEval exactScaled
  apply push_weight
  rintro ⟨x,u⟩ _
  rw [←mul_assoc]
  apply push_weight
  rintro ⟨y,v⟩ _
  rw [←mul_assoc]
  apply push_weight
  rintro ⟨z,w⟩ _
  rw [←mul_assoc]
  apply push_weight
  rintro ⟨t,g⟩ _
  rw [←mul_assoc]
  apply push_weight
  rintro ⟨s,b⟩ _
  let Y:=nodes denominator x y z t s
  have hy (i : Fin 5) : 0≤Y i := by fin_cases i <;> change 0≤(_ : ℝ)/denominator <;> positivity
  have hQ := pairValue r p hp x y z t s
  have hE := hom_edge_sum denominator x y z t s (by norm_num [denominator])
  change (eNumer denominator x y z t s:ℝ)=(denominator:ℝ)^5*eSum Y at hE
  change _*(_*(F Y))=((u*v*w*g*unit*denominator^28*b:ℕ):ℝ)/
    ((((p.1 x y z t).1*denominator+(p.1 x y z t).2*s)^2*(eNumer denominator x y z t s)^3:ℕ):ℝ)
  dsimp only [F]
  rw [safe_eq hrep _ hy,cubeKernel,sample_edge_sum]
  push_cast only [Nat.cast_mul,Nat.cast_pow]
  rw [hQ,hE]
  have hB : (denominator:ℝ)≠0 := by norm_num [denominator]
  field_simp
  rw [mul_comm (eSum Y ^ 3)]

end TetrahedronFinal

namespace TetrahedronFinal
open MeasureTheory Real Set TetrahedronGeometry TetrahedronSectors TetrahedronQuadrature
  TetrahedronWeights TetrahedronSectorChange TetrahedronSectorIdentity
open scoped ENNReal

private theorem realized_order (r : ℕ × List ℕ) (hr : r∈representatives) :
    ∃o : Equiv.Perm (Fin 6),orderList o=r.2 := by
  have h : (representatives.all fun kv=>orderDeck.contains kv.2)=true := by
    set_option maxRecDepth 100000 in set_option maxHeartbeats 3000000 in decide +kernel
  have hl:=List.contains_iff_mem.mp (List.all_eq_true.mp h _ hr)
  let i : Fin orderDeck.length := ⟨_,List.idxOf_lt_length_of_mem hl⟩
  obtain ⟨o,ho⟩:=posBijective.surjective i
  refine ⟨o,(indexed o).symm.trans ?_⟩
  exact (congrArg (fun j : Fin orderDeck.length=>orderDeck[j.val]) ho).trans (List.getElem_idxOf ..)

private def weights (o : List ℕ) : Fin 5→ℕ := ![5,6,middleWeight o,4,1]
private lemma admissibleWeights (o : List ℕ) (i : Fin 5) : weights o i∈exponents := by
  by_cases hm : minimum o 3=1 <;> fin_cases i <;> simp [weights,middleWeight,hm,exponents]
private theorem oneSector (o : Equiv.Perm (Fin 6)) {code : ℕ} (hr : (code,orderList o)∈representatives) :
    sectorMass (orderList o) ≤ 2*ENNReal.ofReal (tensorValue (weights (orderList o)) (safeK (orderList o))) := by
  let r:=orderList o
  let W (w : Ratios) := ∏ i,TetrahedronWeights.density (weights r i) (w i)
  let F (w : Ratios) := ENNReal.ofReal (safeK r (squareArgs w))
  have hF : Measurable F := ENNReal.measurable_ofReal.comp ((safeContinuous _).measurable.comp (by unfold squareArgs; fun_prop))
  have he : sectorMass r=2* ∫⁻ w in openCube,W w*F w := by
    rw [←lintegral_const_mul' (2:ℝ≥0∞) _ (by norm_num)]
    apply setLIntegral_congr_fun (MeasurableSet.univ_pi fun _=>measurableSet_Ioo)
    intro w hw
    have hn (i : Fin 5) : 0≤2*w i^(weights r i+1) := mul_nonneg (by norm_num) (pow_nonneg (hw i (mem_univ i)).1.le _)
    change ENNReal.ofReal (2*normalizedDensity r w)=2*(W w*F w)
    dsimp only [W,F,TetrahedronWeights.density]
    rw [←ENNReal.ofReal_prod_of_nonneg (fun i _=>hn i),←ENNReal.ofReal_mul (Finset.prod_nonneg (fun i _=>hn i)),
      show (2:ℝ≥0∞)=ENNReal.ofReal 2 by norm_num,←ENNReal.ofReal_mul (by norm_num)]
    congr 1
    have hr' : (code,r)∈representatives := hr
    have hk := safe_eq hr' (squareArgs w) (fun i=>sq_nonneg (w i))
    rw [hk,cubeKernel,sample_edge_sum]
    unfold normalizedDensity
    change _=2*((∏ i,2*w i^(weights r i+1))*(1/(reducedTree r (sqv w)^2*normalizedE (sqv w)^3)))
    simp [Fin.prod_univ_succ,weights]
    ring
  rw [show sectorMass (orderList o)=sectorMass r from rfl,he]
  rw [show openCube=univ.pi (fun _ : Fin 5=>Ioo (0:ℝ) 1) from rfl]
  change 2*(∫⁻ w in _,(∏ i,TetrahedronWeights.density (weights r i) (w i))*F w)≤_
  rw [unit_cube_weights _ _ hF]
  exact mul_le_mul_right (actual_product_upper o hr _ (admissibleWeights _)) 2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem exactWeights : (chartRules.all (fun p=>middleWeight p.1.2==p.2.2))=true := by decide +kernel
private lemma unitPos : 0<(TetrahedronQuadrature.unit:ℝ) := by norm_num [TetrahedronQuadrature.unit]
set_option maxHeartbeats 5000000 in
private lemma sectorBound (r : ℕ×List ℕ) (p : Rule) (hp : (r,p)∈chartRules) :
    sectorMass r.2≤ENNReal.ofReal ((2/(unit:ℝ))*exactScaled p.1 p.2) := by
  have hr := (List.of_mem_zip hp).1
  obtain ⟨o,ho⟩:=realized_order r hr
  have hm : middleWeight r.2=p.2 := beq_iff_eq.mp (List.all_eq_true.mp exactWeights _ hp)
  have hu:=oneSector o (code:=r.1) (by simpa [ho] using hr)
  rw [ho] at hu
  have he:=tensor_matches r p hp
  rw [←he]
  have h (v : ℝ) : 2/(unit:ℝ)*((unit:ℝ)*v)=2*v := by field_simp [unitPos.ne']
  rw [h,ENNReal.ofReal_mul (by norm_num)]
  simpa [weights,hm] using hu

private lemma sumBound {A : Type*} (l : List A) (f : A→ℝ≥0∞) (g : A→ℝ)
    (hn : ∀a∈l,0≤g a) (h : ∀a∈l,f a≤ENNReal.ofReal (g a)) :
    (l.map f).sum≤ENNReal.ofReal ((l.map g).sum) := by
  induction l with
  | nil=>simp
  | cons a l ih=>
    simp only [List.map_cons,List.sum_cons]
    have hp : 0≤(l.map g).sum := List.sum_nonneg (fun t ht=>by
      obtain ⟨v,hv,rfl⟩:=List.mem_map.mp ht; exact hn _ (by simp [hv]))
    rw [ENNReal.ofReal_add (hn a (by simp)) hp]
    exact add_le_add (h a (by simp)) (ih (fun v hv=>hn _ (by simp [hv])) (fun v hv=>h _ (by simp [hv])))

/-- Connects the original geometric count to the certified finite upper cubature. -/
theorem geometric_le_cubature : markedExpMass ≤ ENNReal.ofReal exactCubature := by
  let S := (allRules.map (fun p=>exactScaled p.1 p.2)).sum
  have h0 (p : (ℕ×List ℕ)×Rule) (hp : p∈chartRules) : 0≤exactScaled p.2.1 p.2.2 := by
    rw [←tensor_matches _ _ hp]
    exact mul_nonneg unitPos.le (tensor_nonnegative _ _ (safe_nonnegative _))
  let g (p : (ℕ×List ℕ)×Rule) := 2/(unit:ℝ)*exactScaled p.2.1 p.2.2
  have hs:=sumBound chartRules (fun p=>sectorMass p.1.2) g (fun p hp=> mul_nonneg (div_nonneg (by norm_num) unitPos.le) (h0 p hp))
    (fun p hp=>sectorBound _ _ hp)
  have hfst : chartRules.map Prod.fst=representatives := rfl
  have hsnd : chartRules.map Prod.snd=allRules := rfl
  have hb : (representatives.map (fun r=>sectorMass r.2)).sum≤ENNReal.ofReal ((2/(unit:ℝ))*S) := by
    have hf:=congrArg (List.map (fun r : ℕ×List ℕ=>sectorMass r.2)) hfst
    have hh:=congrArg (List.map (fun p : Rule=>exactScaled p.1 p.2)) hsnd
    simp only [List.map_map,Function.comp_def] at hf hh
    rw [←hf,←List.sum_map_mul_left]
    change _≤ENNReal.ofReal ((allRules.map (fun p=>2/(unit:ℝ)*exactScaled p.1 p.2)).sum)
    rw [←hsnd,List.map_map]
    exact hs
  rw [geometric_thirty_sectors]
  have hpi : 0≤4/Real.pi := div_nonneg (by norm_num) Real.pi_pos.le
  calc
    _ ≤ ENNReal.ofReal (4/Real.pi)*(24 • ENNReal.ofReal ((2/(unit:ℝ))*S)) := by gcongr
    _ = ENNReal.ofReal exactCubature := by
      rw [nsmul_eq_mul]
      change ENNReal.ofReal (4/Real.pi)*(24*ENNReal.ofReal ((2/(unit:ℝ))*S))=_
      rw [show (24:ℝ≥0∞)=ENNReal.ofReal 24 by norm_num,←ENNReal.ofReal_mul (by norm_num),←ENNReal.ofReal_mul hpi]
      congr 1
      change (4/Real.pi)*(24*((2/unit)*S))=8*24*S/(Real.pi*unit)
      field_simp [Real.pi_ne_zero,unitPos.ne']
      ring
end TetrahedronFinal

namespace TetrahedronFinal
open TetrahedronGeometry TetrahedronQuadrature Filter
open scoped Topology ENNReal

/-- The marked exponential probability is strictly below the value both conjectures predict. -/
theorem marked_mass_below_conjecture : markedExpMass.toReal < 2880/(229024:ℝ) := by
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top geometric_le_cubature
  by_cases hc : 0 ≤ exactCubature
  · rw [ENNReal.toReal_ofReal hc] at h
    exact h.trans_lt exact_cubature_below_prediction
  · rw [ENNReal.ofReal_of_nonpos (le_of_not_ge hc),ENNReal.toReal_zero] at h
    exact h.trans_lt (by norm_num)

/-- East, Hendriksen and Park, Conjecture 4.2: the claimed leading coefficient for the
actual number of labeled integer tetrahedra is false. -/
theorem ehp_conjecture_4_2_false :
    ¬ Tendsto (fun n : ℕ => (labeledCount n:ℝ)/(n:ℝ)^5) atTop (𝓝 (3/(28628:ℝ))) := by
  intro h
  have hh := tendsto_nhds_unique labeled_exp_asymptotic h
  linarith only [marked_mass_below_conjecture, hh]

/-- The same negative statement in the source's ratio-to-one notation. -/
theorem ehp_conjecture_4_2_ratio_false :
    ¬ Tendsto (fun n : ℕ => (labeledCount n:ℝ)/(3*(n:ℝ)^5/28628)) atTop (𝓝 1) := by
  intro h
  apply ehp_conjecture_4_2_false
  convert h.const_mul (3/(28628:ℝ)) using 1
  · funext n
    simp [div_eq_mul_inv,mul_inv_rev]
    ring
  · norm_num

end TetrahedronFinal


/-! Passing from the labeled perimeter count to congruence classes.
East, Hendriksen and Park, Computational Geometry 108 (2023), p. 12,
give the Burnside argument: a nonidentity vertex relabeling fixes only
O(n^4) labeled edge tuples. We verify their argument on the actual
geometric six-edge tuples used by TetrahedronGeometry.
https://doi.org/10.1016/j.comgeo.2022.101915 -/

namespace TetrahedronUnlabeled
open Equiv Matrix Finset Filter TetrahedronGeometry
open scoped Matrix Topology Asymptotics

abbrev Vertex := Fin 4
abbrev Edge := Fin 6
abbrev G := Perm Vertex
def left : Edge → Vertex := ![0,0,0,1,1,2]
def right : Edge → Vertex := ![1,2,3,2,3,3]
def index : Vertex → Vertex → Edge :=
  !![0,0,1,2; 0,0,3,4; 1,3,0,5; 2,4,5,0]

private theorem endpoints_distinct : ∀ t : Edge,left t ≠ right t := by decide
private theorem original_edge : ∀ t : Edge,index (left t) (right t)=t := by decide
private theorem swap_index : ∀ x y, index x y=index y x := by decide
private theorem endpoints : ∀ x y : Vertex,x ≠ y →
    (left (index x y)=x ∧ right (index x y)=y) ∨
    (left (index x y)=y ∧ right (index x y)=x) := by decide

def movedEdge (g : G) (e : Edge) := index (g (left e)) (g (right e))
theorem moved_mul (g h : G) (e : Edge) : movedEdge (g*h) e=movedEdge g (movedEdge h e) := by
  rcases endpoints _ _ (h.injective.ne (endpoints_distinct e)) with o|o
  · simp only [movedEdge,Perm.mul_apply,o.1,o.2]
  · simpa only [movedEdge,Perm.mul_apply,o.1,o.2] using swap_index (g (h (left e))) (g (h (right e)))
@[simp] theorem moved_one (e : Edge) : movedEdge 1 e=e := original_edge e

def edgePerm (g : G) : Perm Edge where
  toFun := movedEdge g
  invFun := movedEdge g⁻¹
  left_inv e := by rw [←moved_mul,inv_mul_cancel,moved_one]
  right_inv e := by rw [←moved_mul,mul_inv_cancel,moved_one]

def belongs (v : Vertex) (e : Edge) := v=left e ∨ v=right e
private theorem vertices_distinct : ∀ x y : Vertex,(∀ e,belongs x e → belongs y e) → x=y := by unfold belongs; decide
theorem faithful (g : G) (eq : ∀ e,movedEdge g e=e) : g=1 := by
  apply Equiv.ext
  intro x
  change g x=x
  symm
  apply vertices_distinct
  intro e hx
  rw [←eq e]
  rcases endpoints _ _ (g.injective.ne (endpoints_distinct e)) with h|h <;>
    rcases hx with hx|hx <;> simp [belongs,movedEdge,h.1,h.2,hx]

/-- Coordinates of a vertex in the translated matrix realization. -/
def vertex (M : Mat) (v : Vertex) (k : Fin 3) : ℝ :=
  Fin.cases 0 (fun j => M k j) v

def shifted (M : Mat) (g : G) : Mat := fun k j => vertex M (g j.succ) k - vertex M (g 0) k
theorem vertex_shift (M : Mat) (g : G) (v : Vertex) (k : Fin 3) :
    vertex (shifted M g) v k=vertex M (g v) k-vertex M (g 0) k := by
  refine Fin.cases ?_ (fun j => ?_) v
  · simp [vertex]
  · rfl

theorem shift_back (M : Mat) (g : G) : shifted (shifted M g) g⁻¹=M := by
  ext k j
  change vertex (shifted M g) (g⁻¹ j.succ) k-vertex (shifted M g) (g⁻¹ 0) k=M k j
  simp only [vertex_shift,Perm.inv_def,Equiv.apply_symm_apply]
  change (M k j-_) - (0-_) = M k j
  ring

theorem shift_mul (M B : Mat) (g : G) : shifted (M*B) g=M*(shifted B g) := by
  have atVertex (v : Vertex) (k : Fin 3) : vertex (M*B) v k=∑ i,M k i*vertex B v i := by
    refine Fin.cases ?_ (fun _ => rfl) v
    simp [vertex]
  ext i j
  change vertex (M*B) (g j.succ) i-vertex (M*B) (g 0) i=_
  simp only [atVertex,Matrix.mul_apply,shifted,mul_sub,Finset.sum_sub_distrib]

theorem shift_det (M : Mat) (g : G) (h : M.det≠0) : (shifted M g).det≠0 := by
  have back := shift_mul (shifted M g) (1 : Mat) g⁻¹
  rw [Matrix.mul_one,shift_back] at back
  have hd := congrArg Matrix.det back
  rw [Matrix.det_mul] at hd
  intro zero
  rw [zero,zero_mul] at hd
  exact h hd

def distanceSq (M : Mat) (x y : Vertex) : ℝ := ∑ k,(vertex M x k-vertex M y k)^2
theorem swap_sq (M : Mat) (x y : Vertex) : distanceSq M x y=distanceSq M y x := by
  apply Finset.sum_congr rfl
  intro k _; ring
theorem edge_sq (M : Mat) (t : Edge) : squaredEdges M t=distanceSq M (left t) (right t) := by
  have A (k : Fin 3) : vertex M 0 k=0 := rfl
  have B (k : Fin 3) : vertex M 1 k=M k 0 := rfl
  have C (k : Fin 3) : vertex M 2 k=M k 1 := rfl
  have D (k : Fin 3) : vertex M 3 k=M k 2 := rfl
  fin_cases t <;> simp [squaredEdges,left,right,distanceSq,sqColumn,sqBetween,Fin.sum_univ_three,A,B,C,D]
theorem arbitrary_sq (M : Mat) {x y : Vertex} (ne : x≠y) : distanceSq M x y=squaredEdges M (index x y) := by
  rw [edge_sq]
  rcases endpoints x y ne with h|h <;> rw [h.1,h.2]
  exact swap_sq _ _ _
theorem squared_shift (M : Mat) (g : G) (e : Edge) : squaredEdges (shifted M g) e=squaredEdges M (movedEdge g e) := by
  rw [edge_sq]
  apply Eq.trans _ (arbitrary_sq M (g.injective.ne (endpoints_distinct e)))
  apply Finset.sum_congr rfl
  intro i _
  rw [vertex_shift,vertex_shift]
  ring

theorem realizes_relabel (l : Six) (g : G) (hl : Realizes l) : Realizes (fun e => l (movedEdge g e)) := by
  obtain ⟨pos,M,md,e⟩ := hl
  refine ⟨fun t => pos _,shifted M g,shift_det M g md,?_⟩
  funext i; rw [squared_shift,e]
theorem valid_relabel {n : ℕ} (g : G) {l : IntEdges n} (vl : valid n l) : valid n (fun e => l (movedEdge g e)) := by
  refine ⟨?_,realizes_relabel _ g vl.2⟩
  exact (Equiv.sum_comp (edgePerm g) (fun i => (l i).val)).trans vl.1

/-- Equal six-edge data identify actual labeled realizations up to an
orthogonal map after moving the zeroth vertex to the origin. -/
theorem orthogonal_of_squared_edges {M N : Mat} (nd : M.det≠0) (h : squaredEdges M=squaredEdges N) :
    ∃ U : Mat, U.transpose*U=1 ∧ U*M=N := by
  have gr := congrArg fromSquared h
  rw [column_gram,column_gram] at gr
  have unit : IsUnit M.det := isUnit_iff_ne_zero.mpr nd
  refine ⟨N*M⁻¹,?_,Matrix.nonsing_inv_mul_cancel_right M N unit⟩
  calc (N*M⁻¹).transpose*(N*M⁻¹) = (M⁻¹).transpose*(N.transpose*N)*M⁻¹ := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
       _ = (M*M⁻¹).transpose*(M*M⁻¹) := by rw [←gr,Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
       _ = 1 := by rw [Matrix.mul_nonsing_inv M unit,Matrix.transpose_one,Matrix.one_mul]

/-- The labeled tuples and the actual four-vertex relabeling action. -/
abbrev Marked (n : ℕ) := {l : IntEdges n // valid n l}

instance (n : ℕ) : MulAction G (Marked n) where
  smul g l := ⟨fun e => l.1 (movedEdge g⁻¹ e),valid_relabel g⁻¹ l.2⟩
  one_smul l := Subtype.ext (by funext e; change l.1 (movedEdge (1:G)⁻¹ e)=l.1 e; rw [inv_one,moved_one])
  mul_smul g h l := Subtype.ext (by funext e; change l.1 (movedEdge (g*h)⁻¹ e)=l.1 (movedEdge h⁻¹ (movedEdge g⁻¹ e)); rw [_root_.mul_inv_rev,moved_mul])

/-- Orbits of the six edge lengths are the nondegenerate integer tetrahedra
of perimeter n up to vertex relabeling, hence up to Euclidean congruence. -/
noncomputable def unlabeledCount (n : ℕ) :=
  Nat.card (MulAction.orbitRel.Quotient G (Marked n))

theorem fixed_bound (n : ℕ) (g : G) (notId : g≠1) :
    Nat.card (MulAction.fixedBy (Marked n) g) ≤ (n+1)^4 := by
  classical
  have nontrivial : ∃ i, movedEdge g⁻¹ i≠i := by
    by_contra! h
    exact notId (inv_eq_one.mp (faithful _ h))
  obtain ⟨i,neq⟩ := nontrivial
  let j := movedEdge g⁻¹ i
  have ji : j≠i := neq
  let s : Finset Edge := (Finset.univ.erase i).erase j
  have jm : j ∈ (Finset.univ : Finset Edge).erase i := by simp [ji]
  have size : s.card=4 := by simp [s,Finset.card_erase_of_mem jm]
  let code (x : MulAction.fixedBy (Marked n) g) (t : s) := x.val.val t.val
  have inject : Function.Injective code := by
    intro x y eq
    have sameOutside (t : Edge) (ht : t∈s) : x.val.val t=y.val.val t := congrFun eq ⟨t,ht⟩
    have xsame (a : MulAction.fixedBy (Marked n) g) : a.val.val j=a.val.val i := by
      have fix := MulAction.mem_fixedBy.mp a.2
      exact congrFun (congrArg Subtype.val fix) i
    have totals (a : MulAction.fixedBy (Marked n) g) :
        (∑ t∈s,(a.val.val t).val) + 2*(a.val.val i).val=n := by
      have one := Finset.sum_erase_add _ (fun t => (a.val.val t).val) (Finset.mem_univ i)
      have two := Finset.sum_erase_add _ (fun t => (a.val.val t).val) jm
      change (∑ t∈s,(a.val.val t).val) + (a.val.val j).val = _ at two
      rw [xsame] at two
      have total := a.val.2.1
      omega
    have rs : (∑ t∈s,(x.val.val t).val)=(∑ t∈s,(y.val.val t).val) :=
      Finset.sum_congr rfl (fun t ht => congrArg Fin.val (sameOutside t ht))
    have onI : x.val.val i=y.val.val i := Fin.ext (by have := totals x; have := totals y; omega)
    apply Subtype.ext
    apply Subtype.ext
    funext t
    by_cases ti : t=i
    · simpa only [ti] using onI
    by_cases tj : t=j
    · simpa only [tj,xsame] using onI
    exact sameOutside t (by simp [s,ti,tj])
  have card := Nat.card_le_card_of_injective code inject
  simpa only [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,size] using card

/-- East, Hendriksen and Park's fixed-perimeter orbit estimate, with
the explicit upper bound of four free lengths per nonidentity symmetry. -/
theorem orbit_estimate (n : ℕ) :
    labeledCount n ≤ 24*unlabeledCount n ∧
    24*unlabeledCount n ≤ labeledCount n+23*(n+1)^4 := by
  classical
  let : Fintype (Marked n) := Fintype.ofFinite _
  let : Fintype (MulAction.orbitRel.Quotient G (Marked n)) := Fintype.ofFinite _
  let F (g : G) := Fintype.card (MulAction.fixedBy (Marked n) g)
  have groupSize : Fintype.card G=24 := by simp [G,Vertex,Fintype.card_perm]; decide
  have burn := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G (Marked n)
  have total : ∑ g,F g=24*unlabeledCount n := by
    simpa only [F,groupSize,unlabeledCount,Nat.card_eq_fintype_card,mul_comm 24] using burn
  have one : F 1=labeledCount n := by
    let e : MulAction.fixedBy (Marked n) (1:G) ≃ Marked n :=
      ⟨Subtype.val,fun x => ⟨x,by rw [MulAction.mem_fixedBy]; exact one_smul _ _⟩,fun _ => rfl,fun _ => rfl⟩
    exact (Fintype.card_congr e).trans Nat.card_eq_fintype_card.symm
  have cut := Finset.sum_erase_add _ F (Finset.mem_univ (1:G))
  let s := (Finset.univ : Finset G).erase 1
  have size : s.card=23 := by simp [s,groupSize]
  have bound : (∑ g∈s,F g) ≤ 23*(n+1)^4 := by
    calc _ ≤ ∑ _∈s,(n+1)^4 := Finset.sum_le_sum (fun g hg => by
            have ne := (Finset.mem_erase.mp hg).1
            simpa only [F,Nat.card_eq_fintype_card] using fixed_bound n g ne)
         _ = _ := by simp [size]
  change (∑ g∈s,F g)+F 1=∑ g,F g at cut
  rw [one,total] at cut
  omega

/-- At fixed perimeter, the discrepancy from twenty-four times the
unlabeled count is of order at most n^4. -/
theorem orbit_discrepancy :
    (fun n : ℕ => 24*(unlabeledCount n:ℝ)-(labeledCount n:ℝ)) =O[atTop]
    (fun n : ℕ => (n:ℝ)^4) := by
  apply Asymptotics.IsBigO.of_bound 368
  filter_upwards [eventually_ge_atTop 1] with n hn
  obtain ⟨low,high⟩ := orbit_estimate n
  have low' : (labeledCount n:ℝ) ≤ 24*(unlabeledCount n:ℝ) := by exact_mod_cast low
  have high' : 24*(unlabeledCount n:ℝ) ≤ (labeledCount n:ℝ)+23*((n:ℝ)+1)^4 := by exact_mod_cast high
  have p : 0 ≤ (n:ℝ)^4 := by positivity
  have B : ((n:ℝ)+1)^4 ≤ (2*(n:ℝ))^4 := by gcongr; exact_mod_cast (show n+1 ≤ 2*n by omega)
  simp only [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr low'),abs_of_nonneg p]
  nlinarith

theorem unlabeled_asymptotic :
    Tendsto (fun n : ℕ => (unlabeledCount n:ℝ)/(n:ℝ)^5) atTop (𝓝 (markedExpMass.toReal/2880)) := by
  let f (n : ℕ) := (labeledCount n:ℝ)/(n:ℝ)^5/24
  have base : Tendsto f atTop (𝓝 (markedExpMass.toReal/2880)) := by
    simpa only [f,div_div,show (120:ℝ)*24=2880 by norm_num] using labeled_exp_asymptotic.div_const 24
  have err : Tendsto (fun n : ℕ => (16:ℝ)/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  apply Filter.Tendsto.squeeze' base (by simpa only [add_zero] using base.add err)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have bound := (orbit_estimate n).1
    have H : (labeledCount n:ℝ) ≤ 24*(unlabeledCount n:ℝ) := by exact_mod_cast bound
    have pos : 0<(n:ℝ) := by exact_mod_cast hn
    change (labeledCount n:ℝ)/(n:ℝ)^5/24 ≤ _
    field_simp; linarith
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have bound := (orbit_estimate n).2
    have H : 24*(unlabeledCount n:ℝ) ≤ (labeledCount n:ℝ)+23*((n:ℝ)+1)^4 := by exact_mod_cast bound
    have pos : 0<(n:ℝ) := by exact_mod_cast hn
    have E : ((n:ℝ)+1)^4 ≤ (2*(n:ℝ))^4 := by gcongr; exact_mod_cast (show n+1 ≤ 2*n by omega)
    change (unlabeledCount n:ℝ)/(n:ℝ)^5 ≤ (labeledCount n:ℝ)/(n:ℝ)^5/24+16/n
    have numerator : 24*(unlabeledCount n:ℝ) ≤ (labeledCount n:ℝ)+384*(n:ℝ)^4 := by nlinarith [pow_nonneg pos.le 4]
    apply (div_le_iff₀ (pow_pos pos 5)).mpr
    calc _ ≤ ((labeledCount n:ℝ)+384*(n:ℝ)^4)/24 := by linarith
      _ = _ := by field_simp; ring

/-- First-principles count for the catalogue statement. Two valid tuples
are identified when one common vertex permutation carries all six entries
of one to the corresponding six entries of the other. -/
noncomputable def sourceUnlabeledCount (n : ℕ) :=
  Nat.card (Quot (fun x y : Marked n => ∃ g : G, ∀ e, x.val (movedEdge g e)=y.val e))

theorem source_count_eq (n : ℕ) : sourceUnlabeledCount n=unlabeledCount n := by
  apply Nat.card_congr
  apply Quot.congrRight
  intro x y
  change (∃ g : G, ∀ e, x.val (movedEdge g e)=y.val e) ↔ ∃ g : G, g • y=x
  constructor
  · rintro ⟨g,h⟩
    refine ⟨g,Subtype.ext (funext (fun e => ?_))⟩
    change y.val (movedEdge g⁻¹ e)=x.val e
    simpa only [←moved_mul,mul_inv_cancel,moved_one] using (h (movedEdge g⁻¹ e)).symm
  · rintro ⟨g,h⟩
    refine ⟨g,fun e => ?_⟩
    have eq := congrFun (congrArg Subtype.val h) (movedEdge g e)
    change y.val (movedEdge g⁻¹ (movedEdge g e))=x.val (movedEdge g e) at eq
    simpa only [←moved_mul,inv_mul_cancel,moved_one] using eq.symm

theorem source_unlabeled_asymptotic :
    Tendsto (fun n : ℕ => (sourceUnlabeledCount n:ℝ)/(n:ℝ)^5) atTop (𝓝 (markedExpMass.toReal/2880)) := by
  simpa only [source_count_eq] using unlabeled_asymptotic

end TetrahedronUnlabeled

namespace TetrahedronFinal
open TetrahedronGeometry TetrahedronUnlabeled Filter
open scoped Topology

/-- East, Hendriksen and Park's original Conjecture 4.1, with the quotient
by all vertex relabelings and without a numerical approximation. -/
theorem ehp_conjecture_4_1_false :
    ¬ Tendsto (fun n : ℕ => (sourceUnlabeledCount n:ℝ)/(n:ℝ)^5) atTop
      (𝓝 (1/(229024:ℝ))) := by
  intro h
  have hh := tendsto_nhds_unique source_unlabeled_asymptotic h
  linarith only [marked_mass_below_conjecture, hh]

/-- Unlabeled form, with the two sides divided exactly as in the paper. -/
theorem ehp_conjecture_4_1_ratio_false :
    ¬ Tendsto (fun n : ℕ => (sourceUnlabeledCount n:ℝ)/((n:ℝ)^5/229024))
      atTop (𝓝 1) := by
  intro h
  apply ehp_conjecture_4_1_false
  convert h.const_mul (1/(229024:ℝ)) using 1
  · funext n
    simp [div_eq_mul_inv,mul_inv_rev]
    ring
  · norm_num

end TetrahedronFinal
theorem OMA.disproof : ¬ (type_of% @OMA.S_east_hendriksen_park_tetrahedron_constant.main) := by
  exact TetrahedronFinal.ehp_conjecture_4_1_false
