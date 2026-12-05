import OMAStatements.S_common_map_von_mises_rigidity
import Mathlib

/-! Hrishikesh Huilgolkar, with AI assistance. The proof recovers the conditional
input from independent draws at antipodal output labels on the complex unit circle. -/

/-! # Three von Mises tests for a common transformation of the circle

Author: Hrishikesh Huilgolkar. Based on the three-input argument in
`von-mises-transformations/circle.md`, responding to Igor's MathOverflow question 173099.
-/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped ENNReal

namespace VonMises

scoped instance circleMeas : MeasurableSpace Circle := borel Circle
scoped instance circleBorel : BorelSpace Circle := ⟨rfl⟩

/-- Haar measure on the unit circle. Its scale disappears upon exponential tilting. -/
abbrev arc : Measure Circle := Measure.haar

/-- The log weight in Cartesian natural parameters. -/
def score (p : ℝ × ℝ) (x : Circle) := p.1 * (x : ℂ).re + p.2 * (x : ℂ).im

theorem continuous_score (p : ℝ × ℝ) : Continuous (score p) :=
  (continuous_const.mul (Complex.continuous_re.comp continuous_subtype_val)).add
    (continuous_const.mul (Complex.continuous_im.comp continuous_subtype_val))

/-- The actual normalized von Mises probability, including uniform at parameter zero. -/
def law (p : ℝ × ℝ) : Measure Circle := arc.tilted (score p)

theorem score_int (p : ℝ × ℝ) (μ : Measure Circle) [IsFiniteMeasure μ] :
    Integrable (fun x => Real.exp (score p x)) μ :=
  (continuous_score p).rexp.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

instance (p : ℝ × ℝ) : IsProbabilityMeasure (law p) :=
  isProbabilityMeasure_tilted (score_int p arc)

theorem retilt (p q : ℝ × ℝ) :
    (law p).tilted (score (q-p)) = law q := by
  rw [law, tilted_tilted (score_int p arc)]
  congr 1
  ext x
  simp [score]
  ring

private theorem logratio (p q : ℝ × ℝ) :
    ∃ k : ℝ, (fun x => Real.log (((law q).rnDeriv (law p) x).toReal)) =ᵐ[law p]
      fun x => score (q-p) x + k := by
  obtain h := log_rnDeriv_tilted_left_self (score_int (q-p) (law p))
  rw [retilt] at h
  exact ⟨_, h.trans <| ae_of_all _ fun x => sub_eq_add_neg _ _⟩

/-- Equality of genuinely pushed-forward laws gives the two log likelihoods up to an
additive constant. Measurable embeddings suffice. -/
theorem likelihood_contrast {T : Circle → Circle} (hT : MeasurableEmbedding T)
    {p q u v : ℝ × ℝ} (hp : (law p).map T = law u) (hq : (law q).map T = law v) :
    ∃ k : ℝ, ∀ᵐ (x : Circle) ∂arc, score (q-p) x = k + score (v-u) (T x) := by
  obtain ⟨a, ha⟩ := logratio p q
  obtain ⟨b, hb⟩ := logratio u v
  have hmap := hT.rnDeriv_map (law q) (law p)
  rw [hp, hq] at hmap
  rw [← hp, Filter.EventuallyEq, hT.ae_map_iff] at hb
  refine ⟨b-a, (absolutelyContinuous_tilted (score_int p arc)).ae_le ?_⟩
  filter_upwards [ha, hb, hmap] with x hx hy hz
  rw [hp] at hy
  rw [hz] at hy
  linarith

private def pt (u v : ℝ) (h : u^2+v^2=1) : Circle :=
  ⟨⟨u,v⟩, mem_sphere_zero_iff_norm.mpr <| by
    have h' : Complex.normSq ⟨u,v⟩ = 1 := by simpa [Complex.normSq_apply, pow_two] using h
    rw [Complex.normSq_eq_norm_sq] at h'
    nlinarith [norm_nonneg (⟨u,v⟩ : ℂ)]⟩

private theorem norm_identity (x : Circle) : (x : ℂ).re^2+(x : ℂ).im^2=1 := by
  simpa [Complex.normSq_apply, pow_two] using x.normSq_coe

theorem full (p : ℝ × ℝ) : arc ≪ law p :=
  absolutelyContinuous_tilted (score_int p arc)

/-- An almost-everywhere affine inverse on the unit circle, with full-support input
and output laws, comes from a rotation or a reflection. -/
theorem affine_rigidity (T : Circle → Circle) (hT : Measurable T)
    {p u : ℝ × ℝ} (hpush : (law p).map T = law u)
    (a b c d e f : ℝ)
    (hx : ∀ᵐ (x : Circle) ∂arc,
        (x:ℂ).re = a + c*(T x:ℂ).re + e*(T x:ℂ).im ∧
        (x:ℂ).im = b + d*(T x:ℂ).re + f*(T x:ℂ).im) :
    ∃ w : Circle, (∀ᵐ (x : Circle) ∂arc, T x = w*x) ∨ (∀ᵐ (x : Circle) ∂arc, T x = w*x⁻¹) := by
  let F (y : Circle) := (a+c*(y:ℂ).re+e*(y:ℂ).im)^2 + (b+d*(y:ℂ).re+f*(y:ℂ).im)^2
  have hF : ∀ y, F y = 1 := by
    have hy : ∀ᵐ x ∂(law p), F (T x) = 1 := by
      filter_upwards [(tilted_absolutelyContinuous arc (score p)).ae_le hx] with x h
      simpa only [F, ← h.1, ← h.2] using norm_identity x
    have hy' : ∀ᵐ y ∂((law p).map T), F y = 1 := (ae_map_iff hT.aemeasurable (measurableSet_eq_fun (show Measurable F by dsimp [F]; fun_prop) measurable_const)).mpr hy
    rw [hpush] at hy'
    have hall : F = fun _ => 1 := Measure.eq_of_ae_eq ((full u).ae_le hy')
      (by dsimp [F]; fun_prop) continuous_const
    exact congrFun hall
  have hm := hF (pt (-1) 0 (by norm_num))
  have hp' := hF (pt 1 0 (by norm_num))
  have hj := hF (pt 0 1 (by norm_num))
  have hn := hF (pt 0 (-1) (by norm_num))
  have hh := hF (pt (3/5) (4/5) (by norm_num))
  dsimp [F,pt] at hm hp' hj hn hh
  have hac : a*c+b*d=0 := by nlinarith only [hp',hm]
  have hae : a*e+b*f=0 := by nlinarith only [hj,hn]
  have hcenter : ∀ x : Circle, a*(x:ℂ).re+b*(x:ℂ).im = a^2+b^2 := by
    have hf : (fun x : Circle => a*(x:ℂ).re+b*(x:ℂ).im) = fun _ => a^2+b^2 := by
      apply Measure.eq_of_ae_eq (μ:=arc) _ (by fun_prop) continuous_const
      filter_upwards [hx] with x h
      rw [h.1, h.2]
      linear_combination (T x:ℂ).re * hac + (T x:ℂ).im * hae
    exact congrFun hf
  have ha := hcenter (pt 1 0 (by norm_num))
  have hb := hcenter (pt (-1) 0 (by norm_num))
  dsimp [pt] at ha hb
  have ha0 : a = 0 := by linarith
  subst a
  have hb0 : b = 0 := by nlinarith
  subst b
  have hc : c^2+d^2=1 := by nlinarith only [hp']
  have he : e^2+f^2=1 := by nlinarith only [hj]
  have ho : c*e+d*f=0 := by nlinarith only [hh,hc,he]
  let s := c*f-d*e
  have hs : s^2=1 := by
    dsimp [s]
    linear_combination (e^2+f^2)*hc + he - (c*e+d*f)*ho
  have h1 : s*c=f := by dsimp [s]; linear_combination f*hc - d*ho
  have h2 : s*d= -e := by dsimp [s]; linear_combination c*ho + (-e)*hc
  have hsign : (s-1)*(s+1)=0 := by nlinarith only [hs]
  rcases mul_eq_zero.mp hsign with hs'|hs'
  · have hs' : s=1 := by linarith only [hs']
    rw [hs',one_mul] at h1 h2
    refine ⟨pt c (-d) (by nlinarith), Or.inl ?_⟩
    filter_upwards [hx] with x h
    apply Circle.ext
    rw [Circle.coe_mul]
    apply Complex.ext <;> simp only [Complex.mul_re,Complex.mul_im] <;>
      dsimp [pt] <;> rw [h.1,h.2] <;> rw [← h1, ← (show -d=e by linarith only [h2])] <;>
      first | linear_combination (-(T x:ℂ).re)*hc | linear_combination (-(T x:ℂ).im)*hc
  · have hs' : s= -1 := by linarith only [hs']
    rw [hs',neg_one_mul] at h1 h2
    refine ⟨pt c d hc, Or.inr ?_⟩
    filter_upwards [hx] with x h
    apply Circle.ext
    rw [Circle.coe_mul,Circle.coe_inv_eq_conj]
    apply Complex.ext <;> simp only [Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im] <;>
      dsimp [pt] <;> rw [h.1,h.2] <;> rw [← h1, ← neg_inj.mp h2] <;>
      first | linear_combination (-(T x:ℂ).re)*hc | linear_combination (-(T x:ℂ).im)*hc
/-- Three actual von Mises laws with affinely independent natural parameters
determine any injective Borel preserver up to one orthogonal motion, almost surely. -/
theorem three_laws {T : Circle → Circle} (hm : Measurable T) (hi : Function.Injective T)
    {p q r u v w : ℝ × ℝ}
    (indep : (q-p).1*(r-p).2 - (q-p).2*(r-p).1 ≠ 0)
    (hp : (law p).map T = law u) (hq : (law q).map T = law v)
    (hr : (law r).map T = law w) :
    ∃ z : Circle, (∀ᵐ (x : Circle) ∂arc, T x = z*x) ∨ (∀ᵐ (x : Circle) ∂arc, T x = z*x⁻¹) := by
  have hT := hm.measurableEmbedding hi
  obtain ⟨a,ha⟩ := likelihood_contrast hT hp hq
  obtain ⟨b,hb⟩ := likelihood_contrast hT hp hr
  let D := (q-p).1*(r-p).2 - (q-p).2*(r-p).1
  let solveX (A B : ℝ) := (A*(r-p).2 - B*(q-p).2)/D
  let solveY (A B : ℝ) := ((q-p).1*B - (r-p).1*A)/D
  apply affine_rigidity T hm hp (solveX a b) (solveY a b)
    (solveX (v-u).1 (w-u).1) (solveY (v-u).1 (w-u).1)
    (solveX (v-u).2 (w-u).2) (solveY (v-u).2 (w-u).2)
  filter_upwards [ha,hb] with x h1 h2
  dsimp only [score] at h1 h2
  constructor
  · trans ((a + score (v-u) (T x))*(r-p).2 - (b + score (w-u) (T x))*(q-p).2)/D
    · apply (eq_div_iff (show D ≠ 0 from indep)).2
      dsimp only [D,score]
      linear_combination (r-p).2*h1 - (q-p).2*h2
    · dsimp only [solveX,score]; ring
  · trans ((b + score (w-u) (T x))*(q-p).1 - (a + score (v-u) (T x))*(r-p).1)/D
    · apply (eq_div_iff (show D ≠ 0 from indep)).2
      dsimp only [D,score]
      linear_combination (q-p).1*h2 - (r-p).1*h1
    · dsimp only [solveY,score]; ring

/-- Tilts transported by an arclength-preserving embedding. -/
private theorem transport_score {T : Circle → Circle} (hT : MeasurableEmbedding T)
    (h : MeasurePreserving T arc arc) {p q : ℝ × ℝ}
    (hs : ∀ x, score q (T x) = score p x) : (law p).map T = law q := by
  have hn := h.integral_comp hT (fun x => Real.exp (score q x))
  simp_rw [hs] at hn
  ext s hsm
  rw [hT.map_apply, law, tilted_apply' _ _ (hT.measurable hsm), law, tilted_apply' _ _ hsm]
  rw [hn]
  conv_rhs => rw [← h.map_eq]
  rw [setLIntegral_map hsm]
  · simp_rw [hs, h.map_eq]
  · exact (((continuous_score q).rexp.measurable).div_const _).ennreal_ofReal
  · exact hT.measurable

private def rotated (w : Circle) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((w:ℂ).re*p.1-(w:ℂ).im*p.2, (w:ℂ).im*p.1+(w:ℂ).re*p.2)

theorem rotation_law (w : Circle) (p : ℝ × ℝ) :
    (law p).map (fun x => w*x) = law (rotated w p) := by
  apply transport_score ((MeasurableEquiv.mulLeft w).measurableEmbedding) (measurePreserving_mul_left arc w)
  intro x
  change score (rotated w p) (w*x) = score p x
  simp only [rotated,score,Circle.coe_mul,Complex.mul_re,Complex.mul_im]
  linear_combination (p.1*(x:ℂ).re+p.2*(x:ℂ).im)*norm_identity w

theorem inversion_law (p : ℝ × ℝ) :
    (law p).map (fun x => x⁻¹) = law (p.1,-p.2) := by
  apply transport_score (MeasurableEquiv.inv Circle).measurableEmbedding (Measure.measurePreserving_inv arc)
  intro x
  change score (p.1,-p.2) x⁻¹ = score p x
  simp [score]

theorem reflection_law (w : Circle) (p : ℝ × ℝ) :
    (law p).map (fun x => w*x⁻¹) = law (rotated w (p.1,-p.2)) := by
  rw [← rotation_law, ← inversion_law, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- A fixed measurable injection preserves the whole positive-concentration family exactly
when it agrees arclength-almost everywhere with a rotation or a reflection. -/
theorem common_injective_iff {T : Circle → Circle} (hm : Measurable T)
    (hi : Function.Injective T) :
    (∀ p : ℝ × ℝ, p ≠ 0 → ∃ q : ℝ × ℝ, q ≠ 0 ∧ (law p).map T = law q) ↔
    ∃ w : Circle, (∀ᵐ (x : Circle) ∂arc, T x = w*x) ∨
      (∀ᵐ (x : Circle) ∂arc, T x = w*x⁻¹) := by
  constructor
  · intro all
    obtain ⟨u,_,hu⟩ := all (1,1) (by norm_num)
    obtain ⟨v,_,hv⟩ := all (2,1) (by norm_num)
    obtain ⟨w,_,hw⟩ := all (1,2) (by norm_num)
    exact three_laws hm hi (by norm_num) hu hv hw
  · rintro ⟨w,h|h⟩ p hp
    · refine ⟨rotated w p, ?_, (Measure.map_congr ((tilted_absolutelyContinuous arc _).ae_le h)).trans
        (rotation_law w p)⟩
      intro heq
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      dsimp [rotated] at h1 h2
      apply hp
      apply Prod.ext
      · change p.1 = 0
        linear_combination (w:ℂ).re*h1 + (w:ℂ).im*h2 - p.1*norm_identity w
      · change p.2 = 0
        linear_combination (w:ℂ).re*h2 - (w:ℂ).im*h1 - p.2*norm_identity w
    · refine ⟨rotated w (p.1,-p.2), ?_, (Measure.map_congr ((tilted_absolutelyContinuous arc _).ae_le h)).trans
        (reflection_law w p)⟩
      intro heq
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      dsimp [rotated] at h1 h2
      apply hp
      apply Prod.ext
      · change p.1 = 0
        linear_combination (w:ℂ).re*h1 + (w:ℂ).im*h2 - p.1*norm_identity w
      · change p.2 = 0
        linear_combination (w:ℂ).im*h1 - (w:ℂ).re*h2 - p.2*norm_identity w

end VonMises

/-! # Conditional von Mises weights and antipodal chords -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Complex
open scoped ENNReal ComplexConjugate ProbabilityTheory

namespace VonMises

def posterior (T : Circle → Circle) (p : ℝ × ℝ) : Kernel Circle Circle :=
  condDistrib id T (law p)

instance (T : Circle → Circle) (p : ℝ × ℝ) : IsMarkovKernel (posterior T p) :=
  inferInstanceAs (IsMarkovKernel (condDistrib id T (law p)))

theorem joint (T : Circle → Circle) (p : ℝ × ℝ) :
    ((law p).map T) ⊗ₘ (posterior T p) = (law p).map (fun x => (T x, x)) :=
  compProd_map_condDistrib aemeasurable_id

theorem posterior_fiber {T : Circle → Circle} (hm : Measurable T) (p : ℝ × ℝ) :
    ∀ᵐ y ∂((law p).map T), ∀ᵐ x ∂(posterior T p y), T x = y := by
  apply Measure.ae_ae_of_ae_compProd (p:=fun t : Circle × Circle => T t.2 = t.1)
  rw [joint]
  apply (ae_map_iff (hm.prodMk measurable_id).aemeasurable
    (measurableSet_eq_fun (hm.comp measurable_snd) measurable_fst)).2
  exact ae_of_all _ fun _ => rfl

def ell (t : ℝ × ℝ) (μ : Measure Circle) := ∫ x, Real.exp (score t x) ∂μ

theorem ell_pos (t : ℝ × ℝ) (μ : Measure Circle) [IsFiniteMeasure μ] [NeZero μ] :
    0 < ell t μ := integral_exp_pos (score_int t μ)

private theorem tilt_push {T : Circle → Circle} (hm : Measurable T) (p t : ℝ × ℝ) :
    ((law p).tilted (score t)).map T =
      ((law p).map T).withDensity (fun y =>
        ENNReal.ofReal (ell t (posterior T p y) / ell t (law p))) := by
  let W (x : Circle) := ENNReal.ofReal (Real.exp (score t x) / ell t (law p))
  have hW : Measurable W := ((continuous_score t).rexp.measurable.div_const _).ennreal_ofReal
  have hh (y : Circle) : ∫⁻ x, W x ∂(posterior T p y) =
      ENNReal.ofReal (ell t (posterior T p y) / ell t (law p)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal ((score_int t _).div_const _) (ae_of_all _ fun x => div_nonneg (Real.exp_pos _).le (ell_pos t (law p)).le)]
    rw [integral_div]
    rfl
  ext s hs
  rw [Measure.map_apply hm hs, tilted_apply' _ _ (hm hs), withDensity_apply _ hs]
  change (∫⁻ x in T ⁻¹' s, W x ∂law p) = _
  simp_rw [← hh]
  have h := Measure.setLIntegral_compProd (μ:=(law p).map T) (κ:=posterior T p)
    (f:=fun v : Circle × Circle => W v.2) (hW.comp measurable_snd) hs MeasurableSet.univ
  rw [joint] at h
  have hmap := setLIntegral_map (μ:=law p) (f:=fun v : Circle × Circle => W v.2)
    (g:=fun x : Circle => (T x,x)) (hs.prod MeasurableSet.univ) (hW.comp measurable_snd)
    (hm.prodMk measurable_id)
  rw [hmap] at h
  simpa [Set.preimage,Set.prod] using h

/-- Conditional transform given the output, measured against a fixed positive input law. -/
theorem posterior_exp {T : Circle → Circle} (hm : Measurable T)
    {p q u v : ℝ × ℝ} (hp : (law p).map T = law u) (hq : (law q).map T = law v) :
    ∃ c : ℝ, 0 < c ∧ ∀ᵐ y ∂arc, ell (q-p) (posterior T p y) =
      c * Real.exp (score (v-u) y) := by
  have h := tilt_push hm p (q-p)
  rw [retilt p q, hq, hp, ← retilt u v, Measure.tilted] at h
  have hk : Measurable (fun y => ell (q-p) (posterior T p y)) :=
    ((continuous_score _).rexp.stronglyMeasurable.integral_kernel).measurable
  have h' := (withDensity_eq_iff_of_sigmaFinite
    (((continuous_score _).rexp.measurable.div_const _).ennreal_ofReal.aemeasurable)
    ((hk.div_const _).ennreal_ofReal.aemeasurable)).mp h
  refine ⟨ell (q-p) (law p) / ell (v-u) (law u), div_pos (ell_pos _ _) (ell_pos _ _), ?_⟩
  filter_upwards [(full u).ae_le h'] with y hy
  have hreal := congrArg ENNReal.toReal hy
  change (ENNReal.ofReal (Real.exp (score (v-u) y) / ell (v-u) (law u))).toReal =
    (ENNReal.ofReal (ell (q-p) (posterior T p y) / ell (q-p) (law p))).toReal at hreal
  rw [ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le (ell_pos _ _).le),
    ENNReal.toReal_ofReal (div_nonneg (ell_pos _ _).le (ell_pos _ _).le)] at hreal
  field_simp [(ell_pos (q-p) (law p)).ne', (ell_pos (v-u) (law u)).ne'] at hreal ⊢
  linarith only [hreal]

/-- A nonzero complex chord-sum determines its two unit endpoints up to exchange. -/
theorem chord_unique {x y z w : Circle}
    (hn : (x:ℂ)+(y:ℂ) ≠ 0) (hs : (x:ℂ)+(y:ℂ) = (z:ℂ)+(w:ℂ)) :
    (x=z ∧ y=w) ∨ (x=w ∧ y=z) := by
  have hp (a b : Circle) : (conj ((a:ℂ)+(b:ℂ)))*((a:ℂ)*(b:ℂ)) = (a:ℂ)+(b:ℂ) := by
    rw [map_add, ← Circle.coe_inv_eq_conj, ← Circle.coe_inv_eq_conj, Circle.coe_inv, Circle.coe_inv]
    field_simp
    ring
  have hprod : (x:ℂ)*(y:ℂ) = (z:ℂ)*(w:ℂ) := by
    apply mul_left_cancel₀ (a:=conj ((x:ℂ)+(y:ℂ))) ((map_ne_zero (starRingEnd ℂ)).mpr hn)
    rw [hp x y, hs, hp z w]
  have root : ((x:ℂ)-(z:ℂ))*((x:ℂ)-(w:ℂ))=0 := by
    linear_combination (x:ℂ)*hs - hprod
  rcases mul_eq_zero.mp root with h|h
  · have hx := sub_eq_zero.mp h
    exact Or.inl ⟨Circle.ext hx,Circle.ext (by linear_combination hs-hx)⟩
  · have hx := sub_eq_zero.mp h
    exact Or.inr ⟨Circle.ext hx,Circle.ext (by linear_combination hs-hx)⟩

end VonMises

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Complex
namespace VonMises

def chord (x : Circle × Circle) : ℂ := (x.1:ℂ)+(x.2:ℂ)
theorem continuous_chord : Continuous chord :=
  (continuous_subtype_val.comp continuous_fst).add (continuous_subtype_val.comp continuous_snd)

def chordLaw (μ ν : Measure Circle) : Measure ℂ := (μ.prod ν).map chord

private theorem mgf_chord (μ ν : Measure Circle) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (L : StrongDual ℝ ℂ) (t : ℝ) :
    mgf (fun x : Circle × Circle => L (chord x)) (μ.prod ν) t =
    (∫ x, Real.exp (score (t*L 1,t*L I) x) ∂μ) *
    (∫ x, Real.exp (score (t*L 1,t*L I) x) ∂ν) := by
  have hL (x : Circle) : t*L (x:ℂ) = score (t*L 1,t*L I) x := by
    have hz : (x:ℂ).re • (1:ℂ) + (x:ℂ).im • I = (x:ℂ) := by
      simpa only [Complex.real_smul,mul_one] using Complex.re_add_im (x:ℂ)
    conv_lhs => rw [← hz, map_add,map_smul,map_smul]
    dsimp [score]
    ring
  rw [mgf, ← integral_prod_mul]
  congr 1
  funext x
  change Real.exp (t * L ((x.1:ℂ)+(x.2:ℂ))) = _
  rw [map_add,mul_add,hL,hL,Real.exp_add]

/-- On the circle, products of all the exponential moments determine the law of the chord sum. -/
theorem chordLaw_eq {μ ν μ' ν' : Measure Circle}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure μ'] [IsProbabilityMeasure ν']
    (h : ∀ u : ℝ × ℝ,
      (∫ a, Real.exp (score u a) ∂μ)*(∫ b, Real.exp (score u b) ∂ν) =
      (∫ a, Real.exp (score u a) ∂μ')*(∫ b, Real.exp (score u b) ∂ν')) :
    chordLaw μ ν = chordLaw μ' ν' := by
  let : IsFiniteMeasure (chordLaw μ ν) := inferInstanceAs (IsFiniteMeasure ((μ.prod ν).map chord))
  let : IsFiniteMeasure (chordLaw μ' ν') := inferInstanceAs (IsFiniteMeasure ((μ'.prod ν').map chord))
  apply Measure.ext_of_charFunDual
  funext L
  rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one]
  let X := fun x : Circle × Circle => L (chord x)
  have hx : Continuous X := L.continuous.comp continuous_chord
  have hmg : mgf X (μ.prod ν) = mgf X (μ'.prod ν') :=
    funext fun t => (mgf_chord μ ν L t).trans ((h _).trans (mgf_chord μ' ν' L t).symm)
  have hint : integrableExpSet X (μ.prod ν) = univ := by
    ext t
    simp only [mem_univ, iff_true, integrableExpSet, mem_ofPred_eq]
    exact (continuous_const.mul hx).rexp.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hh := eqOn_complexMGF_of_mgf hmg (x := (1:ℝ)*Complex.I) (by simp [hint])
  rw [complexMGF_mul_I hx.aemeasurable,complexMGF_mul_I hx.aemeasurable] at hh
  simpa [chordLaw,Measure.map_map L.continuous.measurable continuous_chord.measurable,Function.comp_def,X] using hh

end VonMises

/-! # Measurable maps preserving the von Mises family

Compare the chord laws of conditional draws at two distinct antipodal pairs.
Their common law must concentrate at zero. This forces almost every
conditional input law to concentrate at a single point.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Complex
open scoped ENNReal ProbabilityTheory

namespace VonMises

private def chordFiber (T : Circle → Circle) (a : Circle) :=
  {v : Circle × Circle | T v.1 = a ∧ T v.2 = -a ∧ chord v ≠ 0}

private theorem chordFiber_meas {T : Circle → Circle} (hm : Measurable T) (a : Circle) :
    MeasurableSet (chordFiber T a) :=
  (measurableSet_eq_fun (hm.comp measurable_fst) measurable_const).inter
    ((measurableSet_eq_fun (hm.comp measurable_snd) measurable_const).inter
    (measurableSet_eq_fun continuous_chord.measurable measurable_const).compl)

private theorem chordFiber_inj (T : Circle → Circle) (a : Circle) : InjOn chord (chordFiber T a) := by
  intro x hx y hy he
  obtain h|h := chord_unique hx.2.2 he
  · exact Prod.ext h.1 h.2
  · exact False.elim <| (Circle.neg_ne_self a) <| hy.2.1.symm.trans ((congrArg T h.1).symm.trans hx.1)

private def visibleChords (T : Circle → Circle) (a : Circle) := insert (0:ℂ) (chord '' chordFiber T a)

private theorem visibleChords_meas {T : Circle → Circle} (hm : Measurable T) (a : Circle) :
    MeasurableSet (visibleChords T a) :=
  ((chordFiber_meas hm a).image_of_measurable_injOn continuous_chord.measurable (chordFiber_inj _ _)).insert _

private theorem fibers_visible {T : Circle → Circle} (hm : Measurable T) (a : Circle)
    (μ ν : Measure Circle) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hx : ∀ᵐ x ∂μ, T x = a) (hy : ∀ᵐ y ∂ν, T y = -a) :
    ∀ᵐ s ∂(chordLaw μ ν), s ∈ visibleChords T a := by
  apply (ae_map_iff continuous_chord.measurable.aemeasurable (visibleChords_meas hm a)).2
  filter_upwards [((Measure.quasiMeasurePreserving_fst (μ:=μ) (ν:=ν)).ae hx),
    ((Measure.quasiMeasurePreserving_snd (μ:=μ) (ν:=ν)).ae hy)] with v hv hw
  by_cases h : chord v = 0
  · exact Or.inl h
  · exact Or.inr ⟨v,⟨hv,hw,h⟩,rfl⟩

private theorem separates (T : Circle → Circle) {a b : Circle} (h : b ≠ a) (h' : b ≠ -a)
    {v : ℂ} (hx : v ∈ visibleChords T a) (hy : v ∈ visibleChords T b) : v=0 := by
  rcases hx with e|⟨x,hx,hxs⟩
  · exact e
  rcases hy with e|⟨y,hy,hys⟩
  · exact e
  obtain e|e := chord_unique hx.2.2 (hxs.trans hys.symm)
  · exact False.elim <| h (hy.1.symm.trans ((congrArg T e.1).symm.trans hx.1))
  · exact False.elim <| h' (hy.1.symm.trans ((congrArg T e.2).symm.trans hx.2.1))

private theorem ell_cont (μ : Measure Circle) [IsFiniteMeasure μ] :
    Continuous (fun t => ell t μ) := by
  have h : Continuous (fun v : (ℝ × ℝ) × Circle => Real.exp (score v.1 v.2)) := by
    unfold score
    fun_prop
  simpa [ell] using (continuous_parametric_integral_of_continuous (μ:=μ)
    (f:=fun t x => Real.exp (score t x)) h (isCompact_univ (X:=Circle)))

private def base : ℝ × ℝ := (Real.pi,0)
private def coord (q : ℚ × ℚ) : ℝ × ℝ := (q.1,q.2)

private theorem base_ne (q : ℚ × ℚ) : base + coord q ≠ 0 := by
  intro h
  have h' := congrArg Prod.fst h
  change Real.pi + (q.1:ℝ) = 0 at h'
  apply (irrational_pi.ne_rat (-q.1))
  push_cast
  linarith

/-- Countable set of nonzero tests, a rational translate of (π,0) in natural-parameter space. -/
def testParameter (q : ℚ × ℚ) := base + coord q

private theorem posterior_is_point_mass {T : Circle → Circle} (hm : Measurable T)
    (all : ∀ q : ℚ × ℚ, ∃ v, (law (testParameter q)).map T = law v) {u : ℝ × ℝ}
    (hp : (law base).map T = law u) :
    ∀ᵐ y ∂arc, ∃ z : Circle, ∀ᵐ x ∂posterior T base y, x=z := by
  let K := posterior T base
  have hq (q : ℚ × ℚ) : ∃ (c : ℝ) (v : ℝ × ℝ),
      ∀ᵐ y ∂arc, ell (coord q) (K y) = c * Real.exp (score v y) := by
    obtain ⟨v,hv⟩ := all q
    change (law (base+coord q)).map T = law v at hv
    obtain ⟨c,_,h⟩ := posterior_exp hm hp hv
    exact ⟨c,v-u,by simpa [K] using h⟩
  choose C B hC using hq
  have hneg : MeasurePreserving (fun x : Circle => -x) arc arc := by
    convert measurePreserving_mul_left arc (-1 : Circle) using 1
    ext x
    simp
  have hA := ae_all_iff.2 hC
  let g (y : Circle) := ∀ q : ℚ × ℚ,
    ell (coord q) (K y) * ell (coord q) (K (-y)) = C q ^ 2
  have hg : ∀ᵐ y ∂arc, g y := by
    filter_upwards [hA,hneg.quasiMeasurePreserving.ae hA] with y hy hy'
    intro q
    rw [hy q, hy' q]
    have hscore : score (B q) (-y) = -score (B q) y := by
      simp [score]; ring
    rw [hscore,Real.exp_neg]
    field_simp
  have hF : ∀ᵐ y ∂arc, ∀ᵐ x ∂(K y), T x = y := by
    have h := posterior_fiber hm base
    rw [hp] at h
    exact (full u).ae_le h
  have hh := hg.and (hF.and (hneg.quasiMeasurePreserving.ae hF))
  filter_upwards [hh] with y hy
  let : Nontrivial Circle := ⟨⟨-1,1,Circle.neg_ne_self _⟩⟩
  obtain ⟨z,hz,hzy,hza⟩ := (hh.and ((arc.ae_ne y).and (arc.ae_ne (-y)))).exists
  have he : chordLaw (K y) (K (-y)) = chordLaw (K z) (K (-z)) := by
    apply chordLaw_eq
    intro t
    have hd : DenseRange coord :=
      (Rat.denseRange_cast (𝕜:=ℝ)).prodMap (Rat.denseRange_cast (𝕜:=ℝ))
    exact hd.induction_on t
      (isClosed_eq ((ell_cont (K y)).mul (ell_cont (K (-y))))
        ((ell_cont (K z)).mul (ell_cont (K (-z)))))
      (fun q => (hy.1 q).trans (hz.1 q).symm)
  have yvis := fibers_visible hm y (K y) (K (-y)) hy.2.1 hy.2.2
  have zvis := fibers_visible hm z (K z) (K (-z)) hz.2.1 hz.2.2
  rw [← he] at zvis
  have hf : ∀ᵐ v ∂chordLaw (K y) (K (-y)), v=0 := by
    filter_upwards [yvis,zvis] with v h1 h2 using separates T hzy hza h1 h2
  have hzero := (ae_map_iff continuous_chord.measurable.aemeasurable (measurableSet_singleton (0:ℂ))).1 hf
  have hrev := (Measure.ae_ae_comm (p:=fun x z : Circle => chord (x,z)=0)
    (measurableSet_eq_fun continuous_chord.measurable measurable_const)).1
      (Measure.ae_ae_of_ae_prod hzero)
  obtain ⟨v,hv⟩ := hrev.exists
  refine ⟨-v, ?_⟩
  filter_upwards [hv] with x hx
  exact Circle.ext (show (x:ℂ) = -(v:ℂ) by
    change (x:ℂ)+(v:ℂ)=0 at hx
    linear_combination hx)

private theorem raw_contrast {T : Circle → Circle} (hm : Measurable T) {u : ℝ × ℝ}
    (hp : (law base).map T = law u)
    (hdir : ∀ᵐ y ∂arc, ∃ z : Circle, ∀ᵐ x ∂posterior T base y, x=z)
    (t v : ℝ × ℝ) (hq : (law (base+t)).map T = law v) :
    ∃ a : ℝ, ∀ᵐ x ∂arc, score t x = a+score (v-u) (T x) := by
  obtain ⟨c,hpos,hc⟩ := posterior_exp hm hp hq
  simp only [add_sub_cancel_left] at hc
  have hpost : ∀ᵐ y ∂((law base).map T), ∀ᵐ x ∂posterior T base y,
      score t x = Real.log c + score (v-u) y := by
    rw [hp]
    apply (tilted_absolutelyContinuous arc (score u)).ae_le
    filter_upwards [hc,hdir] with y hy ⟨z,hz⟩
    have hval : ell t (posterior T base y) = Real.exp (score t z) := by
      unfold ell
      calc
        _ = ∫ _ : Circle, Real.exp (score t z) ∂posterior T base y := by
          apply integral_congr_ae
          filter_upwards [hz] with x hx using by rw [hx]
        _ = _ := by simp
    rw [hval] at hy
    have hlog := congrArg Real.log hy
    rw [Real.log_exp,Real.log_mul hpos.ne' (Real.exp_pos _).ne',Real.log_exp] at hlog
    filter_upwards [hz] with x hx using hx ▸ hlog
  have hpair := Measure.ae_compProd_of_ae_ae (p:=fun z : Circle × Circle =>
    score t z.2 = Real.log c + score (v-u) z.1)
    (measurableSet_eq_fun ((continuous_score t).measurable.comp measurable_snd)
      (measurable_const.add ((continuous_score _).measurable.comp measurable_fst))) hpost
  rw [joint] at hpair
  exact ⟨Real.log c, (full base).ae_le (ae_of_ae_map (hm.prodMk measurable_id).aemeasurable hpair)⟩

/-- Necessity for every Borel measurable deterministic map, with no invertibility hypothesis.
Outputs may even include the uniform member of the natural exponential family. -/
theorem countable_tests_rigid {T : Circle → Circle} (hm : Measurable T)
    (all : ∀ q : ℚ × ℚ, ∃ v, (law (testParameter q)).map T = law v) :
    ∃ w : Circle, (∀ᵐ (x : Circle) ∂arc, T x = w*x) ∨
      (∀ᵐ (x : Circle) ∂arc, T x = w*x⁻¹) := by
  obtain ⟨u,hu⟩ := all (0,0)
  have hzero : testParameter (0,0) = base := by simp [testParameter,coord, Prod.mk_zero_zero]
  rw [hzero] at hu
  have hd := posterior_is_point_mass hm all hu
  obtain ⟨v,hv⟩ := all (1,0)
  obtain ⟨w,hw⟩ := all (0,1)
  simp only [testParameter, coord, Rat.cast_zero, Rat.cast_one] at hv hw
  obtain ⟨a,ha⟩ := raw_contrast hm hu hd (1,0) v hv
  obtain ⟨b,hb⟩ := raw_contrast hm hu hd (0,1) w hw
  apply affine_rigidity T hm hu a b (v-u).1 (w-u).1 (v-u).2 (w-u).2
  filter_upwards [ha,hb] with x hx hy
  constructor <;> simp [score] at hx hy ⊢ <;> linarith

theorem common_map_rigid {T : Circle → Circle} (hm : Measurable T)
    (all : ∀ q : ℝ × ℝ, q ≠ 0 → ∃ v, (law q).map T = law v) :
    ∃ w : Circle, (∀ᵐ (x : Circle) ∂arc, T x = w*x) ∨
      (∀ᵐ (x : Circle) ∂arc, T x = w*x⁻¹) :=
  countable_tests_rigid hm (fun q => all _ (base_ne q))

/-- The full family-preservation equivalence for the positive-concentration circle laws. -/
theorem common_map_iff {T : Circle → Circle} (hm : Measurable T) :
    (∀ p : ℝ × ℝ, p ≠ 0 → ∃ q : ℝ × ℝ, q ≠ 0 ∧ (law p).map T = law q) ↔
    ∃ w : Circle, (∀ᵐ (x : Circle) ∂arc, T x = w*x) ∨
      (∀ᵐ (x : Circle) ∂arc, T x = w*x⁻¹) := by
  constructor
  · intro all
    apply common_map_rigid hm
    intro q hq
    obtain ⟨v,_,hv⟩ := all q hq
    exact ⟨v,hv⟩
  · rintro ⟨w,h|h⟩ p hp
    · have hsym := (common_injective_iff (T:=fun x : Circle => w*x) (by fun_prop)
        (mul_right_injective w)).2 ⟨w,Or.inl EventuallyEq.rfl⟩ p hp
      obtain ⟨q,hq,he⟩ := hsym
      exact ⟨q,hq,(Measure.map_congr ((tilted_absolutelyContinuous arc _).ae_le h)).trans he⟩
    · have hsym := (common_injective_iff (T:=fun x : Circle => w*x⁻¹) (by fun_prop)
        ((mul_right_injective w).comp inv_injective)).2 ⟨w,Or.inr EventuallyEq.rfl⟩ p hp
      obtain ⟨q,hq,he⟩ := hsym
      exact ⟨q,hq,(Measure.map_congr ((tilted_absolutelyContinuous arc _).ae_le h)).trans he⟩

/-- The Cartesian natural parameter of a circle law is identifiable. -/
theorem law_injective : Function.Injective law := by
  intro p q h
  have hp := log_rnDeriv_tilted_left_self (score_int p arc)
  have hq := log_rnDeriv_tilted_left_self (score_int q arc)
  change (fun x => Real.log (((law p).rnDeriv arc x).toReal)) =ᵐ[arc] _ at hp
  change (fun x => Real.log (((law q).rnDeriv arc x).toReal)) =ᵐ[arc] _ at hq
  rw [h] at hp
  have eq := Measure.eq_of_ae_eq (hp.symm.trans hq)
    ((continuous_score p).sub continuous_const) ((continuous_score q).sub continuous_const)
  have re1 := congrFun eq (1:Circle)
  have ren := congrFun eq (-1:Circle)
  let i : Circle := ⟨I, mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩
  have im1 := congrFun eq i
  have imn := congrFun eq (-i)
  simp [score,i] at re1 ren im1 imn
  exact Prod.ext (by linarith) (by linarith)

/-- In any one-map preservation of the family, each input and output have equal
squared concentration. -/
theorem concentration_preserved {T : Circle → Circle} (hm : Measurable T)
    (all : ∀ p : ℝ × ℝ, p ≠ 0 → ∃ q, (law p).map T = law q) {p q : ℝ × ℝ}
    (hpush : (law p).map T = law q) : q.1^2+q.2^2=p.1^2+p.2^2 := by
  obtain ⟨w,hw|hw⟩ := common_map_rigid hm all
  all_goals
    have hn : (w:ℂ).re^2+(w:ℂ).im^2=1 := by
      simpa [Complex.normSq_apply,pow_two] using Circle.normSq_coe w
    have hmap := (Measure.map_congr (mβ:=circleMeas) ((tilted_absolutelyContinuous arc (score p)).ae_le hw))
    change (law p).map T = _ at hmap
    rw [hpush] at hmap
  · have hz := law_injective (hmap.trans (rotation_law w p))
    change q = ((w:ℂ).re*p.1-(w:ℂ).im*p.2,(w:ℂ).im*p.1+(w:ℂ).re*p.2) at hz
    rw [hz]
    dsimp only
    linear_combination (p.1^2+p.2^2)*hn
  · have hz := law_injective (hmap.trans (reflection_law w p))
    change q = ((w:ℂ).re*p.1-(w:ℂ).im*(-p.2),(w:ℂ).im*p.1+(w:ℂ).re*(-p.2)) at hz
    rw [hz]
    dsimp only
    linear_combination (p.1^2+p.2^2)*hn

end VonMises

theorem OMA.solution : type_of% @OMA.S_common_map_von_mises_rigidity.main :=
  fun _ hm => VonMises.common_map_iff hm
