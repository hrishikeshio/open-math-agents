import OMAStatements.S_polygonal_arc_circular_segment_area_ratio
import Mathlib

/-!
# Area comparison for equal-length polygonal and circular arcs

Hrishikesh Huilgolkar. A proof of Dan's proposed sharp area ratio
(Mathematics Stack Exchange 4453332). The upper bound uses a two-edge
inequality and Jensen's inequality for an arbitrary chain. Regular cyclic
chains give simple polygons approaching the bound. Dan supplied the
conjectured constant and the original limiting construction.
-/
namespace PolygonalArc
open OMA.S_polygonal_arc_circular_segment_area_ratio

open Real Set
noncomputable section

def K (q t : ℝ) : ℝ :=
  (1 - q^2 * (sin t)^2) * (tan (q*t) / q) - (1-q^2)*t - q^2*sin t*cos t

private theorem sec_sq {x : ℝ} (h : cos x ≠ 0) : 1/cos x^2 = 1+tan x^2 := by
  rw [tan_eq_sin_div_cos]
  field_simp
  nlinarith only [sin_sq_add_cos_sq x]

theorem derivative_K {q t : ℝ} (hq : q ≠ 0) (hc : cos (q*t) ≠ 0) :
    HasDerivAt (K q) ((cos t*tan (q*t)-q*sin t)^2 +
      (1-q^2)*sin t^2*tan (q*t)^2) t := by
  have ht : HasDerivAt (fun x : ℝ => q*x) q t := by simpa using (hasDerivAt_id t).const_mul q
  have htan := (hasDerivAt_tan hc).comp t ht
  rw [sec_sq hc] at htan
  have hh := (((hasDerivAt_const t (1:ℝ)).sub (((hasDerivAt_sin t).pow 2).const_mul (q^2))).mul
      (htan.div_const q)).sub ((hasDerivAt_id t).const_mul (1-q^2))
  have hh' := hh.sub (((hasDerivAt_sin t).const_mul (q^2)).mul (hasDerivAt_cos t))
  change HasDerivAt (K q) _ t at hh'
  apply hh'.congr_deriv
  dsimp
  field_simp
  ring_nf
  rw [cos_sq']
  ring

theorem K_positive {q t : ℝ} (hq : 0 < q) (hq' : q ≤ 1/2) (ht : 0 < t) (ht' : t < π) :
    0 < K q t := by
  have hcos (x : ℝ) (hx : x ∈ Icc 0 t) : 0 < cos (q*x) := by
    have hx0 : 0 ≤ q*x := mul_nonneg hq.le hx.1
    have hxt : q*x ≤ (1/2)*t := mul_le_mul hq' hx.2 hx.1 (by norm_num)
    apply cos_pos_of_mem_Ioo
    constructor <;> linarith [Real.pi_pos]
  have hc : ContinuousOn (K q) (Icc 0 t) := fun x hx =>
    (derivative_K hq.ne' (hcos x hx).ne').continuousAt.continuousWithinAt
  have hm : StrictMonoOn (K q) (Icc 0 t) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hc
    intro x hx
    rw [interior_Icc] at hx
    have hx' : x ∈ Icc 0 t := ⟨hx.1.le,hx.2.le⟩
    rw [(derivative_K hq.ne' (hcos x hx').ne').deriv]
    have hs := sin_pos_of_pos_of_lt_pi hx.1 (hx.2.trans ht')
    have hp : 0 < q*x := mul_pos hq hx.1
    have hxq : q*x < π/2 := by
      have := mul_le_mul hq' hx'.2 hx'.1 (by norm_num : (0:ℝ) ≤ 1/2)
      linarith
    have htan : 0 < tan (q*x) := hp.trans (lt_tan hp hxq)
    have hsmall : 0 < 1-q^2 := by nlinarith [sq_nonneg (1/2-q),mul_nonneg hq.le (sub_nonneg.mpr hq')]
    positivity
  have h := hm (left_mem_Icc.mpr ht.le) (right_mem_Icc.mpr ht.le) ht
  simpa [K] using h


private theorem deriv_cotangent {t : ℝ} (hs : sin t ≠ 0) :
    HasDerivAt cot (-(1/(sin t)^2)) t := by
  have h := (hasDerivAt_cos t).div (hasDerivAt_sin t) hs
  have hf : cot = fun x : ℝ => cos x / sin x := funext cot_eq_cos_div_sin
  rw [hf]
  apply h.congr_deriv
  field_simp
  nlinarith only [sin_sq_add_cos_sq t]

theorem angle_cotangent_strictAnti : StrictAntiOn (fun t : ℝ => t*cot t) (Ioo 0 π) := by
  have hd (x : ℝ) (hx : x ∈ Ioo 0 π) :=
    (hasDerivAt_id x).mul (deriv_cotangent (sin_pos_of_mem_Ioo hx).ne')
  apply strictAntiOn_of_deriv_neg (convex_Ioo _ _)
  · intro x hx
    exact (hd x hx).continuousAt.continuousWithinAt
  · intro x hx
    have hmem := interior_subset hx
    change deriv (id * cot) x < 0
    rw [(hd x hmem).deriv]
    change 1*cot x + x * -(1/(sin x)^2) < 0
    have hs := sin_pos_of_mem_Ioo hmem
    have hh := sin_lt (show 0 < 2*x by linarith [hmem.1])
    rw [sin_two_mul] at hh
    rw [cot_eq_cos_div_sin]
    field_simp
    nlinarith only [hh]

theorem angle_slope {q t : ℝ} (hq : 0<q) (hq' : q≤1/2) (ht : 0<t) (ht' : t<π) :
    q*sin t*cos t <
    (1-q^2)*((1/q-t*cot (q*t))/(q*cot (q*t)-cot t)) := by
  have hqt : 0<q*t := mul_pos hq ht
  have hqt' : q*t<t := by nlinarith [mul_pos (by linarith : 0<1-q) ht]
  have hhalf : q*t<π/2 := by nlinarith [mul_nonneg (show 0 ≤ 1/2-q by linarith) ht.le]
  have htan := tan_pos_of_pos_of_lt_pi_div_two hqt hhalf
  have ha := angle_cotangent_strictAnti ⟨hqt,hqt'.trans ht'⟩ ⟨ht,ht'⟩ hqt'
  have hd : 0<q*cot (q*t)-cot t := by
    have : 0 < (q*cot (q*t)-cot t)*t := by nlinarith only [ha]
    exact (mul_pos_iff_of_pos_right ht).1 this
  have hs := sin_pos_of_pos_of_lt_pi ht ht'
  have hcs := cos_pos_of_mem_Ioo (show q*t ∈ Ioo (-(π/2)) (π/2) from ⟨by linarith [pi_pos],hhalf⟩)
  have hinv : cot (q*t) = 1 / tan (q*t) := by
    rw [cot_eq_cos_div_sin,tan_eq_sin_div_cos,one_div,inv_div]
  have hid : ((1-q^2)*(1/q-t*cot (q*t)) -
      q*sin t*cos t*(q*cot (q*t)-cot t))*tan (q*t) = K q t := by
    rw [hinv,cot_eq_cos_div_sin]
    unfold K
    field_simp
    ring_nf
    rw [cos_sq']
    ring
  have hk := K_positive hq hq' ht ht'
  rw [← hid, mul_pos_iff_of_pos_right htan] at hk
  rw [← mul_div_assoc, lt_div_iff₀ hd]
  linarith only [hk]


open Filter
open scoped Topology

/-- At fixed chord ratio d, a differentiable angle branch has this unique slope. -/
theorem slope_at_fixed_chord {f : ℝ → ℝ} {q v d : ℝ}
    (hq : 0<q) (hq' : q≤1/2) (ht : 0<f q) (ht' : f q<π) (hf : HasDerivAt f v q)
    (he : (fun s => d*sin (s*f s)) =ᶠ[𝓝 q] (fun s => s*sin (f s))) :
    v = (1/q-(f q)*cot (q*f q))/(q*cot (q*f q)-cot (f q)) := by
  have hp := mul_pos hq ht
  have hsmall : q*f q < f q := by nlinarith [mul_pos (by linarith : 0<1-q) ht]
  have hsin := sin_pos_of_pos_of_lt_pi ht ht'
  have hsin' := sin_pos_of_pos_of_lt_pi hp (hsmall.trans ht')
  have ha := angle_cotangent_strictAnti ⟨hp,hsmall.trans ht'⟩ ⟨ht,ht'⟩ hsmall
  have hd : 0<q*cot (q*f q)-cot (f q) := by
    apply (mul_pos_iff_of_pos_right ht).1
    nlinarith only [ha]
  have hleft := ((hasDerivAt_sin (q*f q)).comp q ((hasDerivAt_id q).mul hf)).const_mul d
  have hright := (hasDerivAt_id q).mul ((hasDerivAt_sin (f q)).comp q hf)
  have eqh := (hleft.congr_of_eventuallyEq he.symm).unique hright
  have hv : d*sin (q*f q) = q*sin (f q) := he.eq_of_nhds
  have hdval : d = q*sin (f q)/sin (q*f q) := (eq_div_iff hsin'.ne').2 hv
  rw [hdval] at eqh
  dsimp at eqh
  field_simp at eqh
  apply (eq_div_iff hd.ne').2
  simp only [cot_eq_cos_div_sin]
  field_simp
  nlinarith only [eqh]

theorem normalized_cotangent_decreases {f : ℝ → ℝ} {q v d : ℝ}
    (hq : 0<q) (hq' : q≤1/2) (ht : 0<f q) (ht' : f q<π) (hf : HasDerivAt f v q)
    (he : (fun s => d*sin (s*f s)) =ᶠ[𝓝 q] (fun s => s*sin (f s))) :
    deriv (fun s => cot (f s)/sqrt (1-s^2)) q < 0 := by
  have slope := angle_slope hq hq' ht ht'
  rw [← slope_at_fixed_chord hq hq' ht ht' hf he] at slope
  have hs := sin_pos_of_pos_of_lt_pi ht ht'
  have hdelta : 0<1-q^2 := by nlinarith [mul_nonneg hq.le (sub_nonneg.mpr hq')]
  have hr := sqrt_pos.2 hdelta
  have hroot := ((hasDerivAt_const q (1:ℝ)).sub ((hasDerivAt_id q).pow 2)).sqrt hdelta.ne'
  have hh := ((deriv_cotangent hs.ne').comp q hf).div hroot hr.ne'
  change HasDerivAt (fun s => cot (f s)/sqrt (1-s^2)) _ q at hh
  rw [hh.deriv]
  dsimp
  apply div_neg_of_neg_of_pos ?_ (sq_pos_of_pos hr)
  rw [cot_eq_cos_div_sin]
  field_simp
  nlinarith only [slope,sq_sqrt hdelta.le,
    (show v*(sqrt (1-q^2))^2 = v*(1-q^2) by rw [sq_sqrt hdelta.le])]


/-- Continuous chord ratio, including the circular-arc limit at q=0. -/
def chord (q t : ℝ) := sinc t / sinc (q*t)

theorem chord_eq {q t : ℝ} (hq : q ≠ 0) (ht : t ≠ 0) :
    chord q t = q*sin t/sin (q*t) := by
  rw [chord,sinc_of_ne_zero ht,sinc_of_ne_zero (mul_ne_zero hq ht)]
  by_cases hs : sin (q*t) = 0
  · simp [hs]
  · field_simp

private def level (u q : ℝ) := π/2 - arctan (sqrt (1-q^2)*u)

private theorem level_in (u q : ℝ) : level u q ∈ Ioo 0 π := by
  unfold level
  constructor <;> linarith [arctan_mem_Ioo (sqrt (1-q^2)*u) |>.1,
    arctan_mem_Ioo (sqrt (1-q^2)*u) |>.2]

private theorem level_cot (u q : ℝ) : cot (level u q) = sqrt (1-q^2)*u := by
  rw [level,cot_eq_cos_div_sin,cos_pi_div_two_sub,sin_pi_div_two_sub,
    ←tan_eq_sin_div_cos,tan_arctan]

private theorem level_zero {t : ℝ} (ht : t ∈ Ioo 0 π) : level (cot t) 0=t := by
  have hc : cot t = tan (π/2-t) := by
    rw [cot_eq_cos_div_sin,tan_eq_sin_div_cos,sin_pi_div_two_sub,cos_pi_div_two_sub]
  simp only [level,zero_pow (by decide : 2 ≠ 0),sub_zero,sqrt_one,one_mul,hc]
  rw [arctan_tan (by linarith [ht.2]) (by linarith [ht.1])]
  ring

private theorem derivative_level (u : ℝ) {q : ℝ} (hq : 0<q) (hq' : q≤1/2) :
    HasDerivAt (level u) (q*sin (level u q)*cos (level u q)/(1-q^2)) q := by
  have hdelta : 0<1-q^2 := by nlinarith [mul_nonneg hq.le (sub_nonneg.mpr hq')]
  have hroot := ((hasDerivAt_const q (1:ℝ)).sub ((hasDerivAt_id q).pow 2)).sqrt hdelta.ne'
  have hdiff : DifferentiableAt ℝ (level u) q := by
    unfold level
    exact (differentiableAt_const _).sub
      ((hasDerivAt_arctan _).differentiableAt.comp q (hroot.mul_const u).differentiableAt)
  have h := hdiff.hasDerivAt
  have hs := sin_pos_of_mem_Ioo (level_in u q)
  have hl := (deriv_cotangent hs.ne').comp q h
  have hr := hroot.mul_const u
  have he : (fun s => cot (level u s)) = (fun s => sqrt (1-s^2)*u) := funext (level_cot u)
  have eqd := (hl.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq he.symm)).unique hr
  dsimp at eqd
  have hsqr := sqrt_pos.2 hdelta
  have hcu := level_cot u q
  rw [cot_eq_cos_div_sin] at hcu
  field_simp at eqd hcu
  apply h.congr_deriv
  apply (eq_div_iff hdelta.ne').2
  have sq := sq_sqrt hdelta.le
  linear_combination (norm := ring_nf) (-(sqrt (1-q^2))/2)*eqd - (q*sin (level u q))*hcu
      - (deriv (level u) q)*sq

private theorem chord_curve_rises {q : ℝ} (hq : 0<q) (hq' : q≤1/2) (u : ℝ) :
    0 < deriv (fun s => chord s (level u s)) q := by
  let t := level u q
  let v := q*sin t*cos t/(1-q^2)
  have ht := level_in u q
  have hpos : 0<t := ht.1
  have hend : t<π := ht.2
  have hδ : 0<1-q^2 := by nlinarith [mul_nonneg hq.le (sub_nonneg.mpr hq')]
  have hf : HasDerivAt (level u) v q := derivative_level u hq hq'
  have hp := mul_pos hq hpos
  have hsmall : q*t < t := by nlinarith [mul_pos (by linarith : 0<1-q) hpos]
  have hs := sin_pos_of_mem_Ioo ht
  have hs' := sin_pos_of_pos_of_lt_pi hp (hsmall.trans hend)
  have hden := angle_cotangent_strictAnti ⟨hp,hsmall.trans hend⟩ ht hsmall
  have hd : 0<q*cot (q*t)-cot t := by
    apply (mul_pos_iff_of_pos_right hpos).1
    nlinarith only [hden]
  have ha := angle_slope hq hq' hpos hend
  have hlt : v < (1/q-t*cot (q*t))/(q*cot (q*t)-cot t) := by
    apply (div_lt_iff₀ hδ).2
    linarith only [ha]
  have hpass := (lt_div_iff₀ hd).1 hlt
  have hprod : HasDerivAt (fun s => s*level u s) (t+q*v) q := by
    simpa only [Pi.mul_def,Function.comp_def,id_eq,one_mul,t] using (hasDerivAt_id q).mul hf
  have hden' : HasDerivAt (fun s => sin (s*level u s)) (cos (q*t)*(t+q*v)) q :=
    hprod.sin
  have hnum : HasDerivAt (fun s => s*sin (level u s)) (sin t+q*(cos t*v)) q := by
    simpa only [Pi.mul_def,Function.comp_def,id_eq,one_mul,t] using (hasDerivAt_id q).mul ((hasDerivAt_sin t).comp q hf)
  have hch := hnum.div hden' hs'.ne'
  have he : (fun s => chord s (level u s)) =ᶠ[𝓝 q]
      (fun s => s*sin (level u s)/sin (s*level u s)) := by
    filter_upwards [lt_mem_nhds hq] with s hs0
    exact chord_eq hs0.ne' (level_in u s).1.ne'
  have hr := hch.congr_of_eventuallyEq he
  rw [hr.deriv]
  change 0 < ((sin t+q*(cos t*v))*sin (q*t)-
      q*sin t*(cos (q*t)*(t+q*v)))/sin (q*t)^2
  apply div_pos _ (sq_pos_of_pos hs')
  simp only [cot_eq_cos_div_sin] at hpass
  have cert : ((1/q-t*(cos (q*t)/sin (q*t))) -
      v*(q*(cos (q*t)/sin (q*t))-cos t/sin t)) * (q*sin t*sin (q*t)) =
      (sin t+q*(cos t*v))*sin (q*t)-q*sin t*(cos (q*t)*(t+q*v)) := by
    field_simp [hq.ne', hs'.ne', show sin t ≠ 0 from hs.ne']
    ring
  rw [←cert]
  exact mul_pos (sub_pos.2 hpass) (mul_pos (mul_pos hq hs) hs')

private theorem chord_slope {q t : ℝ} (hq : 0<q) (hq' : q≤1/2) (ht : t ∈ Ioo 0 π) :
      HasDerivAt (chord q) ((q*cos t*sin (q*t) - q*sin t*(cos (q*t)*q))/sin (q*t)^2) t := by
    have hsmall : q*t<t := by nlinarith [mul_pos (by linarith : 0<1-q) ht.1]
    have hs := sin_pos_of_pos_of_lt_pi (mul_pos hq ht.1) (hsmall.trans ht.2)
    have hprod : HasDerivAt (fun x : ℝ => q*x) q t := by simpa using (hasDerivAt_id t).const_mul q
    have denom : HasDerivAt (fun x => sin (q*x)) (cos (q*t)*q) t := (hasDerivAt_sin _).comp t hprod
    apply (((hasDerivAt_sin t).const_mul q).div denom hs.ne').congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds ht.1] with x hx
    exact chord_eq hq.ne' hx.ne'

private theorem chord_slope_neg {q x : ℝ} (hq : 0<q) (hq' : q≤1/2) (hm : x ∈ Ioo 0 π) :
    deriv (chord q) x < 0 := by
    have hsmall : q*x<x := by nlinarith [mul_pos (by linarith : 0<1-q) hm.1]
    have hi : q*x ∈ Ioo 0 π := ⟨mul_pos hq hm.1,hsmall.trans hm.2⟩
    have hs := sin_pos_of_mem_Ioo hm
    have hs' := sin_pos_of_mem_Ioo hi
    have h := angle_cotangent_strictAnti hi hm hsmall
    have h1 : cos x / sin x < q*(cos (q*x)/sin (q*x)) := by
      rw [←cot_eq_cos_div_sin,←cot_eq_cos_div_sin]
      by_contra! hge
      nlinarith only [h, mul_nonneg hm.1.le (sub_nonneg.mpr hge)]
    rw [(chord_slope hq hq' hm).deriv]
    apply div_neg_of_neg_of_pos ?_ (sq_pos_of_pos hs')
    rw [←mul_div_assoc,div_lt_div_iff₀ hs hs'] at h1
    nlinarith only [mul_pos hq (sub_pos.2 h1)]

private theorem chord_angle_decreases {q : ℝ} (hq : 0<q) (hq' : q≤1/2) :
    StrictAntiOn (chord q) (Ioo 0 π) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioo _ _)
  · intro x hx; exact (chord_slope hq hq' hx).continuousAt.continuousWithinAt
  · intro x hx; exact chord_slope_neg hq hq' (interior_subset hx)

private theorem cotangent_strictAnti : StrictAntiOn cot (Ioo 0 π) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioo _ _)
  · intro x hx; exact (deriv_cotangent (sin_pos_of_mem_Ioo hx).ne').continuousAt.continuousWithinAt
  · intro x hx
    have hs := sin_pos_of_mem_Ioo (interior_subset hx)
    rw [(deriv_cotangent hs.ne').deriv]
    exact neg_lt_zero.mpr (one_div_pos.mpr (sq_pos_of_pos hs))

/-- The cotangent comparison for actual circular and polygonal angles satisfying the
equal-chord equation. All quantities on either side are explicit functions of the angles. -/
theorem angles_at_the_same_chord {q t θ : ℝ} (hq : 0<q) (hq' : q≤1/2)
    (ht : t ∈ Ioo 0 π) (hθ : θ ∈ Ioo 0 π) (he : chord q t = sinc θ) :
    cot t < sqrt (1-q^2)*cot θ := by
  let u := cot θ
  have hlevel : Continuous (level u) := by unfold level; fun_prop
  have hcont : ContinuousOn (fun s => chord s (level u s)) (Icc 0 q) := by
    unfold chord
    apply (continuous_sinc.comp hlevel).continuousOn.div
        (continuous_sinc.comp (continuous_id.mul hlevel)).continuousOn
    intro s hs
    by_cases hsz : s=0
    · simp [hsz]
    · have hsp := lt_of_le_of_ne hs.1 (Ne.symm hsz)
      have hp := mul_pos hsp (level_in u s).1
      have hh : s*level u s < level u s := by
        nlinarith [mul_pos (show 0<1-s by linarith [hs.2]) (level_in u s).1]
      change sinc (s*level u s) ≠ 0
      rw [sinc_of_ne_zero hp.ne']
      exact (div_pos (sin_pos_of_pos_of_lt_pi hp (hh.trans (level_in u s).2)) hp).ne'
  have hm : StrictMonoOn (fun s => chord s (level u s)) (Icc 0 q) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont
    intro s hs
    rw [interior_Icc] at hs
    exact chord_curve_rises hs.1 (hs.2.le.trans hq') u
  have hcmp := hm (left_mem_Icc.2 hq.le) (right_mem_Icc.2 hq.le) hq
  have h0 : chord 0 (level u 0) = sinc θ := by simp [u,level_zero hθ,chord]
  change chord 0 (level u 0) < chord q (level u q) at hcmp
  rw [h0,←he] at hcmp
  have hlt : level u q < t := by
    by_contra! hle
    exact (not_le_of_gt hcmp) ((chord_angle_decreases hq hq').antitoneOn ht (level_in u q) hle)
  change cot t < sqrt (1-q^2)*u
  rw [←level_cot u q]
  exact cotangent_strictAnti (level_in u q) ht hlt


private theorem sinc_slope {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt sinc ((x*cos x - sin x)/x^2) x := by
  have hh := ((hasDerivAt_sin x).div (hasDerivAt_id x) hx).congr_of_eventuallyEq
    (f₁ := sinc) (by filter_upwards [eventually_ne_nhds hx] with z hz; exact sinc_of_ne_zero hz)
  apply hh.congr_deriv
  dsimp; ring

private theorem sinc_slope_neg {x : ℝ} (hx : x ∈ Ioo 0 π) : (x*cos x-sin x)/x^2 < 0 := by
  apply div_neg_of_neg_of_pos ?_ (sq_pos_of_pos hx.1)
  by_cases hh : x < π/2
  · have hc := cos_pos_of_mem_Ioo (show x ∈ Ioo (-(π/2)) (π/2) from ⟨by linarith [hx.1,pi_pos],hh⟩)
    have h := lt_tan hx.1 hh
    rw [tan_eq_sin_div_cos,lt_div_iff₀ hc] at h
    linarith
  · have hc := cos_nonpos_of_pi_div_two_le_of_le (le_of_not_gt hh) (show x≤π+π/2 by linarith [hx.2,pi_pos])
    linarith only [mul_nonpos_of_nonneg_of_nonpos hx.1.le hc,sin_pos_of_mem_Ioo hx]

private theorem sinc_decreases : StrictAntiOn sinc (Icc 0 π) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) continuous_sinc.continuousOn
  intro x hx
  rw [interior_Icc] at hx
  rw [(sinc_slope hx.1.ne').deriv]
  exact sinc_slope_neg hx

private def angleRatio (x : Icc (0:ℝ) π) : Icc (0:ℝ) 1 := by
  refine ⟨sinc x,?_,sinc_le_one _⟩
  have h := sinc_decreases.antitoneOn x.2 (right_mem_Icc.2 pi_pos.le) x.2.2
  simpa [sinc_of_ne_zero pi_ne_zero] using h

private theorem angleRatio_bijective : Function.Bijective angleRatio := by
  constructor
  · intro x y h
    exact Subtype.ext (sinc_decreases.injOn x.2 y.2 (congrArg Subtype.val h))
  · intro d
    have h : (d:ℝ) ∈ Icc (sinc π) (sinc 0) := by
      simp [sinc_of_ne_zero pi_ne_zero]
    obtain ⟨x,hx,he⟩ := intermediate_value_Icc' pi_pos.le continuous_sinc.continuousOn h
    exact ⟨⟨x,hx⟩,Subtype.ext he⟩

private noncomputable def sincHomeo : Icc (0:ℝ) π ≃ₜ Icc (0:ℝ) 1 := by
  let e := Equiv.ofBijective angleRatio angleRatio_bijective
  have hc : Continuous e := by
    change Continuous angleRatio
    exact (continuous_sinc.comp continuous_subtype_val).subtype_mk _
  exact e.toHomeomorphOfContinuousClosed hc hc.isClosedMap

private def clamp (d : ℝ) : Icc (0:ℝ) 1 :=
  ⟨max 0 (min 1 d),le_max_left _ _,max_le (by norm_num) (min_le_left ..)⟩

private def circularAngle (d : ℝ) : ℝ := (sincHomeo.symm (clamp d)).val

private theorem circularAngle_continuous : Continuous circularAngle := by
  unfold circularAngle
  apply continuous_subtype_val.comp
  apply sincHomeo.symm.continuous.comp
  exact (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _

private theorem circularAngle_mem (d : ℝ) : circularAngle d ∈ Icc 0 π :=
  (sincHomeo.symm (clamp d)).property

private theorem sinc_circularAngle {d : ℝ} (hd : d ∈ Icc 0 1) : sinc (circularAngle d)=d := by
  have h := congrArg Subtype.val (sincHomeo.apply_symm_apply (clamp d))
  change sinc (circularAngle d) = max 0 (min 1 d) at h
  rwa [min_eq_right hd.2,max_eq_right hd.1] at h

private theorem circularAngle_internal {d : ℝ} (hd : d ∈ Ioo 0 1) : circularAngle d ∈ Ioo 0 π := by
  have hm := circularAngle_mem d
  have he := sinc_circularAngle (show d ∈ Icc 0 1 from ⟨hd.1.le,hd.2.le⟩)
  constructor
  · refine lt_of_le_of_ne hm.1 ?_
    intro hz; rw [←hz,sinc_zero] at he; linarith [hd.2]
  · refine lt_of_le_of_ne hm.2 ?_
    intro hpi; rw [hpi,sinc_of_ne_zero pi_ne_zero,sin_pi,zero_div] at he; linarith [hd.1]

private theorem circularAngle_diff {d : ℝ} (hd : d ∈ Ioo 0 1) : DifferentiableAt ℝ circularAngle d := by
  have hθ := circularAngle_internal hd
  apply (HasDerivAt.of_local_left_inverse circularAngle_continuous.continuousAt
    (sinc_slope hθ.1.ne') (sinc_slope_neg hθ).ne ?_).differentiableAt
  filter_upwards [Ioo_mem_nhds hd.1 hd.2] with y hy
  exact sinc_circularAngle ⟨hy.1.le,hy.2.le⟩



private theorem segmentNumerator_slope (x : ℝ) :
    HasDerivAt segmentNumerator (2 * sin x ^ 2) x := by
  apply ((hasDerivAt_id x).sub ((hasDerivAt_sin x).mul (hasDerivAt_cos x))).congr_deriv
  nlinarith only [sin_sq_add_cos_sq x]

private theorem segmentNumerator_bounds {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ segmentNumerator x ∧ segmentNumerator x ≤ x^3 := by
  have hn := monotone_of_deriv_nonneg (fun y => (segmentNumerator_slope y).differentiableAt)
    (fun y => by rw [(segmentNumerator_slope y).deriv]; positivity)
  have hd (y : ℝ) := ((hasDerivAt_id y).pow 3).sub (segmentNumerator_slope y)
  have hm := monotone_of_deriv_nonneg (fun y => (hd y).differentiableAt) (fun y => by
    rw [(hd y).deriv]; dsimp; nlinarith only [@Real.sin_sq_le_sq y,sq_nonneg y])
  have hl := hn hx
  have hu := hm hx
  change 0^3-segmentNumerator 0 ≤ x^3-segmentNumerator x at hu
  simp [segmentNumerator] at hl hu ⊢
  exact ⟨hl,by linarith⟩



private theorem circleArea_abs_le (x : ℝ) : |circleArea x| ≤ |x| := by
  have hp (y : ℝ) (hy : 0 ≤ y) : |circleArea y| ≤ |y| := by
    obtain ⟨hl,hu⟩ := segmentNumerator_bounds hy
    rw [circleArea,abs_of_nonneg (div_nonneg hl (sq_nonneg _)),abs_of_nonneg hy]
    by_cases hz : y=0
    · simp [hz]
    · apply (div_le_iff₀ (sq_pos_of_ne_zero hz)).2
      linarith only [show y^3=y*y^2 by ring,hu]
  rcases le_total 0 x with hx | hx
  · exact hp x hx
  · have he : circleArea (-x) = -circleArea x := by
      simp [circleArea,segmentNumerator]; ring
    simpa [he] using hp (-x) (neg_nonneg.mpr hx)

private theorem circleArea_continuous : Continuous circleArea := by
  apply continuous_iff_continuousAt.2
  intro x
  by_cases hz : x=0
  · subst x
    have ht := squeeze_zero_norm (f := circleArea) (fun y : ℝ => (circleArea_abs_le y)) (by
      simpa using (continuous_abs.tendsto (0:ℝ)))
    simpa [ContinuousAt,show circleArea 0=0 by simp [circleArea]] using ht
  · exact (segmentNumerator_slope x).continuousAt.div
      (continuousAt_id.pow 2) (pow_ne_zero _ hz)

/-- Four times the area of the cyclic equal-step profile, including its zero-angle limit. -/
def polygonArea (q t : ℝ) := (circleArea t - q*circleArea (q*t))/(sinc (q*t))^2

private theorem chord_inside {q t : ℝ} (hq : 0<q) (hq' : q≤1/2) (ht : t ∈ Ioo 0 π) :
    chord q t ∈ Ioo 0 1 := by
  have hp := mul_pos hq ht.1
  have hl : q*t<t := by nlinarith only [mul_pos (show 0<1-q by linarith) ht.1]
  have hs (x : ℝ) (hx : x ∈ Ioo 0 π) : 0 < sinc x := by
    rw [sinc_of_ne_zero hx.1.ne']; exact div_pos (sin_pos_of_mem_Ioo hx) hx.1
  have hd := hs _ ⟨hp,hl.trans ht.2⟩
  constructor
  · exact div_pos (hs _ ht) hd
  · exact (div_lt_one hd).2 (sinc_decreases ⟨hp.le,(hl.trans ht.2).le⟩ ⟨ht.1.le,ht.2.le⟩ hl)

private theorem circleArea_eq {x : ℝ} (hx : x ∈ Ioo 0 π) :
    circleArea x = 1/x-(sinc x)^2*cot x := by
  rw [circleArea,segmentNumerator,sinc_of_ne_zero hx.1.ne',cot_eq_cos_div_sin]
  field_simp [hx.1.ne',(sin_pos_of_mem_Ioo hx).ne']

private theorem polygonArea_eq {q t : ℝ} (hq : 0<q) (hq' : q≤1/2) (ht : t ∈ Ioo 0 π) :
    polygonArea q t = q*cot (q*t)-(chord q t)^2*cot t := by
  have hp := mul_pos hq ht.1
  have hl : q*t<t := by nlinarith only [mul_pos (show 0<1-q by linarith) ht.1]
  have hs : sinc (q*t) ≠ 0 := by
    rw [sinc_of_ne_zero hp.ne']
    exact div_ne_zero (sin_pos_of_pos_of_lt_pi hp (hl.trans ht.2)).ne' hp.ne'
  rw [polygonArea,circleArea_eq ht,circleArea_eq ⟨hp,hl.trans ht.2⟩,chord]
  generalize ha : sinc (q*t) = a at hs ⊢
  field_simp [hq.ne',ht.1.ne',hs]
  ring

private theorem polygonArea_slope {q t : ℝ} (hq : 0<q) (hq' : q≤1/2) (ht : t ∈ Ioo 0 π) :
    HasDerivAt (polygonArea q) (-2*(chord q t)*cot t*deriv (chord q) t) t := by
  have hp := mul_pos hq ht.1
  have hl : q*t<t := by nlinarith only [mul_pos (show 0<1-q by linarith) ht.1]
  have hs := (sin_pos_of_mem_Ioo ht).ne'
  have hs' := (sin_pos_of_pos_of_lt_pi hp (hl.trans ht.2)).ne'
  have hd := (chord_slope hq hq' ht).differentiableAt.hasDerivAt
  have hqder : HasDerivAt (fun x : ℝ => q*x) q t := by simpa using (hasDerivAt_id t).const_mul q
  have h := (((deriv_cotangent hs').comp t hqder).const_mul q).sub
    ((hd.pow 2).mul (deriv_cotangent hs))
  have he := h.congr_of_eventuallyEq (f₁ := polygonArea q) (by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with y hy; exact polygonArea_eq hq hq' hy)
  apply he.congr_deriv
  dsimp
  rw [chord_eq hq.ne' ht.1.ne']
  field_simp [hs,hs']
  ring

private theorem circularProfile_slope {q t : ℝ} (hq : 0<q) (hq' : q≤1/2) (ht : t ∈ Ioo 0 π) :
    HasDerivAt (fun x => circleArea (circularAngle (chord q x)))
      (-2*(chord q t)*cot (circularAngle (chord q t))*deriv (chord q) t) t := by
  let θ := circularAngle (chord q t)
  have hd := chord_inside hq hq' ht
  have hm : θ ∈ Ioo 0 π := circularAngle_internal hd
  have hs := (sin_pos_of_mem_Ioo hm).ne'
  have hθ := (circularAngle_diff hd).hasDerivAt.comp t (chord_slope hq hq' ht).differentiableAt.hasDerivAt
  have hz : circularAngle (chord q t) ≠ 0 := hm.1.ne'
  have hh := ((hasDerivAt_const t (1:ℝ)).div hθ hz).sub
    ((((chord_slope hq hq' ht).differentiableAt.hasDerivAt).pow 2).mul
      ((deriv_cotangent hs).comp t hθ))
  have he := hh.congr_of_eventuallyEq (f₁ := fun x => circleArea (circularAngle (chord q x))) (by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with y hy
    have hg := chord_inside hq hq' hy
    change circleArea (circularAngle (chord q y)) =
      1/circularAngle (chord q y) - (chord q y)^2*cot (circularAngle (chord q y))
    simpa only [sinc_circularAngle ⟨hg.1.le,hg.2.le⟩] using circleArea_eq (circularAngle_internal hg))
  apply he.congr_deriv
  change (0*θ - 1*_)/θ^2 - (2*(chord q t)^(2-1)*deriv (chord q) t*cot θ +
    (chord q t)^2 * (-(1/sin θ^2)*_)) = -2*chord q t*cot θ*deriv (chord q) t
  have hsq : (chord q t)^2/sin θ^2=1/θ^2 := by
    have h := sinc_circularAngle ⟨hd.1.le,hd.2.le⟩
    change sinc θ=chord q t at h
    rw [←h,sinc_of_ne_zero hm.1.ne']
    field_simp [hs,hm.1.ne']
  linear_combination (deriv circularAngle (chord q t) * deriv (chord q) t)*hsq

/-- At fixed free length and fixed base, the normalized area of the equal-step
cyclic profile is strictly below the proposed multiple of the circular area. -/
theorem strict_area_bound_for_cyclic_profiles {q t θ : ℝ} (hq : 0<q) (hq' : q≤1/2)
    (ht : t ∈ Ioo 0 π) (hθ : θ ∈ Ioo 0 π) (he : chord q t = sinc θ) :
    polygonArea q t < sqrt (1-q^2)*circleArea θ := by
  let gap := fun x => sqrt (1-q^2)*circleArea (circularAngle (chord q x))-polygonArea q x
  have hden (x : ℝ) (hx : x ∈ Icc 0 t) : sinc (q*x) ≠ 0 := by
    rcases eq_or_lt_of_le hx.1 with hx0 | hx0
    · simp [←hx0]
    · have hpos := mul_pos hq hx0
      have hl : q*x<x := by nlinarith only [mul_pos (show 0<1-q by linarith) hx0]
      rw [sinc_of_ne_zero hpos.ne']
      exact div_ne_zero (sin_pos_of_pos_of_lt_pi hpos (hl.trans_le hx.2 |>.trans ht.2)).ne' hpos.ne'
  have harg : Continuous (fun x : ℝ => q*x) := continuous_const.mul continuous_id
  have hd : ContinuousOn (chord q) (Icc 0 t) :=
    continuous_sinc.continuousOn.div (continuous_sinc.comp harg).continuousOn hden
  have hp : ContinuousOn (polygonArea q) (Icc 0 t) := by
    unfold polygonArea
    apply (circleArea_continuous.sub (continuous_const.mul
      (circleArea_continuous.comp harg))).continuousOn.div
      (((continuous_sinc.comp harg).pow 2).continuousOn)
    exact fun x hx => pow_ne_zero _ (hden x hx)
  have hgap : ContinuousOn gap (Icc 0 t) :=
    (continuousOn_const.mul ((circleArea_continuous.comp circularAngle_continuous).comp_continuousOn hd)).sub hp
  have hm : StrictMonoOn gap (Icc 0 t) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hgap
    intro x hx
    rw [interior_Icc] at hx
    have hmem : x ∈ Ioo 0 π := ⟨hx.1,hx.2.trans ht.2⟩
    have hg := ((circularProfile_slope hq hq' hmem).const_mul (sqrt (1-q^2))).sub
      (polygonArea_slope hq hq' hmem)
    change 0 < deriv gap x
    rw [show deriv gap x = _ from hg.deriv]
    have hh := chord_inside hq hq' hmem
    have ha := angles_at_the_same_chord hq hq' hmem (circularAngle_internal hh)
      (sinc_circularAngle ⟨hh.1.le,hh.2.le⟩).symm
    have hd' := chord_slope_neg hq hq' hmem
    nlinarith only [mul_pos (mul_pos hh.1 (neg_pos.mpr hd')) (sub_pos.mpr ha)]
  have hinj := sinc_decreases.injOn
  have hzero : circularAngle 1 = 0 := by
    apply hinj (circularAngle_mem _) (left_mem_Icc.2 pi_pos.le)
    rw [sinc_circularAngle (show (1:ℝ) ∈ Icc 0 1 by constructor <;> norm_num),sinc_zero]
  have hz : gap 0 = 0 := by simp [gap,chord,polygonArea,circleArea,hzero]
  have ha : circularAngle (chord q t) = θ := by
    apply hinj (circularAngle_mem _) ⟨hθ.1.le,hθ.2.le⟩
    have hg := chord_inside hq hq' ht
    rw [sinc_circularAngle ⟨hg.1.le,hg.2.le⟩,he]
  have h := hm (left_mem_Icc.2 ht.1.le) (right_mem_Icc.2 ht.1.le) ht.1
  rw [hz] at h
  simpa only [gap,ha,sub_pos] using h


private def loss (x : ℝ) := (1-sinc x)/x^2

private theorem cube_slope (x : ℝ) : HasDerivAt (fun y : ℝ => y^3) (3*x^2) x := by
  simpa [Pi.pow_def] using (hasDerivAt_id x).pow 3

private theorem sinc_loss_limit : Tendsto loss (𝓝[>] 0) (𝓝 (1/6 : ℝ)) := by
  have hcos (x : ℝ) : 1-cos x=2*sin (x/2)^2 := by
    have h : cos x = 2*cos (x/2)^2-1 := by
      simpa only [mul_div_cancel₀ x two_ne_zero] using cos_two_mul (x/2)
    nlinarith only [h,sin_sq_add_cos_sq (x/2)]
  have hhalf : Tendsto (fun x : ℝ => sinc (x/2)^2/6) (𝓝[>] 0) (𝓝 (1/6:ℝ)) := by
    have hc : Continuous (fun x : ℝ => sinc (x/2)^2/6) := by fun_prop
    simpa using (hc.continuousAt (x := 0)).continuousWithinAt.tendsto (s := Ioi 0)
  have hlim : Tendsto (fun x : ℝ => (x-sin x)/x^3) (𝓝[>] 0) (𝓝 (1/6:ℝ)) := by
    apply HasDerivAt.lhopital_zero_right_on_Ico (b := (1:ℝ)) (by norm_num)
      (fun x _ => (hasDerivAt_id x).sub (hasDerivAt_sin x)) (fun x _ => cube_slope x)
      (continuous_id.sub continuous_sin).continuousOn (continuous_id.pow 3).continuousOn
      (fun x hx => by have := hx.1; positivity) (by simp) (by simp)
    apply hhalf.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : 0<x := hx
    change sinc (x/2)^2/6 = (1-cos x)/(3*x^2)
    rw [hcos, sinc_of_ne_zero (show x/2 ≠ 0 by positivity)]
    field_simp
    ring
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' : x ≠ 0 := (show 0<x from hx).ne'
  rw [loss,sinc_of_ne_zero hx']
  field_simp

private theorem area_linear_limit :
    Tendsto (fun x : ℝ => circleArea x/x) (𝓝[>] 0) (𝓝 (2/3:ℝ)) := by
  have hcont : Continuous (fun x : ℝ => (2/3)*sinc x^2) := by fun_prop
  have hsin : Tendsto (fun x : ℝ => (2/3)*sinc x^2) (𝓝[>] 0) (𝓝 (2/3:ℝ)) := by
    simpa using (hcont.continuousAt (x:=0)).continuousWithinAt.tendsto (s := Ioi 0)
  have hlim : Tendsto (fun x : ℝ => segmentNumerator x/x^3) (𝓝[>] 0) (𝓝 (2/3:ℝ)) := by
    apply HasDerivAt.lhopital_zero_right_on_Ico (b := (1:ℝ)) (by norm_num)
      (fun x _ => segmentNumerator_slope x) (fun x _ => cube_slope x)
      (continuous_iff_continuousAt.2 fun x => (segmentNumerator_slope x).continuousAt).continuousOn
      (continuous_id.pow 3).continuousOn (fun x hx => by have := hx.1; positivity)
      (by simp [segmentNumerator]) (by simp)
    apply hsin.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [sinc_of_ne_zero (show 0<x from hx).ne']
    field_simp
  exact hlim.congr fun x => by unfold circleArea; ring

private theorem angle_tends_right {q : ℝ} (hq : 0<q) (hq' : q≤1/2) :
    Tendsto (fun t => circularAngle (chord q t)) (𝓝[>] 0) (𝓝[>] 0) := by
  have hc : ContinuousAt (chord q) 0 := continuous_sinc.continuousAt.div
    (continuous_sinc.comp (continuous_const.mul continuous_id)).continuousAt (by simp)
  have hzero : circularAngle 1 = 0 := by
    apply sinc_decreases.injOn (circularAngle_mem _) (left_mem_Icc.2 pi_pos.le)
    rw [sinc_circularAngle (show (1:ℝ) ∈ Icc 0 1 by constructor <;> norm_num),sinc_zero]
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · simpa [Function.comp_def,chord,hzero] using (circularAngle_continuous.continuousAt.comp hc).continuousWithinAt.tendsto (s:=Ioi 0)
  · filter_upwards [Ioo_mem_nhdsGT pi_pos] with x hx
    exact (circularAngle_internal (chord_inside hq hq' hx)).1

private theorem scale_tends_right {q : ℝ} (hq : 0<q) :
    Tendsto (fun t : ℝ => q*t) (𝓝[>] 0) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,?_⟩
  swap
  · filter_upwards [self_mem_nhdsWithin] with x hx; exact mul_pos hq hx
  simpa using (continuous_const.mul continuous_id).continuousAt.continuousWithinAt.tendsto
    (f:=fun x : ℝ => q*x) (x:=0) (s:=Ioi 0)

private theorem angle_ratio_limit {q : ℝ} (hq : 0<q) (hq' : q≤1/2) :
    Tendsto (fun t => circularAngle (chord q t)/t) (𝓝[>] 0) (𝓝 (sqrt (1-q^2))) := by
  let θ := fun x => circularAngle (chord q x)
  have lq := scale_tends_right hq
  have lθ := angle_tends_right hq hq'
  have ls : Tendsto (fun x => sinc (q*x)) (𝓝[>] 0) (𝓝 1) := by
    simpa [Function.comp_def] using (continuous_sinc.continuousAt (x:=0)).tendsto.comp (tendsto_nhds_of_tendsto_nhdsWithin lq)
  have hh := (sinc_loss_limit.sub ((sinc_loss_limit.comp lq).const_mul (q^2))).div
    (ls.mul (sinc_loss_limit.comp lθ)) (by norm_num)
  have hh' : Tendsto (fun t => (θ t/t)^2) (𝓝[>] 0) (𝓝 (1-q^2)) := by
    convert hh.congr' ?_ using 1
    · congr 1; ring
    · filter_upwards [Ioo_mem_nhdsGT pi_pos] with t ht
      have hmem := chord_inside hq hq' ht
      have hi : θ t ∈ Ioo 0 π := circularAngle_internal hmem
      have hs : sinc (θ t)=chord q t := sinc_circularAngle ⟨hmem.1.le,hmem.2.le⟩
      have htq : sinc (q*t) ≠ 0 := by
        intro he
        have := hmem.1
        simp [chord,he] at this
      have hθne : 1 - sinc (θ t) ≠ 0 := by rw [hs]; linarith [hmem.2]
      change (loss t-q^2*loss (q*t))/(sinc (q*t)*loss (θ t))=(θ t/t)^2
      unfold loss
      field_simp [ht.1.ne',hq.ne',hi.1.ne',htq,hθne]
      rw [hs,chord]
      generalize ha : sinc (q*t) = a at htq ⊢
      simp only [mul_comm t q,ha]
      field_simp [htq]
      ring
  apply (hh'.sqrt).congr'
  filter_upwards [Ioo_mem_nhdsGT pi_pos] with t ht
  exact sqrt_sq (div_nonneg (circularAngle_mem _).1 ht.1.le)

/-- The bound is approached by strictly positive circular and cyclic half-angles. -/
theorem cyclic_area_ratio_limit {q : ℝ} (hq : 0<q) (hq' : q≤1/2) :
    Tendsto (fun t => polygonArea q t / circleArea (circularAngle (chord q t)))
      (𝓝[>] 0) (𝓝 (sqrt (1-q^2))) := by
  have lq := scale_tends_right hq
  have lθ := angle_tends_right hq hq'
  have ls : Tendsto (fun x => sinc (q*x)) (𝓝[>] 0) (𝓝 1) := by
    simpa [Function.comp_def] using (continuous_sinc.continuousAt (x:=0)).tendsto.comp (tendsto_nhds_of_tendsto_nhdsWithin lq)
  have hpos : 0 < 1-q^2 := by nlinarith only [mul_pos (show 0<1-q by linarith) (show 0<1+q by linarith)]
  have hn := (area_linear_limit.sub ((area_linear_limit.comp lq).const_mul (q^2))).div
    (ls.pow 2) (by norm_num)
  have hh := hn.div ((angle_ratio_limit hq hq').mul (area_linear_limit.comp lθ))
    (mul_ne_zero (sqrt_pos.mpr hpos).ne' (by norm_num))
  convert hh.congr' ?_ using 1
  · congr 1
    field_simp [(sqrt_pos.mpr hpos).ne']
    nlinarith only [Real.sq_sqrt hpos.le]
  · filter_upwards [Ioo_mem_nhdsGT pi_pos] with t ht
    have hθ := circularAngle_internal (chord_inside hq hq' ht)
    dsimp [Function.comp_def,polygonArea]
    field_simp [ht.1.ne',hq.ne',hθ.1.ne']






private theorem two_edge_bound (u v : ℂ) {a b : ℝ} (ha : 0<a) (hb : 0<b) (hab : a+b<π) :
    2*cross u v+cot (a+b)*‖u+v‖^2 ≤ cot a*‖u‖^2+cot b*‖v‖^2 := by
  have sa := sin_pos_of_pos_of_lt_pi ha (by linarith)
  have sb := sin_pos_of_pos_of_lt_pi hb (by linarith)
  have sc := sin_pos_of_pos_of_lt_pi (add_pos ha hb) hab
  have hA : cot a-cot (a+b)=sin b/(sin a*sin (a+b)) := by
    rw [cot_eq_cos_div_sin,cot_eq_cos_div_sin]
    field_simp [sa.ne',sc.ne']
    rw [sin_add,cos_add]
    linear_combination sin b * sin_sq_add_cos_sq a
  have hB : cot b-cot (a+b)=sin a/(sin b*sin (a+b)) := by
    rw [cot_eq_cos_div_sin,cot_eq_cos_div_sin]
    field_simp [sb.ne',sc.ne']
    rw [sin_add,cos_add]
    linear_combination sin a * sin_sq_add_cos_sq b
  have hpos : 0<cot a-cot (a+b) := by rw [hA]; positivity
  have hprod : (cot a-cot (a+b))*(cot b-cot (a+b))=cot (a+b)^2+1 := by
    rw [hA,hB,cot_eq_cos_div_sin]
    field_simp [sa.ne',sb.ne',sc.ne']
    nlinarith only [sin_sq_add_cos_sq (a+b)]
  rw [←sub_nonneg,←mul_nonneg_iff_of_pos_left hpos]
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,cross]
  have hx := sq_nonneg ((cot a-cot (a+b))*u.re-cot (a+b)*v.re-v.im)
  have hy := sq_nonneg ((cot a-cot (a+b))*u.im-cot (a+b)*v.im+v.re)
  nlinarith only [hx,hy,congrArg (fun x : ℝ => x*(v.re^2+v.im^2)) hprod]

private theorem length_list_bound (edges : List ℂ) (α : ℂ → ℝ)
    (hpos : ∀ e ∈ edges, 0<α e) (hmax : (edges.map α).sum < π) :
    signedArea4 edges + cot ((edges.map α).sum)*‖edges.sum‖^2 ≤
      (edges.map fun e => cot (α e)*‖e‖^2).sum := by
  induction edges with
  | nil => simp [signedArea4]
  | cons u es ih =>
    cases es with
    | nil => simp [signedArea4,cross]
    | cons v vs =>
      set tail := v::vs
      have hu := hpos u (by simp)
      have htail : ∀ e ∈ tail, 0<α e := fun e he => hpos e (List.mem_cons_of_mem u he)
      have hsum : 0<(tail.map α).sum := by
        have hrest : 0 ≤ (vs.map α).sum := List.sum_nonneg (fun x hx => by
          obtain ⟨e,he,rfl⟩ := List.mem_map.1 hx
          exact (htail e (List.mem_cons_of_mem v he)).le)
        change 0<α v+(vs.map α).sum
        linarith [htail v (by simp [tail])]
      change α u+(tail.map α).sum < π at hmax
      have h1 := ih htail (by linarith)
      have h2 := two_edge_bound u tail.sum hu hsum hmax
      change 2*cross u tail.sum + signedArea4 tail+
        cot (α u+(tail.map α).sum)*‖u+tail.sum‖^2 ≤ cot (α u)*‖u‖^2+
        (tail.map fun e => cot (α e)*‖e‖^2).sum
      linarith

private def angleCost (x : ℝ) := x^2*cot x
private def angleCostSlope (x : ℝ) := 2*x*cot x-x^2/(sin x)^2
private def angleCostSecond (x : ℝ) :=
  2*(cos x*(sin x^2+x^2)-2*x*sin x)/(sin x)^3

private theorem angleCost_deriv {x : ℝ} (hx : x ∈ Ioo 0 π) :
    HasDerivAt angleCost (angleCostSlope x) x := by
  have hs := (sin_pos_of_mem_Ioo hx).ne'
  apply (((hasDerivAt_id x).pow 2).mul (deriv_cotangent hs)).congr_deriv
  dsimp [angleCostSlope]
  ring

private theorem angleCostSlope_deriv {x : ℝ} (hx : x ∈ Ioo 0 π) :
    HasDerivAt angleCostSlope (angleCostSecond x) x := by
  have hs := (sin_pos_of_mem_Ioo hx).ne'
  have idd := hasDerivAt_id x
  apply ((((idd.const_mul 2).mul (deriv_cotangent hs)).sub
    ((idd.pow 2).div ((hasDerivAt_sin x).pow 2) (pow_ne_zero _ hs)))).congr_deriv
  dsimp [angleCostSecond]
  rw [cot_eq_cos_div_sin]
  field_simp [hs]
  ring

private theorem angleCost_concave : ConcaveOn ℝ (Ioo 0 π) angleCost := by
  apply concaveOn_of_hasDerivWithinAt2_nonpos (convex_Ioo _ _)
    (fun x hx => (angleCost_deriv hx).continuousAt.continuousWithinAt)
    (fun x hx => (angleCost_deriv (interior_subset hx)).hasDerivWithinAt)
    (fun x hx => (angleCostSlope_deriv (interior_subset hx)).hasDerivWithinAt)
  intro x hx
  have hm := interior_subset hx
  have hs := sin_pos_of_mem_Ioo hm
  have h1 := sinc_slope_neg hm
  have hh : x*cos x < sin x := by
    have hh := (div_lt_iff₀ (sq_pos_of_pos hm.1)).mp h1
    linarith
  have h2 : sin x*cos x ≤ x := le_trans (mul_le_of_le_one_right hs.le (cos_le_one _)) (sin_le hm.1.le)
  apply div_nonpos_of_nonpos_of_nonneg _ (pow_nonneg hs.le _)
  nlinarith only [mul_nonneg hs.le (sub_nonneg.mpr h2),mul_nonneg hm.1.le (sub_nonneg.mpr hh.le)]

private theorem cost_jensen {n : ℕ} (hn : 0<n) (l : Fin n → ℝ) (hl : ∀ i, 0<l i)
    (hL : ∑ i, l i = 1) {t : ℝ} (ht : t ∈ Ioo 0 π) :
    ∑ i, cot (t*l i)*(l i)^2 ≤ (1/(n:ℝ))*cot ((1/(n:ℝ))*t) := by
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have hsum : ∑ _i : Fin n, 1/(n:ℝ) = 1 := by simp [hn'.ne']
  have hmem (i : Fin n) : t*l i ∈ Ioo 0 π := by
    have hi := Finset.single_le_sum (f:=l) (fun j _ => (hl j).le) (Finset.mem_univ i)
    rw [hL] at hi
    exact ⟨mul_pos ht.1 (hl i),(mul_le_of_le_one_right ht.1.le hi).trans_lt ht.2⟩
  have hh := angleCost_concave.le_map_sum (t:=Finset.univ) (w:=fun _ : Fin n => 1/(n:ℝ))
    (p:=fun i => t*l i) (fun _ _ => by positivity) hsum (fun i _ => hmem i)
  simp only [smul_eq_mul,←Finset.mul_sum,hL,mul_one] at hh
  have hr :
      ∑ i, angleCost (t*l i) = t^2 * ∑ i, cot (t*l i)*(l i)^2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _; unfold angleCost; ring
  rw [hr,angleCost] at hh
  apply (le_of_mul_le_mul_left (a:=(1/(n:ℝ))*t^2) ?_ (mul_pos (one_div_pos.mpr hn') (sq_pos_of_pos ht.1)))
  nlinarith only [hh]

private theorem chord_surjective {q d : ℝ} (hq : 0<q) (hq' : q≤1/2) (hd : d ∈ Ioo 0 1) :
    ∃ t ∈ Ioo 0 π, chord q t = d := by
  have hcont : ContinuousOn (chord q) (Icc 0 π) := by
    apply continuous_sinc.continuousOn.div
      (continuous_sinc.comp (continuous_const.mul continuous_id)).continuousOn
    intro x hx
    by_cases hz : x=0
    · simp [hz]
    · have hp := lt_of_le_of_ne hx.1 (Ne.symm hz)
      have hh := mul_pos hq hp
      have h' : q*x<x := by nlinarith only [mul_pos (show 0<1-q by linarith) hp]
      change sinc (q*x) ≠ 0
      rw [sinc_of_ne_zero hh.ne']
      exact div_ne_zero (sin_pos_of_pos_of_lt_pi hh (h'.trans_le hx.2)).ne' hh.ne'
  have h0 : chord q 0=1 := by simp [chord]
  have hπ : chord q π=0 := by simp [chord,sinc_of_ne_zero pi_ne_zero]
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc' pi_pos.le hcont
    (show d ∈ Icc (chord q π) (chord q 0) by rw [h0,hπ]; exact ⟨hd.1.le,hd.2.le⟩)
  refine ⟨t,⟨lt_of_le_of_ne ht.1 ?_,lt_of_le_of_ne ht.2 ?_⟩,he⟩
  · intro hz; rw [←hz,h0] at he; linarith [hd.2]
  · intro hz; rw [hz,hπ] at he; linarith [hd.1]

private theorem edge_bound {n : ℕ} (hn : 2≤n) (e : Fin n → ℂ)
    (hfree : ∀ i, e i ≠ 0) (hL : ∑ i, ‖e i‖ = 1)
    {θ : ℝ} (hθ : θ ∈ Ioo 0 π) (hd : ‖∑ i, e i‖=sinc θ) :
    signedArea4 (List.ofFn e) < sqrt (1-(1/(n:ℝ))^2)*circleArea θ := by
  have hn' : (2:ℝ)≤n := by exact_mod_cast hn
  have hq : 0<1/(n:ℝ) := by positivity
  have hq' : 1/(n:ℝ) ≤ 1/2 := by gcongr
  have hsinc : sinc θ ∈ Ioo 0 1 := by
    constructor
    · rw [sinc_of_ne_zero hθ.1.ne']; exact div_pos (sin_pos_of_mem_Ioo hθ) hθ.1
    · have := sinc_decreases (left_mem_Icc.2 pi_pos.le) ⟨hθ.1.le,hθ.2.le⟩ hθ.1
      simpa using this
  obtain ⟨t,ht,he⟩ := chord_surjective hq hq' hsinc
  apply lt_of_le_of_lt _ (strict_area_bound_for_cyclic_profiles hq hq' ht hθ he)
  have hsum : ((List.ofFn e).map (fun u => t*‖u‖)).sum = t := by
    simp [List.map_ofFn,Fin.sum_ofFn,Function.comp_def,←Finset.mul_sum,hL]
  have hmain := length_list_bound (List.ofFn e) (fun u => t*‖u‖) (by
    intro u hu
    obtain ⟨i,rfl⟩ := List.mem_ofFn.1 hu
    exact mul_pos ht.1 (norm_pos_iff.2 (hfree i))) (hsum.trans_lt ht.2)
  have hcost := cost_jensen (n:=n) (by omega) (fun i => ‖e i‖)
    (fun i => norm_pos_iff.2 (hfree i)) hL ht
  rw [hsum,Fin.sum_ofFn,List.map_ofFn,Fin.sum_ofFn] at hmain
  simp only [Function.comp_apply] at hmain
  rw [polygonArea_eq hq hq' ht,he,←hd]
  linarith

private theorem cross_conjugate (u v : ℂ) :
    cross (star u) (star v) = -cross u v := by simp [cross]; ring

private theorem area_conjugate (edges : List ℂ) :
    signedArea4 (edges.map star) = -signedArea4 edges := by
  induction edges with
  | nil => simp [signedArea4]
  | cons u es ih =>
    have hsum : (es.map star).sum = star es.sum := by
      simpa using (map_list_sum (starRingEnd ℂ) es).symm
    simp only [List.map_cons,signedArea4,hsum,cross_conjugate,ih]
    ring

/-- The sharp upper bound applies to the unsigned shoelace area of every
unit-length polygonal chain with the prescribed circular chord. -/
theorem every_polygon_strict_area_bound {n : ℕ} (hn : 2≤n) (e : Fin n → ℂ)
    (hfree : ∀ i, e i ≠ 0) (hL : ∑ i, ‖e i‖ = 1)
    {θ : ℝ} (hθ : θ ∈ Ioo 0 π) (hd : ‖∑ i, e i‖=sinc θ) :
    |signedArea4 (List.ofFn e)| < sqrt (1-(1/(n:ℝ))^2)*circleArea θ := by
  apply abs_lt.2
  constructor
  · have hh := edge_bound hn (fun i => star (e i)) (by simpa using hfree)
      (by simpa using hL) hθ (by simpa [←map_sum] using hd)
    rw [←show (List.ofFn e).map star = List.ofFn (fun i => star (e i)) from List.map_ofFn,area_conjugate] at hh
    linarith
  · exact edge_bound hn e hfree hL hθ hd




private theorem steps_sum (n : ℕ) (p : ℕ → ℂ) : (steps n p).sum = p n-p 0 := by
  induction n generalizing p with
  | zero => simp [steps]
  | succ n ih =>
    rw [steps,List.ofFn_succ,List.sum_cons]
    change p 1-p 0+(steps n (fun k => p (k+1))).sum = _
    rw [ih]
    abel

/-- The edge formula equals the usual vertex shoelace sum, including the closing edge. -/
theorem shoelace (n : ℕ) (p : ℕ → ℂ) :
    signedArea4 (steps n p) = 2*((∑ i : Fin n, cross (p i.val) (p (i.val+1)))+cross (p n) (p 0)) := by
  induction n generalizing p with
  | zero => simp [steps,signedArea4,cross,mul_comm]
  | succ n ih =>
    rw [steps,List.ofFn_succ,signedArea4,Fin.sum_univ_succ]
    change 2*cross (p 1 - p 0) (steps n (fun k => p (k+1))).sum +
      signedArea4 (steps n (fun k => p (k+1))) = _
    rw [steps_sum,ih]
    simp only [Fin.val_zero,Fin.val_succ,Nat.zero_add] 
    simp only [cross,Complex.sub_re,Complex.sub_im]
    ring

private def point (r a : ℝ) : ℂ := ⟨r*sin a,-(r*cos a)⟩

private theorem point_cross (r a b : ℝ) :
    cross (point r a) (point r b) = r^2*sin (b-a) := by
  simp [cross,point,sin_sub]
  ring

private theorem point_dist (r a b : ℝ) (hr : 0 ≤ r) (hab : 0 ≤ sin ((b-a)/2)) :
    ‖point r b - point r a‖=2*r*sin ((b-a)/2) := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,point]
  have hc := cos_two_mul_eq_one_sub ((b-a)/2)
  rw [show 2*((b-a)/2)=b-a by ring,cos_sub] at hc
  linear_combination r^2 * (sin_sq_add_cos_sq a) + r^2 * (sin_sq_add_cos_sq b) - 2*r^2*hc

def vertexAngle (n : ℕ) (t : ℝ) (k : ℕ) := -t+2*(k:ℝ)*((1/(n:ℝ))*t)

def cyclicVertex (n : ℕ) (t : ℝ) (k : ℕ) :=
  point ((1/(n:ℝ))/(2*sin ((1/(n:ℝ))*t))) (vertexAngle n t k)

private theorem vertex_start (n : ℕ) (t : ℝ) : vertexAngle n t 0 = -t := by simp [vertexAngle]
private theorem vertex_end {n : ℕ} (hn : 0<n) (t : ℝ) : vertexAngle n t n = t := by
  unfold vertexAngle
  field_simp [show (n:ℝ) ≠ 0 by exact_mod_cast hn.ne']
  ring

private theorem vertex_step (n k : ℕ) (t : ℝ) :
    vertexAngle n t (k+1)-vertexAngle n t k=2*((1/(n:ℝ))*t) := by
  simp [vertexAngle,Nat.cast_add]
  ring

private theorem step_sin_pos {n : ℕ} (hn : 2≤n) {t : ℝ} (ht : t ∈ Ioo 0 π) :
    0 < sin ((1/(n:ℝ))*t) := by
  have hc : (2:ℝ)≤n := by exact_mod_cast hn
  have hq : 0<1/(n:ℝ) := by positivity
  have hsmall : 1/(n:ℝ)≤1/2 := by gcongr
  refine sin_pos_of_pos_of_lt_pi (mul_pos hq ht.1) ?_
  have : 1/(n:ℝ)<1 := by linarith
  exact (mul_lt_of_lt_one_left ht.1 this).trans ht.2

theorem cyclic_edge_length {n : ℕ} (hn : 2≤n) {t : ℝ} (ht : t ∈ Ioo 0 π) (k : ℕ) :
    ‖cyclicVertex n t (k+1)-cyclicVertex n t k‖ = 1/(n:ℝ) := by
  have hs := step_sin_pos hn ht
  have harg : (vertexAngle n t (k+1)-vertexAngle n t k)/2=(1/(n:ℝ))*t := by rw [vertex_step]; ring
  unfold cyclicVertex
  rw [point_dist _ _ _ (by positivity) (by rw [harg]; exact hs.le),harg]
  field_simp [hs.ne']
  apply div_self
  convert hs.ne' using 2
  ring

theorem cyclic_base_length {n : ℕ} (hn : 2≤n) {t : ℝ} (ht : t ∈ Ioo 0 π) :
    ‖cyclicVertex n t n-cyclicVertex n t 0‖=chord (1/(n:ℝ)) t := by
  have hs := step_sin_pos hn ht
  unfold cyclicVertex
  rw [vertex_end (by omega),vertex_start,point_dist _ _ _ (by positivity)
    (by rw [show (t- -t)/2=t by ring]; exact (sin_pos_of_mem_Ioo ht).le)]
  rw [show (t- -t)/2=t by ring,chord_eq (by positivity) ht.1.ne']
  ring

theorem cyclic_shoelace {n : ℕ} (hn : 2≤n) {t : ℝ} (ht : t ∈ Ioo 0 π) :
    signedArea4 (steps n (cyclicVertex n t))=polygonArea (1/(n:ℝ)) t := by
  have hc : (2:ℝ)≤n := by exact_mod_cast hn
  have hq : 0<1/(n:ℝ) := by positivity
  have hsmall : 1/(n:ℝ)≤1/2 := by gcongr
  have hs := step_sin_pos hn ht
  rw [shoelace,polygonArea_eq hq hsmall ht,chord_eq hq.ne' ht.1.ne']
  simp only [cyclicVertex,point_cross,vertex_step,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,vertex_end (show 0<n by omega),vertex_start]
  rw [show -t-t= -(2*t) by ring,sin_neg,sin_two_mul,sin_two_mul]
  rw [cot_eq_cos_div_sin,cot_eq_cos_div_sin]
  field_simp [hs.ne',(sin_pos_of_mem_Ioo ht).ne',show (n:ℝ)≠0 by linarith]
  ring



private theorem lower_graph_simple {n : ℕ} (hn : 2≤n) (p : ℕ → ℂ)
    (hx : ∀ i j, i<j → j≤n → (p i).re < (p j).re)
    (hend : (p n).im = (p 0).im)
    (hy : ∀ i, 0 < i → i<n → (p i).im < (p 0).im) : SimplePolygon n p := by
  have hbase {z : ℂ} (h : z ∈ segment ℝ (p 0) (p n)) : z.im = (p 0).im := by
    obtain ⟨a,b,_,_,hs,rfl⟩ := h
    simp only [Complex.add_im,Complex.smul_im,smul_eq_mul,hend]
    linear_combination (p 0).im*hs
  have hle (i) (hi : i≤n) : (p i).im ≤ (p 0).im := by
    rcases Nat.eq_zero_or_pos i with rfl | hp
    · exact le_rfl
    rcases eq_or_lt_of_le hi with rfl | hl
    · exact hend.le
    · exact (hy i hp hl).le
  refine ⟨fun i j h hn' he => (hx i j h hn').ne (congrArg Complex.re he),?_,?_,?_⟩
  · intro i j hi hj hij
    apply Set.disjoint_left.2
    intro z hz hz'
    obtain ⟨a,b,ha,hb,hs,he⟩ := hz
    obtain ⟨c,d,hc,hd,hs',he'⟩ := hz'
    have hz := congrArg Complex.re he
    have hz' := congrArg Complex.re he'
    simp only [Complex.add_re,Complex.smul_re,smul_eq_mul] at hz hz'
    have hu := hx i (i+1) (by omega) (by omega)
    have hv := hx j (j+1) (by omega) (by omega)
    have h₁ : (p i).re<z.re := by
      nlinarith only [hz,congrArg (fun x : ℝ => x*(p i).re) hs,mul_pos hb (sub_pos.2 hu)]
    have h₂ : z.re<(p (i+1)).re := by
      nlinarith only [hz,congrArg (fun x : ℝ => x*(p (i+1)).re) hs,mul_pos ha (sub_pos.2 hu)]
    have h₃ : (p j).re≤z.re := by
      nlinarith only [hz',congrArg (fun x : ℝ => x*(p j).re) hs',mul_nonneg hd (sub_nonneg.2 hv.le)]
    have h₄ : z.re≤(p (j+1)).re := by
      nlinarith only [hz',congrArg (fun x : ℝ => x*(p (j+1)).re) hs',mul_nonneg hc (sub_nonneg.2 hv.le)]
    have hmono (i j) (hij' : i≤j) (hjn : j≤n) : (p i).re≤(p j).re :=
      (eq_or_lt_of_le hij').elim (fun he => he ▸ le_rfl) (fun hl => (hx i j hl hjn).le)
    rcases lt_or_gt_of_ne hij with h | h
    · linarith only [h₂,h₃,hmono (i+1) j (by omega) hj.le]
    · linarith only [h₁,h₄,hmono (j+1) i (by omega) hi.le]
  · intro i hi
    apply Set.disjoint_left.2
    intro z hz hz'
    obtain ⟨a,b,ha,hb,hs,he⟩ := hz
    have hz := congrArg Complex.im he
    simp only [Complex.add_im,Complex.smul_im,smul_eq_mul,hbase hz'] at hz
    have heq := congrArg (fun x : ℝ => x*(p 0).im) hs
    rcases Nat.eq_zero_or_pos i with rfl | hp
    · have hlt := hy 1 (by omega) (by omega)
      nlinarith only [hz,heq,mul_pos hb (sub_pos.2 hlt)]
    · nlinarith only [hz,heq,mul_pos ha (sub_pos.2 (hy i hp hi)),
        mul_nonneg hb.le (sub_nonneg.2 (hle (i+1) (by omega)))]
  · intro i hp hi hz
    exact (hy i hp hi).ne (hbase hz)

theorem cyclic_simple {n : ℕ} (hn : 2≤n) {t : ℝ} (ht : 0<t) (ht' : t<π/2) :
    SimplePolygon n (cyclicVertex n t) := by
  have hi : t ∈ Ioo 0 π := ⟨ht,by linarith [pi_pos]⟩
  have hn' : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hr : 0<(1/(n:ℝ))/(2*sin ((1/(n:ℝ))*t)) :=
    div_pos (one_div_pos.mpr hn') (mul_pos (by norm_num) (step_sin_pos hn hi))
  have hmono : StrictMono (vertexAngle n t) := by
    intro i j hij
    have hij' : (i:ℝ)<j := by exact_mod_cast hij
    unfold vertexAngle
    nlinarith only [mul_pos (sub_pos.2 hij') (mul_pos (one_div_pos.mpr hn') ht)]
  have hbounds (k : ℕ) (hk : k≤n) : vertexAngle n t k ∈ Icc (-t) t := by
    have h₁ := hmono.monotone (Nat.zero_le k)
    have h₂ := hmono.monotone hk
    rw [vertex_start] at h₁
    rw [vertex_end (by omega)] at h₂
    exact ⟨h₁,h₂⟩
  apply lower_graph_simple hn
  · intro i j hij hj
    have hmem (k) (hk : k≤n) : vertexAngle n t k ∈ Icc (-(π/2)) (π/2) := by
      have h := hbounds k hk
      exact ⟨by linarith [h.1],by linarith [h.2]⟩
    exact mul_lt_mul_of_pos_left (strictMonoOn_sin (hmem i (by omega)) (hmem j hj) (hmono hij)) hr
  · simp [cyclicVertex,point,vertex_start,vertex_end (show 0<n by omega)]
  · intro i hp hlt
    have hl := hmono hp
    have hu := hmono hlt
    rw [vertex_start] at hl
    rw [vertex_end (by omega)] at hu
    have h := strictAntiOn_cos ⟨abs_nonneg _, (abs_lt.2 ⟨hl,hu⟩).le.trans hi.2.le⟩
      ⟨ht.le,hi.2.le⟩ (abs_lt.2 ⟨hl,hu⟩)
    rw [cos_abs] at h
    simpa [cyclicVertex,point,vertex_start] using neg_lt_neg (mul_lt_mul_of_pos_left h hr)

private theorem circleArea_pos {θ : ℝ} (hθ : θ ∈ Ioo 0 π) : 0<circleArea θ := by
  apply div_pos _ (sq_pos_of_pos hθ.1)
  have h := sin_lt (show 0<2*θ by linarith [hθ.1])
  rw [sin_two_mul] at h
  unfold segmentNumerator
  linarith



theorem ratio_strict {n : ℕ} (hn : 2≤n) {s : ℝ} (hs : s ∈ areaRatios n) :
    s < sqrt (1-(1/(n:ℝ))^2) := by
  obtain ⟨p,θ,hsimp,hθ,hL,hd,rfl⟩ := hs
  apply (div_lt_iff₀ (circleArea_pos hθ)).2
  apply every_polygon_strict_area_bound hn (fun i => p (i.val+1)-p i.val) _ hL hθ
  · have he : ‖(steps n p).sum‖=sinc θ := by rw [steps_sum,hd]
    simpa only [steps,Fin.sum_ofFn] using he
  · intro i
    exact sub_ne_zero.mpr ((hsimp.1 i.val (i.val+1) (by omega) (by omega)).symm)

/-- Dan's proposed value is the least upper bound of ratios for actual
simple polygons with a common circular chord. Every finite angle is strict. -/
theorem sharp_area_ratio {n : ℕ} (hn : 2≤n) :
    IsLUB (areaRatios n) (sqrt (1-(1/(n:ℝ))^2)) := by
  have hc : (2:ℝ)≤n := by exact_mod_cast hn
  have hq : 0<1/(n:ℝ) := by positivity
  have hsmall : 1/(n:ℝ)≤1/2 := by gcongr
  refine ⟨fun s hs => (ratio_strict hn hs).le,?_⟩
  intro b hb
  have hlim := (cyclic_area_ratio_limit hq hsmall).abs
  rw [abs_of_nonneg (sqrt_nonneg _)] at hlim
  apply le_of_tendsto hlim
  filter_upwards [Ioo_mem_nhdsGT (show 0<π/2 by positivity)] with t ht
  apply hb
  have hθt : t ∈ Ioo 0 π := ⟨ht.1,by linarith [ht.2,pi_pos]⟩
  have hc' := chord_inside hq hsmall hθt
  have hθ := circularAngle_internal hc'
  refine ⟨cyclicVertex n t,_,cyclic_simple hn ht.1 ht.2,hθ,?_,?_,?_⟩
  · simp [cyclic_edge_length hn hθt,show (n:ℝ) ≠ 0 by linarith]
  · rw [cyclic_base_length hn hθt,sinc_circularAngle ⟨hc'.1.le,hc'.2.le⟩]
  · rw [cyclic_shoelace hn hθt,abs_div,abs_of_pos (circleArea_pos hθ)]

end
end PolygonalArc

theorem OMA.solution : type_of% @OMA.S_polygonal_arc_circular_segment_area_ratio.main := by
  exact fun _ hn => PolygonalArc.sharp_area_ratio hn
