import OMAStatements.S_ismailescu_rectangle_crossing_graph_area_ratio
import Mathlib
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic
import Mathlib.Topology.Homeomorph.Lemmas

/-! Hrishikesh Huilgolkar. See README.md for the question, sources and prior work. -/

/-! ## BounceGrid -/
section

/-! The folded phases are a set of ordinary V graphs and their vertical reflections.
We identify their union, including the turning points, with two integer-diagonal grids. -/
namespace Slicing
open Set

def width (N : ℕ) : ℝ := 2*N

def valley (i : ℤ) (t : ℝ) : ℝ := |t-2*i|

def peak (N : ℕ) (i : ℤ) (t : ℝ) : ℝ := width N-valley i t

def rawGraph (N : ℕ) (t y : ℝ) : Prop :=
  ∃ i : ℤ, 1 ≤ i ∧ i ≤ N ∧ (y=valley i t ∨ y=peak N i t)

def diagonals (t y : ℝ) : Prop := ∃ k : ℤ, t+y=2*k ∨ t-y=2*k

theorem raw_bounds {N : ℕ} {i : ℤ} (hi : 1 ≤ i) (hi' : i ≤ N) {t : ℝ}
    (ht : 1/2 ≤ t) (ht' : t ≤ width N+1/2) :
    0 ≤ valley i t ∧ valley i t < width N := by
  have ha : (1:ℝ) ≤ i := by exact_mod_cast hi
  have hb : (i:ℝ) ≤ N := by exact_mod_cast hi'
  unfold valley width at *; exact ⟨abs_nonneg _,abs_lt.mpr ⟨by linarith,by linarith⟩⟩

theorem raw_iff_diagonals {N : ℕ} {t y : ℝ} (ht : 1/2 ≤ t) (ht' : t ≤ width N+1/2)
    (hy : 0 ≤ y) (hy' : y ≤ width N) : rawGraph N t y ↔ diagonals t y := by
  unfold width at *
  constructor
  · rintro ⟨i,_,_,(rfl|rfl)⟩
    · unfold valley; rcases le_total 0 (t-2*i) with h|h
      · exact ⟨i,Or.inr (by rw [abs_of_nonneg h]; ring)⟩
      · exact ⟨i,Or.inl (by rw [abs_of_nonpos h]; ring)⟩
    · unfold peak width valley; rcases le_total 0 (t-2*i) with h|h
      · exact ⟨(N:ℤ)+i,Or.inl (by rw [abs_of_nonneg h]; push_cast; ring)⟩
      · exact ⟨i-(N:ℤ),Or.inr (by rw [abs_of_nonpos h]; push_cast; ring)⟩
  · rintro ⟨k,h|h⟩
    · have hpos : 0 < (k:ℝ) := by linarith
      have hk : 1 ≤ k := by
        have : (0:ℤ)<k := by exact_mod_cast hpos
        omega
      have hsmall : k<2*(N:ℤ)+1 := by exact_mod_cast (show (k:ℝ)<2*(N:ℝ)+1 by linarith)
      by_cases hn : k ≤ N
      · refine ⟨k,hk,hn,Or.inl ?_⟩; unfold valley; rw [abs_of_nonpos (by linarith : t-2*k ≤ 0)]; linarith
      · refine ⟨k-N,by omega,by omega,Or.inr ?_⟩; unfold peak width valley
        push_cast; rw [abs_of_nonneg (by linarith : 0 ≤ t-2*((k:ℝ)-N))]; linarith
    · have hn : k<(N:ℤ)+1 := by exact_mod_cast (show (k:ℝ)<(N:ℝ)+1 by linarith)
      have hbig : -(N:ℤ)<k := by exact_mod_cast (show -(N:ℝ)<(k:ℝ) by linarith)
      by_cases hk : 1 ≤ k
      · refine ⟨k,hk,by omega,Or.inl ?_⟩; unfold valley
        rw [abs_of_nonneg (by linarith : 0 ≤ t-2*k)]; linarith
      · refine ⟨k+N,by omega,by omega,Or.inr ?_⟩; unfold peak width valley
        push_cast; rw [abs_of_nonpos (by linarith : t-2*((k:ℝ)+N) ≤ 0)]; linarith

/-! The lower and upper envelopes are continuous even at simultaneous collisions. -/
noncomputable def low (t : ℝ) := ‖(t : AddCircle (2:ℝ))‖
noncomputable def high (N : ℕ) (t : ℝ) := width N-low t

theorem low_cont : Continuous low := continuous_norm.comp (AddCircle.continuous_mk' _)
theorem high_cont (N : ℕ) : Continuous (high N) := continuous_const.sub low_cont
theorem low_range (t : ℝ) : 0 ≤ low t ∧ low t ≤ 1 :=
  ⟨norm_nonneg _,by have h := AddCircle.norm_le_half_period (2:ℝ) (x:=(t:AddCircle (2:ℝ))) (by norm_num); norm_num at h; exact h⟩

private theorem low_formula (t : ℝ) : low t = 2*|t/2-round (t/2)| := by
  rw [low,AddCircle.norm_eq' (2:ℝ) (by norm_num : (0:ℝ)<2)]; congr 2; ring_nf

theorem low_grid (t : ℝ) : diagonals t (low t) := by
  refine ⟨round (t/2),?_⟩
  rw [low_formula]
  rcases le_total 0 (t/2-(round (t/2):ℝ)) with h|h
  · right; rw [abs_of_nonneg h]; ring
  · left; rw [abs_of_nonpos h]; ring

theorem low_of_grid {t y : ℝ} (hy : 0 ≤ y) (h : diagonals t y) : low t ≤ y := by
  obtain ⟨k,h|h⟩ := h
  · rw [low_formula]; have hh := round_le (t/2) k
    rw [abs_of_nonpos (by linarith : t/2-(k:ℝ) ≤ 0)] at hh; linarith
  · rw [low_formula]; have hh := round_le (t/2) k
    rw [abs_of_nonneg (by linarith : 0 ≤ t/2-(k:ℝ))] at hh; linarith

theorem raw_reflect {N : ℕ} {t y : ℝ} (h : rawGraph N t y) : rawGraph N t (width N-y) := by
  rcases h with ⟨i,hi,hi',h|h⟩
  · exact ⟨i,hi,hi',Or.inr (by rw [h,peak])⟩
  · exact ⟨i,hi,hi',Or.inl (by rw [h,peak]; ring)⟩

theorem raw_between {N : ℕ} {t y : ℝ} (ht : 1/2 ≤ t) (ht' : t ≤ width N+1/2)
    (h : rawGraph N t y) : low t ≤ y ∧ y ≤ high N t := by
  have aux : ∀ z, rawGraph N t z → low t ≤ z := by
    intro z hz
    obtain ⟨i,hi,hi',hc⟩ := hz
    have hh := raw_bounds hi hi' ht ht'
    have ha' := hh.1; have hb' := hh.2
    obtain ⟨ha,hb⟩ : 0 ≤ z ∧ z ≤ width N := by
      rcases hc with rfl|rfl
      · exact ⟨ha',hb'.le⟩
      · unfold peak; constructor <;> linarith
    exact low_of_grid ha ((raw_iff_diagonals ht ht' ha hb).mp ⟨i,hi,hi',hc⟩)
  exact ⟨aux _ h,by unfold high; linarith [aux _ (raw_reflect h)]⟩

end Slicing

end

/-! ## FlattenHeight -/
section

/-! An increasing reshaping of the height coordinate that is flat precisely at the turns. -/
noncomputable section
namespace Slicing
open Set Filter MeasureTheory
open scoped Topology Interval

def density (m y : ℝ) := min 1 (max (min |y| |m-y| / m) (min (y-1) (m-1-y)))
def height (m y : ℝ) := ∫ t in (0:ℝ)..y, density m t

theorem density_cont (m : ℝ) : Continuous (density m) := by unfold density; fun_prop
theorem height_deriv (m y : ℝ) : HasDerivAt (height m) (density m y) y :=
  intervalIntegral.integral_hasDerivAt_right ((density_cont m).intervalIntegrable ..)
    (density_cont m).stronglyMeasurable.stronglyMeasurableAtFilter (density_cont m).continuousAt
theorem height_cont (m : ℝ) : Continuous (height m) :=
  continuous_iff_continuousAt.mpr (fun y => (height_deriv m y).continuousAt)
theorem density_nonneg {m : ℝ} (hm : 0< m) (y : ℝ) : 0 ≤ density m y :=
  le_min (by norm_num) (le_max_of_le_left (div_nonneg (le_min (abs_nonneg _) (abs_nonneg _)) hm.le))
theorem density_pos {m y : ℝ} (hm : 0< m) (h0 : y≠0) (h1 : y≠ m) : 0<density m y :=
  lt_min (by norm_num) ((div_pos (lt_min (abs_pos.mpr h0)
    (abs_pos.mpr (sub_ne_zero.mpr h1.symm))) hm).trans_le (le_max_left ..))
theorem density_le (m y : ℝ) : density m y ≤ 1 := min_le_left ..
theorem density_zero {m : ℝ} (_hm : 0< m) : density m 0=0 := by
  unfold density; rw [abs_zero,min_eq_left (a:=0) (abs_nonneg _),zero_div,
    max_eq_left (le_trans (min_le_left ..) (by norm_num)),min_eq_right (by norm_num)]
theorem density_end {m : ℝ} (_hm : 0< m) : density m m=0 := by
  unfold density; rw [sub_self,abs_zero,min_eq_right (b:=0) (abs_nonneg _),zero_div,
    max_eq_left (le_trans (min_le_right ..) (by linarith)),min_eq_right (by norm_num)]

theorem height_sub (m a b : ℝ) : height m b-height m a = ∫ t in a..b, density m t := by
  have h := intervalIntegral.integral_add_adjacent_intervals
    ((density_cont m).intervalIntegrable (μ:=volume) 0 a) ((density_cont m).intervalIntegrable (μ:=volume) a b)
  unfold height; linarith

theorem height_strict {m : ℝ} (hm : 0< m) : StrictMono (height m) := by
  intro a b hab
  rw [←sub_pos,height_sub,intervalIntegral.integral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ (density_nonneg hm)) ((density_cont m).intervalIntegrable ..)]
  have he : (Function.support (density m) ∩ Ioc a b : Set ℝ) =ᵐ[volume] (Ioc a b : Set ℝ) := by
    filter_upwards [Measure.ae_ne volume (0:ℝ),Measure.ae_ne volume m] with t ht ht'
    apply propext
    change (density m t ≠ 0 ∧ t ∈ Ioc a b) ↔ t ∈ Ioc a b
    simp [(density_pos hm ht ht').ne']
  rw [measure_congr he, Real.volume_Ioc]; exact ⟨hab,ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)⟩

theorem height_upper {m a b K : ℝ} (hab : a ≤ b) (h : ∀ t ∈ Icc a b,density m t ≤ K) :
    height m b-height m a ≤ (b-a)*K := by
  rw [height_sub]
  have hc := intervalIntegral.integral_mono_on hab ((density_cont m).intervalIntegrable ..)
    (intervalIntegrable_const (μ:=volume) (c:=K)) h
  simpa using hc

theorem height_lower {m a b K : ℝ} (hab : a ≤ b) (h : ∀ t ∈ Icc a b,K ≤ density m t) :
    (b-a)*K ≤ height m b-height m a := by
  rw [height_sub]
  have hc := intervalIntegral.integral_mono_on hab (intervalIntegrable_const (μ:=volume) (c:=K))
    ((density_cont m).intervalIntegrable ..) h
  simpa using hc

theorem height_middle {m a b δ : ℝ} (hδ : δ ≤ 1) (ha : 1+δ ≤ a)
    (hab : a ≤ b) (hb : b ≤ m-1-δ) :
    (b-a)*δ ≤ height m b-height m a := by
  apply height_lower hab
  rintro t ⟨ht,ht'⟩
  exact le_min hδ (le_max_of_le_right (le_min (by linarith) (by linarith)))

theorem height_lipschitz {m a b : ℝ} (hab : a ≤ b) : height m b-height m a ≤ b-a := by
  simpa using height_upper hab (m:=m) (K:=1) (fun t _ => density_le _ _)

theorem height_wall_bot {m : ℝ} (hm : 1 ≤ m) :
    height m 1-height m (-1) ≤ 2/m := by
  have hm' : 0< m := by linarith
  have h := height_upper (show (-1:ℝ) ≤ 1 by norm_num) (m:=m) (K:=1/m) (by
    rintro t ⟨ht,ht'⟩
    apply min_le_of_right_le; apply max_le
    · exact div_le_div_of_nonneg_right ((min_le_left ..).trans (abs_le.mpr ⟨ht,ht'⟩)) hm'.le
    · exact (min_le_left ..).trans (le_trans (by linarith : t-1 ≤ 0) (by positivity)))
  convert h using 1; ring

theorem density_reflect (m t : ℝ) : density m (m-t) = density m t := by
  unfold density
  rw [show m-(m-t)=t by ring,show m-1-(m-t)=t-1 by ring,show m-t-1=m-1-t by ring,
    min_comm |m-t|,min_comm (m-1-t)]

theorem height_wall_top {m : ℝ} (hm : 1 ≤ m) :
    height m (m+1)-height m (m-1) ≤ 2/m := by
  have he := intervalIntegral.integral_comp_sub_left (a:=(-1:ℝ)) (b:=1) (density m) m
  simp only [density_reflect,sub_neg_eq_add] at he
  simpa only [height_sub,←he] using height_wall_bot hm

theorem height_reflect_sub (m a b : ℝ) :
    height m (m-a)-height m (m-b) = height m b-height m a := by
  rw [height_sub,height_sub,←intervalIntegral.integral_comp_sub_left (density m) m]
  simp only [density_reflect]

theorem height_wall_positive {m : ℝ} (hm : 1 ≤ m) :
    1/(4*m) ≤ height m 0-height m (-1) := by
  have hm' : 0< m := by linarith
  have hh := height_lower (m:=m) (show (-1:ℝ) ≤ -(1/2) by norm_num) (K:=1/(2*m)) (by
    rintro y ⟨hy,hy'⟩
    apply le_min
    · apply (div_le_iff₀ (by positivity)).2; linarith
    · apply le_max_of_le_left
      rw [show 1/(2*m)=(1/2)/m by ring]
      apply div_le_div_of_nonneg_right _ hm'.le
      rw [abs_of_nonpos (by linarith : y ≤ 0),abs_of_nonneg (by linarith : 0 ≤ m-y)]
      exact le_min (by linarith) (by linarith))
  have hmono := (height_strict hm').monotone (show -(1/2:ℝ) ≤ 0 by norm_num)
  calc
    1/(4*m) = (-(1/2)-(-1))*(1/(2*m)) := by ring
    _ ≤ _ := hh.trans (sub_le_sub_right hmono _)

theorem height_surj {m : ℝ} (hm : 0< m) : Function.Surjective (height m) := by
  intro y
  apply mem_range_of_exists_le_of_exists_ge (height_cont m)
  · let a := min (-m) (y-height m (-m)-m)
    have ha : a ≤ -m := min_le_left ..
    have ha' : a ≤ y-height m (-m)-m := min_le_right ..
    refine ⟨a,?_⟩
    have h := height_lower (m:=m) ha (K:=1) (by
      rintro t ⟨_,ht⟩; apply le_min le_rfl (le_max_of_le_left _)
      rw [le_div_iff₀ hm,abs_of_nonpos (by linarith : t ≤ 0),abs_of_nonneg (by linarith : 0 ≤ m-t)]
      exact le_min (by linarith) (by linarith))
    linarith
  · let b := max (2*m) (y-height m (2*m)+2*m)
    have hb : 2*m ≤ b := le_max_left ..
    have hb' : y-height m (2*m)+2*m ≤ b := le_max_right ..
    refine ⟨b,?_⟩
    have h := height_lower (m:=m) hb (K:=1) (by
      rintro t ⟨ht,_⟩; apply le_min le_rfl (le_max_of_le_left _)
      rw [le_div_iff₀ hm,abs_of_nonneg (by linarith : 0 ≤ t),abs_of_nonpos (by linarith : m-t ≤ 0)]
      exact le_min (by linarith) (by linarith))
    linarith

noncomputable def heightIso {m : ℝ} (hm : 0< m) : ℝ ≃o ℝ :=
  (height_strict hm).orderIsoOfSurjective _ (height_surj hm)

end Slicing

end
end

/-! ## CellTopology -/
section

/-! Ismailescu's rectangle conjecture. Components of a continuous arrangement
whose interior graph set is the union of two diagonal grids. -/
namespace RectangleCells

open Set
noncomputable section

abbrev Plane := ℝ × ℝ

def rawComplement (l r m : ℝ) (g : Plane → Prop) : Set Plane :=
  {p | p.1 ∈ Ioo l r ∧ p.2 ∈ Ioo (-1) (m+1) ∧ ¬g p}

def diamond (l r : ℝ) (i j : ℤ) : Set Plane :=
  {p | p.1 ∈ Ioo l r ∧ |p.1-(j:ℝ)|+|p.2-(i:ℝ)|<1}

def lowerBand (l r : ℝ) (low : ℝ → ℝ) : Set Plane :=
  {p | p.1 ∈ Ioo l r ∧ p.2 ∈ Ioo (-1) (low p.1)}

def upperBand (l r m : ℝ) (high : ℝ → ℝ) : Set Plane :=
  {p | p.1 ∈ Ioo l r ∧ p.2 ∈ Ioo (high p.1) (m+1)}

def onGrid (p : Plane) : Prop :=
  ∃ k : ℤ, p.1+p.2=2*(k:ℝ) ∨ p.1-p.2=2*(k:ℝ)

structure GridData (l r : ℝ) (m : ℕ) (g : Plane → Prop) (low high : ℝ → ℝ) : Prop where
  lowContinuous : Continuous low
  highContinuous : Continuous high
  lowNonneg : ∀ x ∈ Ioo l r, 0 ≤ low x
  highLe : ∀ x ∈ Ioo l r, high x ≤ (m:ℝ)
  lowGraph : ∀ x ∈ Ioo l r, g (x,low x)
  highGraph : ∀ x ∈ Ioo l r, g (x,high x)
  between : ∀ p : Plane, p.1 ∈ Ioo l r → g p → low p.1 ≤ p.2 ∧ p.2 ≤ high p.1
  grid : ∀ p : Plane, p.1 ∈ Ioo l r → p.2 ∈ Icc 0 (m:ℝ) → (g p ↔ onGrid p)

private def band (l r : ℝ) (f h : ℝ → ℝ) : Set Plane :=
  {p | p.1 ∈ Ioo l r ∧ p.2 ∈ Ioo (f p.1) (h p.1)}

private theorem band_preconnected {l r : ℝ} {f h : ℝ → ℝ} (hf : Continuous f)
    (hh : Continuous h) (hfh : ∀ x ∈ Ioo l r, f x < h x) : IsPreconnected (band l r f h) := by
  let chart := fun p : Plane => (p.1, f p.1 + p.2*(h p.1-f p.1))
  have hc : Continuous chart := by unfold chart; fun_prop
  have he : chart '' ((Ioo l r) ×ˢ (Ioo (0:ℝ) 1)) = band l r f h := by
    ext ⟨x,y⟩
    constructor
    · rintro ⟨⟨a,u⟩,⟨ha,hu⟩,he⟩
      change (a,f a+u*(h a-f a))=(x,y) at he
      injection he with h₁ h₂
      subst x
      subst y
      have hv := sub_pos.mpr (hfh a ha)
      change _ ∧ _ < _ ∧ _ < _
      exact ⟨ha,by linarith only [mul_pos hu.1 hv],by nlinarith only [mul_pos (sub_pos.mpr hu.2) hv]⟩
    · intro hy
      obtain ⟨hx,h₁,h₂⟩ := hy
      have hv := sub_pos.mpr (hfh x hx)
      refine ⟨(x,(y-f x)/(h x-f x)),⟨hx,div_pos (sub_pos.mpr h₁) hv,?_⟩,?_⟩
      · apply (div_lt_one hv).2; linarith
      · change (x,f x+(y-f x)/(h x-f x)*(h x-f x))=(x,y)
        rw [div_mul_cancel₀ _ hv.ne']; congr 1; ring
  rw [←he]
  exact (isPreconnected_Ioo.prod isPreconnected_Ioo).image chart hc.continuousOn

private theorem stays_below {X : Type*} [TopologicalSpace X] {S : Set X} {f h : X → ℝ}
    (hf : Continuous f) (hh : Continuous h) (hne : ∀ z ∈ S, f z ≠ h z) {p : X} (hp : p ∈ S)
    (h₀ : f p < h p) {z : X} (hz : z ∈ connectedComponentIn S p) : f z < h z := by
  by_contra! he
  obtain ⟨y,hy,hy'⟩ := isPreconnected_connectedComponentIn.intermediate_value₂
    (mem_connectedComponentIn hp) hz hf.continuousOn hh.continuousOn h₀.le he
  exact hne y (connectedComponentIn_subset S p hy) hy'

private theorem graph_ne {l r m : ℝ} {g : Plane → Prop} {f : ℝ → ℝ}
    (hf : ∀ x ∈ Ioo l r, g (x,f x)) (z : Plane) (hz : z ∈ rawComplement l r m g) :
    z.2 ≠ f z.1 := by
  intro he
  apply hz.2.2
  simpa only [←he] using hf z.1 hz.1

theorem lower_component {l r : ℝ} {m : ℕ} {g : Plane → Prop} {low high : ℝ → ℝ}
    (H : GridData l r m g low high) {p : Plane} (hp : p ∈ lowerBand l r low) :
    connectedComponentIn (rawComplement l r m g) p = lowerBand l r low := by
  have hsub : lowerBand l r low ⊆ rawComplement l r m g := by
    intro z hz
    have hH := H.between (z.1,low z.1) hz.1 (H.lowGraph _ hz.1)
    refine ⟨hz.1,⟨hz.2.1,by linarith only [hz.2.2,hH.2,H.highLe _ hz.1]⟩,?_⟩
    exact fun hh => (hz.2.2.not_ge (H.between z hz.1 hh).1)
  have hconn : IsPreconnected (lowerBand l r low) :=
    band_preconnected continuous_const H.lowContinuous
      (fun x hx => by linarith [H.lowNonneg x hx])
  apply Set.Subset.antisymm _ (hconn.subset_connectedComponentIn hp hsub)
  intro z hz
  have hm := connectedComponentIn_subset _ _ hz
  exact ⟨hm.1,hm.2.1.1,stays_below continuous_snd (H.lowContinuous.comp continuous_fst)
    (graph_ne H.lowGraph) (hsub hp) hp.2.2 hz⟩

theorem upper_component {l r : ℝ} {m : ℕ} {g : Plane → Prop} {low high : ℝ → ℝ}
    (H : GridData l r m g low high) {p : Plane} (hp : p ∈ upperBand l r m high) :
    connectedComponentIn (rawComplement l r m g) p = upperBand l r m high := by
  have hsub : upperBand l r m high ⊆ rawComplement l r m g := by
    intro z hz
    have hH := H.between (z.1,high z.1) hz.1 (H.highGraph _ hz.1)
    refine ⟨hz.1,⟨by linarith only [hz.2.1,hH.1,H.lowNonneg _ hz.1],hz.2.2⟩,?_⟩
    exact fun hh => hz.2.1.not_ge (H.between z hz.1 hh).2
  have hconn : IsPreconnected (upperBand l r m high) :=
    band_preconnected H.highContinuous continuous_const
      (fun x hx => by linarith [H.highLe x hx])
  apply Set.Subset.antisymm _ (hconn.subset_connectedComponentIn hp hsub)
  intro z hz
  have hm := connectedComponentIn_subset _ _ hz
  exact ⟨hm.1,stays_below (H.highContinuous.comp continuous_fst) continuous_snd
    (fun y hy => (graph_ne H.highGraph y hy).symm) (hsub hp) hp.2.1 hz,hm.2.1.2⟩

theorem component_image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (h : X ≃ₜ Y)
    {s : Set X} {p : X} (hp : p ∈ s) :
    connectedComponentIn (h '' s) (h p) = h '' (connectedComponentIn s p) :=
  (h.image_connectedComponentIn hp).symm

private def tile (l r : ℝ) (k h : ℤ) : Set Plane :=
  {p | p.1 ∈ Ioo l r ∧ p.1+p.2 ∈ Ioo (2*(k:ℝ)) (2*((k:ℝ)+1)) ∧
    p.1-p.2 ∈ Ioo (2*(h:ℝ)) (2*((h:ℝ)+1))}

private theorem tile_diamond {l r : ℝ} (k h : ℤ) :
    tile l r k h = diamond l r (k-h) (k+h+1) := by
  ext ⟨x,y⟩
  simp only [tile,diamond,mem_ofPred_eq,Int.cast_add,Int.cast_sub,Int.cast_one,mem_Ioo]
  constructor
  · rintro ⟨hx,h₁,h₂⟩
    refine ⟨hx,?_⟩
    rcases le_total 0 (x-((k:ℝ)+h+1)) with hu | hu <;>
      rcases le_total 0 (y-((k:ℝ)-h)) with hv | hv <;>
      simp only [abs_of_nonneg,abs_of_nonpos,hu,hv] <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2]
  · rintro ⟨hx,hz⟩
    refine ⟨hx,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;>
      linarith only [hz,le_abs_self (x-((k:ℝ)+h+1)),neg_le_abs (x-((k:ℝ)+h+1)),
        le_abs_self (y-((k:ℝ)-h)),neg_le_abs (y-((k:ℝ)-h))]

private theorem tile_connected {l r : ℝ} (k h : ℤ) : IsPreconnected (tile l r k h) := by
  let fx : Plane →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ ℝ
  let fy : Plane →ₗ[ℝ] ℝ := LinearMap.snd ℝ ℝ ℝ
  have H := ((convex_Ioo l r).linear_preimage fx).inter
    (((convex_Ioo (2*(k:ℝ)) (2*((k:ℝ)+1))).linear_preimage (fx+fy)).inter
    ((convex_Ioo (2*(h:ℝ)) (2*((h:ℝ)+1))).linear_preimage (fx-fy)))
  exact H.isPreconnected

private theorem tile_avoids_grid {l r : ℝ} {k h : ℤ} {z : Plane} (hz : z ∈ tile l r k h) :
    ¬ onGrid z := by
  rintro ⟨j,he|he⟩
  · obtain ⟨ha,hb⟩ := hz.2.1
    rw [he] at ha hb
    have hl : (k:ℝ)<j := by linarith
    have hu : (j:ℝ)<k+1 := by linarith
    norm_cast at hl hu
    omega
  · obtain ⟨ha,hb⟩ := hz.2.2
    rw [he] at ha hb
    have hl : (h:ℝ)<j := by linarith
    have hu : (j:ℝ)<h+1 := by linarith
    norm_cast at hl hu
    omega

private theorem in_some_tile {l r : ℝ} {p : Plane} (hx : p.1 ∈ Ioo l r) (hn : ¬onGrid p) :
    ∃ k h, p ∈ tile l r k h := by
  let k := ⌊(p.1+p.2)/2⌋
  let h := ⌊(p.1-p.2)/2⌋
  refine ⟨k,h,hx,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · have ha : (k:ℝ) ≤ (p.1+p.2)/2 := Int.floor_le _
    have he : p.1+p.2 ≠ 2*(k:ℝ) := fun he => hn ⟨k,Or.inl he⟩
    exact lt_of_le_of_ne (by linarith) (Ne.symm he)
  · have ha : (p.1+p.2)/2 < (k:ℝ)+1 := Int.lt_floor_add_one _
    linarith
  · have ha : (h:ℝ) ≤ (p.1-p.2)/2 := Int.floor_le _
    have he : p.1-p.2 ≠ 2*(h:ℝ) := fun he => hn ⟨h,Or.inr he⟩
    exact lt_of_le_of_ne (by linarith) (Ne.symm he)
  · have ha : (p.1-p.2)/2 < (h:ℝ)+1 := Int.lt_floor_add_one _
    linarith

private theorem compare_in_set {C : Set Plane} (hC : IsPreconnected C) {u v : Plane → ℝ}
    (hu : Continuous u) (hv : Continuous v) (hne : ∀ z ∈ C, u z ≠ v z)
    {p z : Plane} (hp : p ∈ C) (hz : z ∈ C) (ha : u p < v p) : u z < v z := by
  by_contra! he
  obtain ⟨y,hy,hy'⟩ := hC.intermediate_value₂ hp hz hu.continuousOn hv.continuousOn ha.le he
  exact hne y hy hy'

private theorem tile_persists {C : Set Plane} (hC : IsPreconnected C)
    {l r : ℝ} (hx : ∀ z ∈ C, z.1 ∈ Ioo l r) (hgrid : ∀ z ∈ C, ¬onGrid z)
    {p : Plane} (hp : p ∈ C) {k h : ℤ} (ht : p ∈ tile l r k h) : C ⊆ tile l r k h := by
  intro z hz
  have hp' (j : ℤ) (y : Plane) (hy : y ∈ C) : y.1+y.2 ≠ 2*(j:ℝ) := fun he => hgrid y hy ⟨j,Or.inl he⟩
  have hm' (j : ℤ) (y : Plane) (hy : y ∈ C) : y.1-y.2 ≠ 2*(j:ℝ) := fun he => hgrid y hy ⟨j,Or.inr he⟩
  refine ⟨hx z hz,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · exact compare_in_set hC continuous_const (continuous_fst.add continuous_snd)
      (fun y hy => (hp' k y hy).symm) hp hz ht.2.1.1
  · apply compare_in_set hC (continuous_fst.add continuous_snd) continuous_const _ hp hz ht.2.1.2
    intro y hy; simpa using hp' (k+1) y hy
  · exact compare_in_set hC continuous_const (continuous_fst.sub continuous_snd)
      (fun y hy => (hm' h y hy).symm) hp hz ht.2.2.1
  · apply compare_in_set hC (continuous_fst.sub continuous_snd) continuous_const _ hp hz ht.2.2.2
    intro y hy; simpa using hm' (h+1) y hy

private theorem middle_indices {l r : ℝ} {m : ℕ} {g : Plane → Prop} {low high : ℝ → ℝ}
    (H : GridData l r m g low high) {p : Plane} {k h : ℤ} (hp : p ∈ tile l r k h)
    (hlo : low p.1 < p.2) (hhi : p.2 < high p.1) : 1 ≤ k-h ∧ k-h < (m:ℤ) := by
  have hd := hp
  rw [tile_diamond] at hd
  obtain ⟨hx,hh⟩ := hd
  have h₀ := H.lowNonneg p.1 hx
  have h₁ := H.highLe p.1 hx
  have hlow := H.lowGraph p.1 hx
  have hhigh := H.highGraph p.1 hx
  have Hlo : low p.1≤(m:ℝ) := (H.between (p.1,low p.1) hx hlow).2.trans h₁
  have Hhi : 0≤high p.1 := h₀.trans (H.between (p.1,high p.1) hx hhigh).1
  constructor
  · by_contra! he
    have hle : ((k-h:ℤ):ℝ) ≤ 0 := by exact_mod_cast (show k-h≤0 by omega)
    have hdin : (p.1,low p.1) ∈ diamond l r (k-h) (k+h+1) := by
      refine ⟨hx,?_⟩
      change |p.1-_|+|low p.1-((k-h:ℤ):ℝ)|<1
      rw [abs_of_nonneg (show 0 ≤ low p.1-((k-h:ℤ):ℝ) by linarith)]
      linarith only [hh,hlo,le_abs_self (p.2-((k-h:ℤ):ℝ))]
    rw [←tile_diamond] at hdin
    exact tile_avoids_grid hdin ((H.grid (p.1,low p.1) hx ⟨h₀,Hlo⟩).1 hlow)
  · by_contra! he
    have hle : (m:ℝ) ≤ ((k-h:ℤ):ℝ) := by exact_mod_cast he
    have hdin : (p.1,high p.1) ∈ diamond l r (k-h) (k+h+1) := by
      refine ⟨hx,?_⟩
      change |p.1-_|+|high p.1-((k-h:ℤ):ℝ)|<1
      rw [abs_of_nonpos (show high p.1-((k-h:ℤ):ℝ)≤0 by linarith)]
      linarith only [hh,hhi,neg_le_abs (p.2-((k-h:ℤ):ℝ))]
    rw [←tile_diamond] at hdin
    exact tile_avoids_grid hdin ((H.grid (p.1,high p.1) hx ⟨Hhi,h₁⟩).1 hhigh)

private theorem inside_raw {l r : ℝ} {m : ℕ} {g : Plane → Prop} {low high : ℝ → ℝ}
    (H : GridData l r m g low high) {k h : ℤ} (hb : 1≤k-h ∧ k-h<(m:ℤ)) :
    tile l r k h ⊆ rawComplement l r m g := by
  intro z hz
  have hd := hz
  rw [tile_diamond] at hd
  have hl : (1:ℝ) ≤ ((k-h:ℤ):ℝ) := by exact_mod_cast hb.1
  have hu : ((k-h:ℤ):ℝ)+1≤(m:ℝ) := by exact_mod_cast (show k-h+1≤(m:ℤ) by omega)
  have hY := hd.2
  have hdist : |z.2-((k-h:ℤ):ℝ)|<1 := by linarith only [hY,abs_nonneg (z.1-((k+h+1:ℤ):ℝ))]
  rw [abs_lt] at hdist
  have hinside : z.2 ∈ Icc 0 (m:ℝ) := ⟨by linarith [hdist.1],by linarith [hdist.2]⟩
  exact ⟨hd.1,⟨by linarith [hinside.1],by linarith [hinside.2]⟩,fun hg =>
    tile_avoids_grid hz ((H.grid z hd.1 hinside).1 hg)⟩

/-- Every actual component has exactly one of the stated geometric forms. -/
theorem classify_component {l r : ℝ} {m : ℕ} {g : Plane → Prop} {low high : ℝ → ℝ}
    (H : GridData l r m g low high) {p : Plane} (hp : p ∈ rawComplement l r m g) :
    connectedComponentIn (rawComplement l r m g) p = lowerBand l r low ∨
    connectedComponentIn (rawComplement l r m g) p = upperBand l r m high ∨
    ∃ i j : ℤ, 1 ≤ i ∧ i < (m:ℤ) ∧ Odd (i+j) ∧
      connectedComponentIn (rawComplement l r m g) p = diamond l r i j := by
  rcases lt_or_gt_of_ne (graph_ne H.lowGraph p hp) with hl | hl
  · exact Or.inl (lower_component H ⟨hp.1,hp.2.1.1,hl⟩)
  rcases lt_or_gt_of_ne (graph_ne H.highGraph p hp) with hu | hu
  swap
  · exact Or.inr (Or.inl (upper_component H ⟨hp.1,hu,hp.2.1.2⟩))
  let C := connectedComponentIn (rawComplement l r m g) p
  have hsub : C ⊆ rawComplement l r m g := connectedComponentIn_subset _ _
  have hgrid (z : Plane) (hz : z ∈ C) : ¬onGrid z := by
    have hm := hsub hz
    have hll := stays_below (H.lowContinuous.comp continuous_fst) continuous_snd
      (fun y hy => (graph_ne H.lowGraph y hy).symm) hp hl hz
    have huu := stays_below continuous_snd (H.highContinuous.comp continuous_fst) (graph_ne H.highGraph) hp hu hz
    exact fun hg => hm.2.2 ((H.grid z hm.1 ⟨(H.lowNonneg _ hm.1).trans hll.le,
      huu.le.trans (H.highLe _ hm.1)⟩).2 hg)
  obtain ⟨k,h,ht⟩ := in_some_tile hp.1 (hgrid p (mem_connectedComponentIn hp))
  have hb := middle_indices H ht hl hu
  refine Or.inr (Or.inr ⟨k-h,k+h+1,hb.1,hb.2,⟨k,by ring⟩,?_⟩)
  rw [←tile_diamond k h]
  apply Set.Subset.antisymm
  · exact tile_persists (C:=C) isPreconnected_connectedComponentIn (fun z hz => (hsub hz).1)
      hgrid (mem_connectedComponentIn hp) ht
  · exact (tile_connected k h).subset_connectedComponentIn ht (inside_raw H hb)


/-- Two open diamonds of the parity grid with a common point have the same center. -/
theorem diamond_center_unique {l r : ℝ} {i j a b : ℤ} {p : Plane}
    (h₁ : Odd (i+j)) (h₂ : Odd (a+b)) (hp : p ∈ diamond l r i j)
    (hq : p ∈ diamond l r a b) : i=a ∧ j=b := by
  obtain ⟨k,hk⟩ := h₁
  obtain ⟨t,ht⟩ := h₂
  have hp' : p ∈ tile l r k (k-i) := by
    rw [tile_diamond,show k-(k-i)=i by omega,show k+(k-i)+1=j by omega]; exact hp
  have hq' : p ∈ tile l r t (t-a) := by
    rw [tile_diamond,show t-(t-a)=a by omega,show t+(t-a)+1=b by omega]; exact hq
  have interval_unique (z : ℝ) (u v : ℤ)
      (hu : 2*(u:ℝ)<z ∧ z<2*((u:ℝ)+1)) (hv : 2*(v:ℝ)<z ∧ z<2*((v:ℝ)+1)) : u=v := by
    have hlt : (u:ℝ)<(v:ℝ)+1 := by linarith only [hu.1,hv.2]
    have hgt : (v:ℝ)<(u:ℝ)+1 := by linarith only [hv.1,hu.2]
    norm_cast at hlt hgt; omega
  have := interval_unique _ _ _ hp'.2.1 hq'.2.1
  have := interval_unique _ _ _ hp'.2.2 hq'.2.2
  omega

theorem diamond_subset_raw {l r : ℝ} {m : ℕ} {g : Plane → Prop} {low high : ℝ → ℝ}
    (H : GridData l r m g low high) {i j : ℤ} (hi : 1 ≤ i) (him : i < (m:ℤ))
    (hij : Odd (i+j)) : diamond l r i j ⊆ rawComplement l r m g := by
  obtain ⟨k,hk⟩ := hij
  have he : tile l r k (k-i)=diamond l r i j := by
    rw [tile_diamond,show k-(k-i)=i by omega,show k+(k-i)+1=j by omega]
  rw [←he]
  exact inside_raw H ⟨by omega,by omega⟩

end
end RectangleCells

end

/-! ## BouncingCurves -/
section

noncomputable section
namespace Slicing
open Set Filter
open scoped Topology

abbrev Curve (N : ℕ) := Bool × Fin N
def idx {N : ℕ} (i : Fin N) : ℤ := i.val+1
def raw (N : ℕ) (c : Curve N) (t : ℝ) := if c.1 then peak N (idx c.2) t else valley (idx c.2) t
theorem idx_pos {N : ℕ} (i : Fin N) : 1 ≤ idx i := by unfold idx; omega
theorem idx_le {N : ℕ} (i : Fin N) : idx i ≤ N := by have := i.isLt; unfold idx; omega
private theorem idx_inj {N : ℕ} {i j : Fin N} (h : idx i=idx j) : i=j := by
  unfold idx at h; apply Fin.ext; omega

theorem raw_graph_iff {N : ℕ} {t y : ℝ} : rawGraph N t y ↔ ∃ c : Curve N, raw N c t=y := by
  constructor
  · rintro ⟨i,hi,hi',hv⟩
    let j : Fin N := ⟨(i-1).toNat,by omega⟩
    have hj : idx j=i := by unfold idx j; simp; omega
    rcases hv with h|h
    · exact ⟨(false,j),by simpa [raw,hj] using h.symm⟩
    · exact ⟨(true,j),by simpa [raw,hj] using h.symm⟩
  · rintro ⟨⟨b,j⟩,rfl⟩
    exact ⟨idx j,idx_pos _,idx_le _,by cases b <;> simp [raw]⟩

theorem raw_cont (N : ℕ) (c : Curve N) : Continuous (raw N c) := by
  rcases c with ⟨b,i⟩; cases b
  · change Continuous (fun t : ℝ => |t-2*(idx i:ℝ)|); fun_prop
  · change Continuous (fun t : ℝ => width N - |t-2*(idx i:ℝ)|); fun_prop

private theorem left_valley {N : ℕ} (i : Fin N) : valley (idx i) (1/2)=2*(idx i:ℝ)-1/2 := by
  have ha : (1:ℝ) ≤ idx i := by exact_mod_cast idx_pos i
  unfold valley; rw [abs_of_nonpos (by linarith : 1/2-2*(idx i:ℝ) ≤ 0)]; ring

theorem raw_endpoints {N : ℕ} (c : Curve N) :
    raw N c (width N+1/2)=width N-raw N c (1/2) := by
  rcases c with ⟨b,i⟩
  have hi : (idx i:ℝ) ≤ N := by exact_mod_cast idx_le i
  have hr : 0 ≤ width N+1/2-2*(idx i:ℝ) := by unfold width; linarith
  have hp : (1:ℝ) ≤ idx i := by exact_mod_cast idx_pos i
  have hl : 1/2-2*(idx i:ℝ) ≤ 0 := by linarith
  cases b <;> simp only [raw,Bool.false_eq_true,ite_false,ite_true,peak,valley,abs_of_nonneg hr,abs_of_nonpos hl] <;> ring

theorem at_left_inj (N : ℕ) : Function.Injective (fun c : Curve N => raw N c (1/2)) := by
  rintro ⟨b,i⟩ ⟨d,j⟩ eq
  cases b <;> cases d <;> simp only [raw,Bool.false_eq_true,ite_false,ite_true,peak,left_valley,width] at eq
  · congr 1; apply idx_inj; exact_mod_cast (show (idx i:ℝ)=idx j by linarith)
  · have h : 4*idx i+4*idx j=4*(N:ℤ)+2 := by exact_mod_cast (show 4*(idx i:ℝ)+4*(idx j:ℝ)=4*(N:ℝ)+2 by linarith)
    omega
  · have h : 4*idx i+4*idx j=4*(N:ℤ)+2 := by exact_mod_cast (show 4*(idx i:ℝ)+4*(idx j:ℝ)=4*(N:ℝ)+2 by linarith)
    omega
  · congr 1; apply idx_inj; exact_mod_cast (show (idx i:ℝ)=idx j by linarith)

private theorem mixed_alt {N : ℕ} (i j : Fin N) {t : ℝ}
    (h : valley (idx i) t+valley (idx j) t=width N) :
    2*t=2*(idx i:ℝ)+2*(idx j:ℝ)-width N ∨
    2*t=2*(idx i:ℝ)+2*(idx j:ℝ)+width N := by
  have hi : (1:ℝ) ≤ idx i := by exact_mod_cast idx_pos i
  have hj : (1:ℝ) ≤ idx j := by exact_mod_cast idx_pos j
  have hI : (idx i:ℝ) ≤ N := by exact_mod_cast idx_le i
  have hJ : (idx j:ℝ) ≤ N := by exact_mod_cast idx_le j
  unfold valley width at *
  grind [abs_of_nonneg,abs_of_nonpos]

private theorem valleys_unique {N : ℕ} {i j : Fin N} (hne : i≠j) {t s : ℝ}
    (ht : valley (idx i) t=valley (idx j) t) (hs : valley (idx i) s=valley (idx j) s) : t=s := by
  have hij : (idx i:ℝ) ≠ idx j := by exact_mod_cast (fun he => hne (idx_inj he) : idx i ≠ idx j)
  have H {z : ℝ} (hz : valley (idx i) z=valley (idx j) z) : 2*z=2*(idx i:ℝ)+2*(idx j:ℝ) := by
    rcases abs_eq_abs.mp hz with he|he
    · exfalso; apply hij; linarith
    · linarith
  linarith [H ht,H hs]

private theorem mixed_unique {N : ℕ} (i j : Fin N) {t s : ℝ}
    (ht : t ∈ Ioo (1/2) (width N+1/2)) (hs : s ∈ Ioo (1/2) (width N+1/2))
    (he : valley (idx i) t+valley (idx j) t=width N)
    (he' : valley (idx i) s+valley (idx j) s=width N) : t=s := by
  rcases ht with ⟨ht,ht'⟩; rcases hs with ⟨hs,hs'⟩
  rcases mixed_alt i j he with H|H <;> rcases mixed_alt i j he' with J|J <;> linarith

theorem intersection_unique {N : ℕ} {c d : Curve N} (hne : c≠d) {t s : ℝ}
    (ht : t ∈ Ioo (1/2) (width N+1/2)) (hs : s ∈ Ioo (1/2) (width N+1/2))
    (he : raw N c t=raw N d t) (he' : raw N c s=raw N d s) : t=s := by
  rcases c with ⟨b,i⟩; rcases d with ⟨d,j⟩
  cases b <;> cases d <;> simp only [raw,Bool.false_eq_true,ite_false,ite_true,peak] at he he'
  · exact valleys_unique (i:=i) (j:=j) (fun hij => hne (by rw [hij])) he he'
  · exact mixed_unique i j ht hs (by linarith) (by linarith)
  · exact mixed_unique i j ht hs (by linarith) (by linarith)
  · exact valleys_unique (i:=i) (j:=j) (fun hij => hne (by rw [hij])) (by linarith) (by linarith)

private def plusIndex (N : ℕ) (c : Curve N) : ℤ := if c.1 then N-idx c.2 else -idx c.2
private def minusIndex (N : ℕ) (c : Curve N) : ℤ := if c.1 then N+idx c.2 else idx c.2

private theorem plus_inj (N : ℕ) : Function.Injective (plusIndex N) := by
  rintro ⟨b,i⟩ ⟨c,j⟩ h
  have := idx_pos i; have := idx_pos j; have := idx_le i; have := idx_le j
  cases b <;> cases c <;> simp only [plusIndex,Bool.false_eq_true,ite_false,ite_true] at h
  · congr 1; apply idx_inj; omega
  · omega
  · omega
  · congr 1; apply idx_inj; omega

private theorem minus_inj (N : ℕ) : Function.Injective (minusIndex N) := by
  rintro ⟨b,i⟩ ⟨c,j⟩ h
  have := idx_pos i; have := idx_pos j; have := idx_le i; have := idx_le j
  cases b <;> cases c <;> simp only [minusIndex,Bool.false_eq_true,ite_false,ite_true] at h
  · congr 1; exact idx_inj h
  · omega
  · omega
  · congr 1; apply idx_inj; omega

private theorem slopes (N : ℕ) (c : Curve N) (t : ℝ) :
    raw N c t=t+2*(plusIndex N c:ℝ) ∨ raw N c t= -t+2*(minusIndex N c:ℝ) := by
  rcases c with ⟨b,i⟩
  cases b <;> simp only [raw,peak,valley,width,plusIndex,minusIndex,Bool.false_eq_true,ite_false,ite_true,
    Int.cast_sub,Int.cast_add,Int.cast_neg,Int.cast_natCast] <;>
    rcases le_total 0 (t-2*(idx i:ℝ)) with ht|ht
  · left; rw [abs_of_nonneg ht]; ring
  · right; rw [abs_of_nonpos ht]; ring
  · right; rw [abs_of_nonneg ht]; ring
  · left; rw [abs_of_nonpos ht]; ring

theorem no_triple {N : ℕ} {a b c : Curve N} (hab : a≠b) (hbc : b≠c) (hac : a≠c) (t : ℝ) :
    ¬(raw N a t=raw N b t ∧ raw N b t=raw N c t) := by
  rintro ⟨h₁,h₂⟩
  have P {u v : Curve N} (hne : u≠v) : (plusIndex N u:ℝ) ≠ plusIndex N v := by
    exact_mod_cast (fun h => hne (plus_inj N h) : plusIndex N u ≠ plusIndex N v)
  have Q {u v : Curve N} (hne : u≠v) : (minusIndex N u:ℝ) ≠ minusIndex N v := by
    exact_mod_cast (fun h => hne (minus_inj N h) : minusIndex N u ≠ minusIndex N v)
  rcases slopes N a t with H|H <;> rcases slopes N b t with I|I <;> rcases slopes N c t with J|J <;>
    first | apply P hab; linarith | apply P hbc; linarith | apply P hac; linarith |
            apply Q hab; linarith | apply Q hbc; linarith | apply Q hac; linarith

private theorem root_between {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (hab : a<b)
    (hs : f a * f b < 0) : ∃ t ∈ Ioo a b, f t=0 := by
  rcases mul_neg_iff.mp hs with ⟨ha,hb⟩|⟨ha,hb⟩
  · obtain ⟨t,ht,he⟩ := intermediate_value_Icc' hab.le hf.continuousOn ⟨hb.le,ha.le⟩
    exact ⟨t,⟨lt_of_le_of_ne ht.1 (fun H => ha.ne' (H ▸ he)),lt_of_le_of_ne ht.2 (fun H => hb.ne (H ▸ he))⟩,he⟩
  · obtain ⟨t,ht,he⟩ := intermediate_value_Icc hab.le hf.continuousOn ⟨ha.le,hb.le⟩
    exact ⟨t,⟨lt_of_le_of_ne ht.1 (fun H => ha.ne (H ▸ he)),lt_of_le_of_ne ht.2 (fun H => hb.ne' (H ▸ he))⟩,he⟩

/-- With a single intersection, reversed endpoint orders force a proper crossing on every
pair of points straddling it, including arbitrarily close points. -/
theorem proper_crossing {N : ℕ} (hN : 0<N) (c d : Curve N) (hne : c≠d) :
    ∃ t ∈ Ioo (1/2) (width N+1/2), raw N c t=raw N d t ∧
    (∀ s ∈ Icc (1/2) (width N+1/2), raw N c s=raw N d s → s=t) ∧
    ∀ u ∈ Ico (1/2) t, ∀ v ∈ Ioc t (width N+1/2),
      (raw N c u-raw N d u)*(raw N c v-raw N d v)<0 := by
  let f := fun x => raw N c x-raw N d x
  have hf : Continuous f := (raw_cont _ _).sub (raw_cont _ _)
  have hleft : f (1/2)≠0 := fun h => hne (at_left_inj N (sub_eq_zero.mp h))
  have hv : f (width N+1/2) = -f (1/2) := by dsimp [f]; rw [raw_endpoints,raw_endpoints]; ring
  have hright : f (width N+1/2)≠0 := by rw [hv]; exact neg_ne_zero.mpr hleft
  have hp : f (1/2)*f (width N+1/2)<0 := by rw [hv]; nlinarith [sq_pos_of_ne_zero hleft]
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  obtain ⟨t,ht,he⟩ := root_between hf (show 1/2<width N+1/2 by unfold width; linarith) hp
  have hu {s : ℝ} (hs : s ∈ Icc (1/2) (width N+1/2)) (he' : f s=0) : s=t := by
    have h₁ : 1/2<s := lt_of_le_of_ne hs.1 (fun e => hleft (e ▸ he'))
    have h₂ : s<width N+1/2 := lt_of_le_of_ne hs.2 (fun e => hright (e ▸ he'))
    exact intersection_unique hne ⟨h₁,h₂⟩ ht (sub_eq_zero.mp he') (sub_eq_zero.mp he)
  refine ⟨t,ht,sub_eq_zero.mp he,fun s hs hh => hu hs (sub_eq_zero.mpr hh),?_⟩
  intro u hU v hV
  have hA : 0<f (1/2)*f u := by
    rcases lt_trichotomy (f (1/2)*f u) 0 with hh|hh|hh
    · obtain ⟨z,hz,hfz⟩ := root_between hf (lt_of_le_of_ne hU.1 (by rintro rfl; nlinarith [sq_nonneg (f (1/2))])) hh
      have := hu ⟨hz.1.le,(hz.2.trans hU.2).le.trans ht.2.le⟩ hfz; linarith [hz.2,hU.2]
    · have := hu ⟨hU.1,hU.2.le.trans ht.2.le⟩ ((mul_eq_zero.mp hh).resolve_left hleft); linarith [hU.2]
    · exact hh
  have hB : 0<f v*f (width N+1/2) := by
    rcases lt_trichotomy (f v*f (width N+1/2)) 0 with hh|hh|hh
    · obtain ⟨z,hz,hfz⟩ := root_between hf (lt_of_le_of_ne hV.2 (by intro heq; rw [heq] at hh; nlinarith [sq_nonneg (f (width N+1/2))])) hh
      have := hu ⟨ht.1.le.trans (hV.1.trans hz.1).le,hz.2.le⟩ hfz; linarith [hz.1,hV.1]
    · have := hu ⟨ht.1.le.trans hV.1.le,hV.2⟩ ((mul_eq_zero.mp hh).resolve_right hright); linarith [hV.1]
    · exact hh
  change f u*f v<0
  rcases mul_pos_iff.mp hA with hA|hA <;> rcases mul_pos_iff.mp hB with hB|hB <;>
    first | exact mul_neg_of_pos_of_neg hA.2 hB.1 | exact mul_neg_of_neg_of_pos hA.2 hB.1 |
            linarith [hA.1,hB.2]

private theorem abs_comp_flat {f : ℝ → ℝ} (h : HasDerivAt f 0 0) :
    HasDerivAt (fun t => f |t|) 0 0 := by
  let g := fun t => f |t|
  have hr : HasDerivWithinAt g 0 (Ici 0) 0 :=
    h.hasDerivWithinAt.congr (fun z hz => by simp [g,abs_of_nonneg (show 0 ≤ z from hz)]) (by simp [g])
  have hneg : HasDerivAt (fun z : ℝ => f (-z)) 0 0 := by
    have hh : HasDerivAt f 0 (-(0:ℝ)) := by simpa using h
    simpa [Function.comp_def] using hh.comp (0:ℝ) (hasDerivAt_neg (0:ℝ))
  have hl : HasDerivWithinAt g 0 (Iic 0) 0 :=
    hneg.hasDerivWithinAt.congr (fun z hz => by simp [g,abs_of_nonpos (show z ≤ 0 from hz)]) (by simp [g])
  simpa using hl.union hr

def smoothRaw (N : ℕ) (c : Curve N) (t : ℝ) := height (width N) (raw N c t)

theorem smooth_diff {N : ℕ} (hm : 0<width N) (c : Curve N) : Differentiable ℝ (smoothRaw N c) := by
  rcases c with ⟨b,i⟩
  let m := width N
  have hm' : 0< m := hm
  let a : ℝ := 2*idx i
  have aux {f : ℝ → ℝ} (hd : Differentiable ℝ f) (h0 : HasDerivAt f 0 0) :
      Differentiable ℝ (fun t => f |t-a|) := by
    intro t
    by_cases h : t-a=0
    · have HH : DifferentiableAt ℝ (fun u => f |u|) (t-a) := by rw [h]; exact (abs_comp_flat h0).differentiableAt
      change DifferentiableAt ℝ ((fun u : ℝ => f |u|) ∘ (fun u : ℝ => u-a)) t
      exact HH.comp t (show DifferentiableAt ℝ (fun u : ℝ => u-a) t from differentiableAt_id.sub_const a)
    · exact (hd _).comp t ((hasDerivAt_abs h).differentiableAt.comp t (differentiableAt_id.sub_const _))
  cases b
  · change Differentiable ℝ (fun t => height m |t-a|)
    apply aux (fun y => (height_deriv m y).differentiableAt)
    simpa only [density_zero hm'] using height_deriv m 0
  · change Differentiable ℝ (fun t => height m (m-|t-a|))
    apply aux (f:=fun z => height m (m-z)) (fun y => (height_deriv _ _).differentiableAt.comp y
      (differentiableAt_id.const_sub m))
    have hh := (height_deriv m (m-0)).comp 0 ((hasDerivAt_id (0:ℝ)).const_sub m)
    simpa [Function.comp_def,density_end hm'] using hh

theorem smooth_regular {N : ℕ} (hm : 0<width N) (c : Curve N) {t : ℝ}
    (ht : t ∈ Icc (1/2) (width N+1/2)) (hne : t≠2*(idx c.2:ℝ)) :
    deriv (smoothRaw N c) t≠0 := by
  rcases c with ⟨b,i⟩
  change t≠2*(idx i:ℝ) at hne
  let a : ℝ := 2*idx i
  have h0 : t-a≠0 := sub_ne_zero.mpr hne
  have hh := (hasDerivAt_abs h0).comp t ((hasDerivAt_id t).sub_const a)
  have hs : (SignType.sign (t-a):ℝ) ≠ 0 := by rcases lt_or_gt_of_ne h0 with hh|hh <;> simp [hh]
  have he := (raw_bounds (idx_pos i) (idx_le i) ht.1 ht.2).2
  change |t-a|<width N at he
  have ha := abs_pos.mpr h0
  cases b
  · have H := (height_deriv (width N) |t-a|).comp t hh
    change deriv (fun t => height (width N) |t-a|) t≠0
    simp only [Function.comp_def,id_eq] at H; rw [H.deriv]; exact mul_ne_zero (density_pos hm ha.ne' he.ne).ne' (mul_ne_zero hs one_ne_zero)
  · have H := (height_deriv (width N) (width N-|t-a|)).comp t (hh.const_sub (width N))
    change deriv (fun t => height (width N) (width N-|t-a|)) t≠0
    simp only [Function.comp_def,id_eq] at H; rw [H.deriv]; apply mul_ne_zero
    · exact (density_pos hm (by linarith) (by linarith)).ne'
    · exact neg_ne_zero.mpr (mul_ne_zero hs one_ne_zero)

end Slicing

end
end

/-! ## DiamondBounds -/
section

noncomputable section
namespace Slicing
open Set MeasureTheory

def rect (a b c d : ℝ) := Ioo a b ×ˢ Ioo c d
def reshape (m sx sy ox oy : ℝ) (p : ℝ×ℝ) := (sx*p.1+ox,sy*height m p.2+oy)

theorem reshape_rect {m sx sy : ℝ} (hm : 0< m) (hx : 0<sx) (hy : 0<sy)
    (ox oy a b c d : ℝ) :
    reshape m sx sy ox oy '' rect a b c d =
    rect (sx*a+ox) (sx*b+ox) (sy*height m c+oy) (sy*height m d+oy) := by
  ext ⟨t,y⟩; constructor
  · rintro ⟨⟨t',y'⟩,⟨⟨ha,hb⟩,⟨hc,hd⟩⟩,he⟩
    change (sx*t'+ox,sy*height m y'+oy)=(t,y) at he
    injection he with he₁ he₂; subst t; subst y
    exact ⟨⟨by nlinarith only [mul_pos hx (sub_pos.mpr ha)],by nlinarith only [mul_pos hx (sub_pos.mpr hb)]⟩,
      ⟨by nlinarith only [mul_pos hy (sub_pos.mpr (height_strict hm hc))],
       by nlinarith only [mul_pos hy (sub_pos.mpr (height_strict hm hd))]⟩⟩
  · rintro ⟨⟨ha,hb⟩,⟨hc,hd⟩⟩
    obtain ⟨z,hz⟩ := height_surj hm ((y-oy)/sy)
    refine ⟨((t-ox)/sx,z),⟨⟨(lt_div_iff₀ hx).2 (by linarith),(div_lt_iff₀ hx).2 (by linarith)⟩,?_,?_⟩,?_⟩
    · apply (height_strict hm).lt_iff_lt.mp; rw [hz]
      apply (lt_div_iff₀ hy).2; linarith
    · apply (height_strict hm).lt_iff_lt.mp; rw [hz]
      apply (div_lt_iff₀ hy).2; linarith
    · change (sx*((t-ox)/sx)+ox,sy*height m z+oy)=(t,y)
      rw [hz]; field_simp; ring_nf

theorem reshape_volume_rect {m sx sy : ℝ} (hm : 0< m) (hx : 0<sx) (hy : 0<sy)
    (ox oy : ℝ) {a b c d : ℝ} (hab : a ≤ b) (_hcd : c ≤ d) :
    volume (reshape m sx sy ox oy '' rect a b c d) =
    ENNReal.ofReal (sx*sy*((b-a)*(height m d-height m c))) := by
  rw [reshape_rect hm hx hy,rect,Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Ioo,Real.volume_Ioo,
    ←ENNReal.ofReal_mul (by nlinarith only [mul_nonneg hx.le (sub_nonneg.mpr hab)])]
  congr 1; ring

/-- Every positive clipped diamond contains a short vertical interval away from the two walls. -/
theorem diamond_sandwich {M : ℕ} (hM : 4 ≤ M) {i j : ℤ} (hi : 1 ≤ i) (hi' : i < (M:ℤ))
    (hn : ∃ x : ℝ, 1/2 < x ∧ x < (M:ℝ)+1/2 ∧ |x-(j:ℝ)|<1) :
    ∃ a b c d : ℝ, a<b ∧ c<d ∧
      rect a b c d ⊆ {p : ℝ×ℝ | p.1 ∈ Ioo (1/2) ((M:ℝ)+1/2) ∧ |p.1-(j:ℝ)|+|p.2-(i:ℝ)|<1} ∧
      1/512 ≤ (b-a)*(height M d-height M c) := by
  have hm : (4:ℝ) ≤ M := by exact_mod_cast hM
  have hir : (1:ℝ) ≤ i := by exact_mod_cast hi
  have hir' : (i:ℝ)+1 ≤ M := by exact_mod_cast (show i+1 ≤ (M:ℤ) by omega)
  obtain ⟨x,hxl,hxr,hxd⟩ := hn
  obtain ⟨hxd₁,hxd₂⟩ := abs_lt.mp hxd
  have hj : 0 ≤ j := by
    by_contra! h; have : (j:ℝ) ≤ -1 := by exact_mod_cast (show j ≤ -1 by omega)
    linarith
  have hj' : j ≤ (M:ℤ)+1 := by
    by_contra! h; have : (M:ℝ)+2 ≤ j := by exact_mod_cast (show (M:ℤ)+2 ≤ j by omega)
    linarith
  have hor : ∃ a : ℝ, 1/2 ≤ a ∧ a+1/8 ≤ (M:ℝ)+1/2 ∧
      (j:ℝ)-3/4 ≤ a ∧ a+1/8 ≤ (j:ℝ)+3/4 := by
    rcases eq_or_lt_of_le hj with he|hh
    · subst j; refine ⟨1/2,le_rfl,?_,?_,?_⟩ <;> push_cast <;> linarith
    · rcases eq_or_lt_of_le hj' with he|hh'
      · subst j; refine ⟨(M:ℝ)+3/8,?_,?_,?_,?_⟩ <;> push_cast <;> linarith
      · have h1 : (1:ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
        have h2 : (j:ℝ) ≤ M := by exact_mod_cast (show j ≤ (M:ℤ) by omega)
        exact ⟨j,by linarith,by linarith,by linarith,by linarith⟩
  have vert : ∃ c : ℝ, 1+1/8 ≤ c ∧ c+1/8 ≤ M-1-1/8 ∧
      (i:ℝ)-1/4 ≤ c ∧ c+1/8 ≤ (i:ℝ)+1/4 := by
    by_cases hh : i+1=(M:ℤ)
    · have H : (i:ℝ)+1=M := by exact_mod_cast hh
      exact ⟨(i:ℝ)-1/4,by linarith,by linarith,by linarith,by linarith⟩
    · have H : (i:ℝ)+2 ≤ M := by exact_mod_cast (show i+2 ≤ (M:ℤ) by omega)
      exact ⟨(i:ℝ)+1/8,by linarith,by linarith,by linarith,by linarith⟩
  obtain ⟨a,h1,h2,h3,h4⟩ := hor
  obtain ⟨c,h5,h6,h7,h8⟩ := vert
  refine ⟨a,a+1/8,c,c+1/8,by linarith,by linarith,?_,?_⟩
  · rintro ⟨t,y⟩ ⟨⟨ha,hb⟩,⟨hc,hd⟩⟩
    exact ⟨⟨by linarith,by linarith⟩,by
      have h9 : |t-(j:ℝ)|<3/4 := abs_lt.mpr ⟨by linarith,by linarith⟩
      have h10 : |y-(i:ℝ)|<1/4 := abs_lt.mpr ⟨by linarith,by linarith⟩
      change |t-(j:ℝ)|+|y-(i:ℝ)|<1; linarith⟩
  · have HH := height_middle (by norm_num : (1/8:ℝ) ≤ 1) h5 (show c ≤ c+1/8 by linarith) h6
    nlinarith

end Slicing

end
end

/-! ## ComponentCount -/
section

/-! Count the actual connected components by their two boundary bands and
the parity-indexed centers of the clipped diamonds. -/
noncomputable section
namespace Slicing
open Set RectangleCells

def regions (s : Set Plane) : Set (Set Plane) :=
  {C | ∃ p ∈ s, connectedComponentIn s p = C}

theorem regions_image (e : Plane ≃ₜ Plane) (s : Set Plane) :
    regions (e '' s) = (fun C => e '' C) '' regions s := by
  ext C
  constructor
  · rintro ⟨_,⟨p,hp,rfl⟩,rfl⟩
    exact ⟨_,⟨p,hp,rfl⟩,(component_image e hp).symm⟩
  · rintro ⟨_,⟨p,hp,rfl⟩,rfl⟩
    exact ⟨_,⟨p,hp,rfl⟩,component_image e hp⟩

theorem regions_ncard_image (e : Plane ≃ₜ Plane) (s : Set Plane) :
    (regions (e '' s)).ncard = (regions s).ncard := by
  rw [regions_image, ncard_image_of_injective _ e.injective.image_injective]

private abbrev Pos (N : ℕ) := Fin (2*N-1) × Fin (N+1)
private abbrev Label (N : ℕ) := Option (Option (Pos N))
private def row {N : ℕ} (v : Pos N) : ℤ := v.1.val+1
private def col {N : ℕ} (v : Pos N) : ℤ := 2*v.2.val+(v.1.val:ℤ)%2
private def cell {N : ℕ} (low high : ℝ → ℝ) : Label N → Set Plane
  | none => lowerBand (1/2) ((2*N:ℕ)+1/2:ℝ) low
  | some none => upperBand (1/2) ((2*N:ℕ)+1/2:ℝ) (2*N:ℕ) high
  | some (some v) => diamond (1/2) ((2*N:ℕ)+1/2:ℝ) (row v) (col v)

private theorem indices {N : ℕ} (v : Pos N) :
    1 ≤ row v ∧ row v < (2*N:ℕ) ∧ 0 ≤ col v ∧ col v ≤ (2*N:ℕ)+1 ∧ Odd (row v+col v) := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := v
  simp only [row,col]
  refine ⟨by omega,by omega,by omega,by omega,⟨(a:ℤ)/2+(a:ℤ)%2+b,by omega⟩⟩

private theorem find_indices {N : ℕ} {i j : ℤ} (hi : 1 ≤ i) (him : i < (2*N:ℕ))
    (hj : 0 ≤ j) (hjm : j ≤ (2*N:ℕ)+1) (hij : Odd (i+j)) :
    ∃ v : Pos N, row v=i ∧ col v=j := by
  obtain ⟨k,hk⟩ := hij
  refine ⟨(⟨(i-1).toNat,by omega⟩,⟨(j/2).toNat,by omega⟩),?_,?_⟩ <;>
    simp only [row,col] <;> omega

private theorem sample {N : ℕ} (hn : 2 ≤ N) (v : Pos N) :
    ∃ x : ℝ, (x,(row v:ℝ)) ∈ diamond (1/2) ((2*N:ℕ)+1/2:ℝ) (row v) (col v) := by
  obtain ⟨_,_,hl,hr,_⟩ := indices v
  have hN : (4:ℝ) ≤ (2*N:ℕ) := by exact_mod_cast (show 4 ≤ 2*N by omega)
  by_cases h₁ : col v=0
  · refine ⟨3/4,?_⟩
    simp only [diamond,mem_ofPred_eq,h₁,Int.cast_zero,sub_zero,sub_self,abs_zero,add_zero,mem_Ioo]
    constructor
    · constructor <;> linarith
    · norm_num
  by_cases h₂ : col v=(2*N:ℕ)+1
  · refine ⟨(2*N:ℕ)+1/4,?_⟩
    simp only [diamond,mem_ofPred_eq,h₂,Int.cast_add,Int.cast_one,Int.cast_natCast,
      sub_self,abs_zero,add_zero,mem_Ioo]
    exact ⟨⟨by linarith,by linarith⟩,abs_lt.mpr ⟨by linarith,by linarith⟩⟩
  · have ha : (1:ℝ) ≤ col v := by exact_mod_cast (show 1≤col v by omega)
    have hb : (col v:ℝ) ≤ (2*N:ℕ) := by exact_mod_cast (show col v≤(2*N:ℕ) by omega)
    refine ⟨col v,?_⟩
    change _ ∧ |(col v:ℝ)-(col v:ℝ)|+|(row v:ℝ)-(row v:ℝ)|<1
    exact ⟨⟨by linarith,by linarith⟩,by simp⟩

private theorem cell_injective {N : ℕ} (hn : 2 ≤ N) {low high : ℝ → ℝ}
    (hL : ∀ x, low x ≤ 1) (hU : ∀ x, (2*N:ℕ)-1 ≤ high x)
    (h0 : ∀ x, 0 ≤ low x) :
    Function.Injective (cell (N:=N) low high) := by
  let M : ℝ := (2*N:ℕ)
  have hm : 4 ≤ M := by dsimp [M]; exact_mod_cast (show 4≤2*N by omega)
  have hLU : cell (N:=N) low high none ≠ cell (N:=N) low high (some none) := by
    intro he
    have hp : ((1:ℝ),(-1/2:ℝ)) ∈ cell (N:=N) low high none :=
      ⟨⟨by norm_num,by change (1:ℝ)<M+1/2; linarith⟩,by norm_num,by linarith [h0 1]⟩
    rw [he] at hp
    have hh := hp.2.1
    have hu : M-1 ≤ high 1 := hU _
    change high 1 < -1/2 at hh
    linarith
  have both (v : Pos N) :
      cell (N:=N) low high (some (some v)) ≠ cell (N:=N) low high none ∧
      cell (N:=N) low high (some (some v)) ≠ cell (N:=N) low high (some none) := by
    obtain ⟨x,hx⟩ := sample hn v
    obtain ⟨hi,hi',_,_,_⟩ := indices v
    have hr : (1:ℝ) ≤ row v := by exact_mod_cast hi
    have hs : (row v:ℝ) ≤ (2*N:ℕ)-1 := by exact_mod_cast (show row v ≤ (2*N:ℕ)-1 by omega)
    change (x,(row v:ℝ)) ∈ cell (N:=N) low high (some (some v)) at hx
    constructor <;> intro he <;> rw [he] at hx
    · exact (not_lt_of_ge ((hL x).trans hr)) hx.2.2
    · exact (not_lt_of_ge (hs.trans (hU x))) hx.2.1
  intro a b he
  rcases a with _ | (_ | v) <;> rcases b with _ | (_ | w)
  · rfl
  · exact (hLU he).elim
  · exact ((both w).1 he.symm).elim
  · exact (hLU he.symm).elim
  · rfl
  · exact ((both w).2 he.symm).elim
  · exact ((both v).1 he).elim
  · exact ((both v).2 he).elim
  · obtain ⟨x,hx⟩ := sample hn v
    have hy : (x,(row v:ℝ)) ∈ cell (N:=N) low high (some (some w)) := he ▸ hx
    obtain ⟨hi,hj⟩ := diamond_center_unique (indices v).2.2.2.2 (indices w).2.2.2.2 hx hy
    congr 2
    apply Prod.ext <;> apply Fin.ext
    · unfold row at hi; omega
    · unfold row at hi; unfold col at hj; omega

theorem raw_component_count {N : ℕ} (hn : 2 ≤ N) {g : Plane → Prop} {low high : ℝ → ℝ}
    (H : GridData (1/2) ((2*N:ℕ)+1/2:ℝ) (2*N) g low high)
    (hL : ∀ x, low x ≤ 1) (hU : ∀ x, (2*N:ℕ)-1 ≤ high x) (h0 : ∀ x, 0 ≤ low x) :
    (regions (rawComplement (1/2) ((2*N:ℕ)+1/2:ℝ) (2*N:ℕ) g)).ncard = 1+N*(2*N+1) := by
  let M : ℝ := (2*N:ℕ)
  have hm : 4 ≤ M := by dsimp [M]; exact_mod_cast (show 4≤2*N by omega)
  let s := rawComplement (1/2) (M+1/2) M g
  have he : regions s = range (cell (N:=N) low high) := by
    ext C
    constructor
    · rintro ⟨p,hp,rfl⟩
      rcases classify_component H hp with hl|hu|⟨i,j,hi,hm',ho,hc⟩
      · exact ⟨none,hl.symm⟩
      · exact ⟨some none,hu.symm⟩
      · have hmem := mem_connectedComponentIn hp
        change p ∈ connectedComponentIn s p at hmem
        rw [hc] at hmem
        have hx := hmem.1
        have hd : |p.1-(j:ℝ)|<1 := by linarith only [hmem.2,abs_nonneg (p.2-(i:ℝ))]
        obtain ⟨hxl,hxr⟩ := abs_lt.mp hd
        have hj : 0 ≤ j := by
          by_contra! hh
          have hj' : (j:ℝ) ≤ -1 := by exact_mod_cast (show j≤ -1 by omega)
          linarith only [hx.1,hxr,hj']
        have hj' : j ≤ (2*N:ℕ)+1 := by
          by_contra! hh
          have hv : (2*N:ℕ)+2 ≤ (j:ℝ) := by exact_mod_cast (show (2*N:ℕ)+2 ≤ j by omega)
          linarith only [hx.2,hxl,hv]
        obtain ⟨v,h₁,h₂⟩ := find_indices hi hm' hj hj' ho
        exact ⟨some (some v),by simpa only [cell,h₁,h₂] using hc.symm⟩
    · rintro ⟨u,rfl⟩
      have hx : (1:ℝ) ∈ Ioo (1/2) (M+1/2) := ⟨by norm_num,by linarith⟩
      rcases u with _ | (_ | v)
      · have hp : ((1:ℝ),(-1/2:ℝ)) ∈ lowerBand (1/2) (M+1/2) low :=
          ⟨hx,by norm_num,by linarith [h0 1]⟩
        have hr : ((1:ℝ),(-1/2:ℝ)) ∈ s := by
          refine ⟨hx,⟨by norm_num,by change (-1/2:ℝ)<M+1; linarith⟩,?_⟩
          intro hg; have hh := (H.between _ hx hg).1; exact (not_le_of_gt hp.2.2) hh
        exact ⟨_,hr,lower_component H hp⟩
      · have hp : ((1:ℝ),M+1/2) ∈ upperBand (1/2) (M+1/2) M high :=
          ⟨hx,by have hh : high 1 ≤ M := H.highLe _ hx; linarith,by linarith⟩
        have hr : ((1:ℝ),M+1/2) ∈ s := by
          refine ⟨hx,⟨by change (-1:ℝ)<M+1/2; linarith,by change M+1/2<M+1; linarith⟩,?_⟩
          intro hg; exact (not_le_of_gt hp.2.1) (H.between _ hx hg).2
        exact ⟨_,hr,upper_component H hp⟩
      · obtain ⟨x,hx'⟩ := sample hn v
        obtain ⟨hi,hi',_,_,ho⟩ := indices v
        have hp := diamond_subset_raw H hi hi' ho hx'
        refine ⟨_,hp,?_⟩
        have hc := mem_connectedComponentIn hp
        rcases classify_component H hp with h|h|⟨i,j,_,_,ho',he⟩
        · rw [h] at hc
          have hr : (1:ℝ) ≤ row v := by exact_mod_cast hi
          exact (not_lt_of_ge ((hL x).trans hr) hc.2.2).elim
        · rw [h] at hc
          have hs : (row v:ℝ) ≤ (2*N:ℕ)-1 := by exact_mod_cast (show row v ≤ (2*N:ℕ)-1 by omega)
          exact (not_lt_of_ge (hs.trans (hU x)) hc.2.1).elim
        · rw [he] at hc
          obtain ⟨rfl,rfl⟩ := diamond_center_unique ho ho' hx' hc
          exact he
  change (regions s).ncard = _
  rw [he,ncard_range_of_injective (cell_injective hn hL hU h0),Nat.card_eq_fintype_card]
  simp only [Label,Pos,Fintype.card_option,Fintype.card_prod,Fintype.card_fin]
  have h : 2*N-1+1=2*N := by omega
  nlinarith

end Slicing

end
end

/-! ## CellAreas -/
section

noncomputable section
namespace Slicing
open Set MeasureTheory RectangleCells

private theorem area_lower {M sx sy : ℝ} (hm : 0<M) (hx : 0<sx) (hy : 0<sy)
    (ox oy : ℝ) {C : Set Plane} {a b c d : ℝ} (hab : a≤b) (hcd : c≤d)
    (hsub : rect a b c d ⊆ C) (harea : 1/512 ≤ (b-a)*(height M d-height M c)) :
    ENNReal.ofReal (sx*sy/512) ≤ volume (reshape M sx sy ox oy '' C) := by
  apply le_trans _ (measure_mono (image_mono hsub))
  rw [reshape_volume_rect hm hx hy ox oy hab hcd]
  apply ENNReal.ofReal_le_ofReal
  linarith only [mul_le_mul_of_nonneg_left harea (mul_nonneg hx.le hy.le)]

private theorem area_upper {M sx sy : ℝ} (hm : 0<M) (hx : 0<sx) (hy : 0<sy)
    (ox oy : ℝ) {C : Set Plane} {a b c d : ℝ} (hab : a≤b) (hcd : c≤d)
    (hsub : C ⊆ rect a b c d) (harea : (b-a)*(height M d-height M c) ≤ 4) :
    volume (reshape M sx sy ox oy '' C) ≤ ENNReal.ofReal (4*(sx*sy)) := by
  apply le_trans (measure_mono (image_mono hsub))
  rw [reshape_volume_rect hm hx hy ox oy hab hcd]
  apply ENNReal.ofReal_le_ofReal
  linarith only [mul_le_mul_of_nonneg_left harea (mul_nonneg hx.le hy.le)]

theorem cell_area_bounds {M : ℕ} {g : Plane → Prop} {low high : ℝ → ℝ}
    (H : GridData (1/2) ((M:ℝ)+1/2) M g low high) (hM : 4 ≤ M)
    (hlow : ∀ x ∈ Ioo (1/2) ((M:ℝ)+1/2), low x ≤ 1)
    (hhigh : ∀ x ∈ Ioo (1/2) ((M:ℝ)+1/2), (M:ℝ)-1 ≤ high x)
    {p : Plane} (hp : p ∈ rawComplement (1/2) ((M:ℝ)+1/2) M g)
    {sx sy : ℝ} (hx : 0<sx) (hy : 0<sy) (ox oy : ℝ) :
    let C := connectedComponentIn (rawComplement (1/2) ((M:ℝ)+1/2) M g) p
    ENNReal.ofReal (sx*sy/512) ≤ volume (reshape M sx sy ox oy '' C) ∧
    volume (reshape M sx sy ox oy '' C) ≤ ENNReal.ofReal (4*(sx*sy)) := by
  dsimp only
  have hM' : (4:ℝ)≤M := by exact_mod_cast hM
  have hm : 0<(M:ℝ) := by linarith
  have hr : (1/2:ℝ)≤(M:ℝ)+1/2 := by linarith
  have h1 : (1:ℝ)≤M := by linarith
  have hwall := height_wall_positive h1
  have thick : 1/512 ≤ (M:ℝ)*(height M 0-height M (-1)) := by
    have h := (div_le_iff₀ (show 0<4*(M:ℝ) by positivity)).mp hwall
    linarith
  have topt := height_reflect_sub (M:ℝ) (-1) 0
  simp only [sub_neg_eq_add,sub_zero] at topt
  rcases classify_component H hp with hb | hb | ⟨i,j,hi,hi',_,heq⟩
  · rw [hb]
    constructor
    · apply area_lower hm hx hy ox oy hr (show (-1:ℝ)≤0 by norm_num)
      · exact fun z hz => ⟨hz.1,hz.2.1,hz.2.2.trans_le (H.lowNonneg _ hz.1)⟩
      · simpa using thick
    · apply area_upper hm hx hy ox oy hr (show (-1:ℝ)≤1 by norm_num)
      · exact fun z hz => ⟨hz.1,hz.2.1,hz.2.2.trans_le (hlow _ hz.1)⟩
      · have h := (le_div_iff₀ hm).mp (height_wall_bot h1)
        linarith
  · rw [hb]
    constructor
    · apply area_lower hm hx hy ox oy hr (show (M:ℝ)≤M+1 by linarith)
      · exact fun z hz => ⟨hz.1,(H.highLe _ hz.1).trans_lt hz.2.1,hz.2.2⟩
      · simpa [topt] using thick
    · apply area_upper hm hx hy ox oy hr (show (M:ℝ)-1≤M+1 by linarith)
      · exact fun z hz => ⟨hz.1,(hhigh _ hz.1).trans_lt hz.2.1,hz.2.2⟩
      · have h := (le_div_iff₀ hm).mp (height_wall_top h1)
        linarith
  · have hmem := mem_connectedComponentIn hp
    rw [heq] at hmem
    have hpos : |p.1-(j:ℝ)|<1 := by linarith only [hmem.2,abs_nonneg (p.2-(i:ℝ))]
    obtain ⟨a,b,c,d,hab,hcd,hsub,ha⟩ := diamond_sandwich hM hi hi' ⟨p.1,hmem.1.1,hmem.1.2,hpos⟩
    rw [heq]
    constructor
    · exact area_lower hm hx hy ox oy hab.le hcd.le hsub ha
    · apply area_upper hm hx hy ox oy (show (j:ℝ)-1≤j+1 by linarith)
        (show (i:ℝ)-1 ≤ i+1 by linarith)
      · intro z hz
        have h1 : |z.1-(j:ℝ)| < 1 := by linarith only [hz.2,abs_nonneg (z.2-(i:ℝ))]
        have h2 : |z.2-(i:ℝ)| < 1 := by linarith only [hz.2,abs_nonneg (z.1-(j:ℝ))]
        rw [abs_lt] at h1 h2
        exact ⟨⟨by linarith [h1.1],by linarith [h1.2]⟩,⟨by linarith [h2.1],by linarith [h2.2]⟩⟩
      · have h := height_lipschitz (m:=(M:ℝ)) (show (i:ℝ)-1 ≤ i+1 by linarith)
        nlinarith only [h]

end Slicing

end
end

/-! ## Coordinates -/
section

noncomputable section
namespace Slicing
open Set Real

private def affIso (s o : ℝ) (hs : 0<s) : ℝ ≃o ℝ where
  toFun x := s*x+o
  invFun y := (y-o)/s
  left_inv x := by dsimp; field_simp; ring
  right_inv y := by dsimp; field_simp; ring
  map_rel_iff' := by intro x y; change s*x+o ≤ s*y+o ↔ x ≤ y; simp [hs]

def xScale (N : ℕ) := π/width N
def yScale (N : ℕ) := 2/(height (width N) (width N+1)-height (width N) (-1))
theorem xScale_pos {N : ℕ} (hm : 0<width N) : 0<xScale N := div_pos pi_pos hm
theorem yScale_pos {N : ℕ} (hm : 0<width N) : 0<yScale N :=
  div_pos (by norm_num) (sub_pos.mpr (height_strict hm (by linarith)))
def xOffset (N : ℕ) := -xScale N/2
def yOffset (N : ℕ) := -1-yScale N*height (width N) (-1)
def xAxis {N : ℕ} (hm : 0<width N) := affIso (xScale N) (xOffset N) (xScale_pos hm)
def yAxis {N : ℕ} (hm : 0<width N) := (heightIso hm).trans (affIso (yScale N) (yOffset N) (yScale_pos hm))
def chart {N : ℕ} (hm : 0<width N) : (ℝ×ℝ) ≃ₜ (ℝ×ℝ) :=
  (xAxis hm).toHomeomorph.prodCongr (yAxis hm).toHomeomorph
theorem chart_eq {N : ℕ} (hm : 0<width N) (p : ℝ×ℝ) :
    chart hm p=reshape (width N) (xScale N) (yScale N) (xOffset N) (yOffset N) p := rfl

theorem xFirst {N : ℕ} (hm : 0<width N) : xAxis hm (1/2)=0 := by
  change xScale N*(1/2)+(-xScale N/2)=0; ring
theorem xLast {N : ℕ} (hm : 0<width N) : xAxis hm (width N+1/2)=π := by
  change π/width N*(width N+1/2)+(-(π/width N)/2)=π
  field_simp [hm.ne']; ring
theorem yBottom {N : ℕ} (hm : 0<width N) : yAxis hm (-1) = -1 := by
  change yScale N*height _ _ +(-1-yScale N*height _ _)= -1; ring
theorem yTop {N : ℕ} (hm : 0<width N) : yAxis hm (width N+1)=1 := by
  have h := sub_pos.mpr (height_strict hm (show -1<width N+1 by linarith))
  change 2/(height _ _-height _ _)*height _ _ +(-1-2/(height _ _-height _ _)*height _ _)=1
  field_simp [h.ne']; ring

def graph {N : ℕ} (hm : 0<width N) (c : Curve N) (x : ℝ) : ℝ :=
  yAxis hm (raw N c ((xAxis hm).symm x))

theorem graph_range {N : ℕ} (hm : 0<width N) (c : Curve N) {x : ℝ} (hx : x ∈ Icc 0 π) :
    graph hm c x ∈ Ioo (-1) 1 := by
  let t := (xAxis hm).symm x
  have ht : t ∈ Icc (1/2) (width N+1/2) :=
    ⟨(xAxis hm).le_symm_apply.mpr (by rw [xFirst]; exact hx.1),
     (xAxis hm).symm_apply_le.mpr (by rw [xLast]; exact hx.2)⟩
  have hh := raw_bounds (idx_pos c.2) (idx_le c.2) ht.1 ht.2
  have hb : -1 < raw N c t ∧ raw N c t < width N+1 := by
    rcases c with ⟨b,i⟩; cases b <;> simp only [raw,Bool.false_eq_true,ite_false,ite_true,peak] <;>
      constructor <;> linarith [hh.1,hh.2]
  exact ⟨(yBottom hm) ▸ (yAxis hm).strictMono hb.1,(yTop hm) ▸ (yAxis hm).strictMono hb.2⟩

theorem graph_diff {N : ℕ} (hm : 0<width N) (c : Curve N) : Differentiable ℝ (graph hm c) := by
  change Differentiable ℝ (fun x => yScale N*smoothRaw N c ((x-xOffset N)/xScale N)+yOffset N)
  apply Differentiable.add_const; apply Differentiable.const_mul
  exact (smooth_diff hm c).comp ((differentiable_id.sub_const _).div_const _)

theorem only_one_turn {N : ℕ} (hm : 0<width N) (c : Curve N) {x : ℝ} (hx : x ∈ Ioo 0 π)
    (h : IsLocalExtr (graph hm c) x) : x=xAxis hm (2*(idx c.2:ℝ)) := by
  let t := (xAxis hm).symm x
  have ht : t ∈ Icc (1/2) (width N+1/2) :=
    ⟨(xAxis hm).le_symm_apply.mpr (by rw [xFirst]; exact hx.1.le),
     (xAxis hm).symm_apply_le.mpr (by rw [xLast]; exact hx.2.le)⟩
  by_contra hne
  have hn : t≠2*(idx c.2:ℝ) := fun he => hne ((xAxis hm).symm_apply_eq.mp he)
  have hd := (smooth_diff hm c t).hasDerivAt
  have ha : HasDerivAt (fun x : ℝ => (x-xOffset N)/xScale N) (1/xScale N) x :=
    ((hasDerivAt_id x).sub_const _).div_const _
  have HH : HasDerivAt (smoothRaw N c) (deriv (smoothRaw N c) t) ((x-xOffset N)/xScale N) := hd
  have H := (HasDerivAt.const_mul (yScale N) (HH.comp x ha)).add_const (yOffset N)
  change HasDerivAt (graph hm c) _ x at H
  have heq := H.deriv.symm.trans h.deriv_eq_zero
  exact (mul_ne_zero (yScale_pos hm).ne' (mul_ne_zero (smooth_regular hm c ht hn)
    (div_ne_zero one_ne_zero (xScale_pos hm).ne'))) heq

theorem graph_no_triple {N : ℕ} (hm : 0<width N) {a b c : Curve N}
    (hab : a≠b) (hbc : b≠c) (hac : a≠c) (x : ℝ) :
    ¬(graph hm a x=graph hm b x ∧ graph hm b x=graph hm c x) := by
  rintro ⟨h1,h2⟩
  exact no_triple hab hbc hac _ ⟨(yAxis hm).injective h1,(yAxis hm).injective h2⟩

def crosses {ι : Type*} (f : ι → ℝ → ℝ) (i j : ι) : Prop :=
  ∃ x ∈ Ioo 0 π, f i x=f j x ∧
    (∀ y ∈ Icc 0 π, f i y=f j y → y=x) ∧
    ∀ u ∈ Ico 0 x, ∀ v ∈ Ioc x π, (f i u-f j u)*(f i v-f j v)<0

theorem graph_crosses {N : ℕ} (hm : 0<width N) (c d : Curve N) (hne : c≠d) :
    crosses (graph hm) c d := by
  have hn : 0<N := by
    by_contra! h
    have e : N=0 := by omega
    simp [e,width] at hm
  obtain ⟨t,ht,he,hu,hp⟩ := proper_crossing hn c d hne
  set X := xAxis hm
  set Y := yAxis hm
  have left : X (1/2)=0 := xFirst hm
  have right : X (width N+1/2)=π := xLast hm
  refine ⟨X t,⟨left ▸ X.strictMono ht.1,right ▸ X.strictMono ht.2⟩,?_,?_,?_⟩
  · change Y (raw N c (X.symm (X t)))=Y (raw N d (X.symm (X t)))
    rw [X.symm_apply_apply,he]
  · intro y hy h
    have h1 : 1/2 ≤ X.symm y := X.le_symm_apply.mpr (left ▸ hy.1)
    have h2 : X.symm y ≤ width N+1/2 := X.symm_apply_le.mpr (right ▸ hy.2)
    exact X.symm_apply_eq.mp (hu _ ⟨h1,h2⟩ (Y.injective h))
  · intro u hu' v hv'
    have rawu : X.symm u ∈ Ico (1/2) t :=
      ⟨X.le_symm_apply.mpr (left ▸ hu'.1),X.symm_apply_lt.mpr hu'.2⟩
    have rawv : X.symm v ∈ Ioc t (width N+1/2) :=
      ⟨X.lt_symm_apply.mpr hv'.1,X.symm_apply_le.mpr (right ▸ hv'.2)⟩
    rcases mul_neg_iff.mp (hp _ rawu _ rawv) with ⟨h1,h2⟩|⟨h1,h2⟩
    · exact mul_neg_of_pos_of_neg (sub_pos.mpr (Y.strictMono (sub_pos.mp h1))) (sub_neg.mpr (Y.strictMono (sub_neg.mp h2)))
    · exact mul_neg_of_neg_of_pos (sub_neg.mpr (Y.strictMono (sub_neg.mp h1))) (sub_pos.mpr (Y.strictMono (sub_pos.mp h2)))

end Slicing

end
end

/-! ## SlicingTheRectangle -/
section

/-! # A counterexample to Conjecture 3 of Dan Ismailescu, Slicing the Pie (2003).
For every even number of curves at least four, the largest and smallest actual cells
have ratio at most 2048. The same bound holds on the exact source rectangle. -/
noncomputable section
namespace Slicing
open Set Real MeasureTheory RectangleCells
open scoped ENNReal

def complement {ι : Type*} (f : ι → ℝ → ℝ) : Set (ℝ×ℝ) :=
  {p | p.1 ∈ Ioo 0 π ∧ p.2 ∈ Ioo (-1) 1 ∧ ∀ j, p.2≠f j p.1}

def rawRegion (N : ℕ) := rawComplement (1/2) (width N+1/2) (width N) (fun p => rawGraph N p.1 p.2)

theorem raw_grid_data {N : ℕ} (hn : 2 ≤ N) :
    GridData (1/2) (width N+1/2) (2*N) (fun p => rawGraph N p.1 p.2) low (high N) := by
  have hm : (4:ℝ) ≤ width N := by
    have h : (2:ℝ) ≤ N := by exact_mod_cast hn
    unfold width; linarith
  have H : ((2*N:ℕ):ℝ)=width N := by unfold width; push_cast; rfl
  have hl {t : ℝ} (ht : t ∈ Ioo (1/2) (width N+1/2)) : rawGraph N t (low t) :=
    (raw_iff_diagonals ht.1.le ht.2.le (low_range t).1 ((low_range t).2.trans (by linarith))).2 (low_grid _)
  refine ⟨low_cont,high_cont _,fun t _ => (low_range t).1,?_,fun _ ht => hl ht,
    fun _ ht => raw_reflect (hl ht),fun p hp h => raw_between hp.1.le hp.2.le h,?_⟩
  · intro t _; rw [H]; unfold high; linarith [(low_range t).1]
  · intro p ht hy; rw [H] at hy
    exact raw_iff_diagonals ht.1.le ht.2.le hy.1 hy.2

theorem chart_complement {N : ℕ} (hm : 0<width N) :
    chart hm '' rawRegion N = complement (graph hm) := by
  set X := xAxis hm
  set Y := yAxis hm
  have h {t y : ℝ} : chart hm (t,y) ∈ complement (graph hm) ↔ (t,y) ∈ rawRegion N := by
    change (X t ∈ Ioo 0 π ∧ Y y ∈ Ioo (-1) 1 ∧
      ∀ i, Y y≠Y (raw N i (X.symm (X t)))) ↔
      (t ∈ Ioo (1/2) (width N+1/2) ∧ y ∈ Ioo (-1) (width N+1) ∧ ¬rawGraph N t y)
    have xl : X (1/2)=0 := xFirst hm
    have xr : X (width N+1/2)=π := xLast hm
    have yl : Y (-1)= -1 := yBottom hm
    have yr : Y (width N+1)=1 := yTop hm
    have xI : X t ∈ Ioo 0 π ↔ t ∈ Ioo (1/2) (width N+1/2) := by
      change 0<X t ∧ X t<π ↔ _; rw [←xl,←xr,X.lt_iff_lt,X.lt_iff_lt]; rfl
    have yI : Y y ∈ Ioo (-1) 1 ↔ y ∈ Ioo (-1) (width N+1) := by
      change -1<Y y ∧ Y y<1 ↔ _
      calc
        _ ↔ Y (-1)<Y y ∧ Y y<Y (width N+1) := by rw [yl,yr]
        _ ↔ _ := by rw [Y.lt_iff_lt,Y.lt_iff_lt]; rfl
    rw [xI,yI,X.symm_apply_apply,raw_graph_iff,not_exists]
    apply and_congr_right; intro _; apply and_congr_right; intro _
    apply forall_congr'; intro _; exact (not_congr Y.injective.eq_iff).trans ne_comm
  ext p
  obtain ⟨⟨x,y⟩,rfl⟩ := (chart hm).surjective p
  exact ((chart hm).injective.mem_set_image).trans (h (t:=x) (y:=y)).symm

theorem actual_cell_bounds {N : ℕ} (hn : 2 ≤ N) (hm : 0<width N)
    {p : ℝ×ℝ} (hp : p ∈ complement (graph hm)) :
    ENNReal.ofReal (xScale N*yScale N/512) ≤ volume (connectedComponentIn (complement (graph hm)) p) ∧
    volume (connectedComponentIn (complement (graph hm)) p) ≤ ENNReal.ofReal (4*(xScale N*yScale N)) := by
  rw [←chart_complement hm] at hp
  obtain ⟨a,ha,rfl⟩ := hp
  rw [←chart_complement hm,←(chart hm).image_connectedComponentIn ha]
  have hM : 4 ≤ 2*N := by omega
  have H : ((2*N:ℕ):ℝ)=width N := by unfold width; push_cast; rfl
  have Hd := raw_grid_data hn
  rw [←H] at Hd
  have hA : a ∈ rawComplement (1/2) (((2*N:ℕ):ℝ)+1/2) (2*N:ℕ) (fun p => rawGraph N p.1 p.2) := by simpa only [H,rawRegion] using ha
  have HH := cell_area_bounds Hd hM (fun t _ => (low_range t).2)
    (fun t _ => by rw [H]; unfold high; linarith [(low_range t).2]) hA (xScale_pos hm) (yScale_pos hm)
    (xOffset N) (yOffset N)
  have hchart : ⇑(chart hm)=reshape (width N) (xScale N) (yScale N) (xOffset N) (yOffset N) := funext (chart_eq hm)
  rw [hchart]
  simpa only [H,rawRegion] using HH

theorem actual_cell_count {N : ℕ} (hn : 2 ≤ N) (hm : 0<width N) :
    (regions (complement (graph hm))).ncard=1+N*(2*N+1) := by
  rw [←chart_complement hm,regions_ncard_image]
  have H : ((2*N:ℕ):ℝ)=width N := by unfold width; push_cast; rfl
  have Hd := raw_grid_data hn
  rw [←H] at Hd
  have h := raw_component_count hn Hd (fun x => (low_range x).2)
    (fun x => by rw [H]; unfold high; linarith [(low_range x).2]) (fun x => (low_range x).1)
  simpa only [H,rawRegion] using h

/-- The differentiability, range, one-turn, proper unique crossing and triple conditions. -/
def admissible {ι : Type*} (f : ι → ℝ → ℝ) : Prop :=
  (∀ i, Differentiable ℝ (f i)) ∧
  (∀ i x, x ∈ Icc 0 π → f i x ∈ Ioo (-1) 1) ∧
  (∀ i x y, x ∈ Ioo 0 π → y ∈ Ioo 0 π → IsLocalExtr (f i) x → IsLocalExtr (f i) y → x=y) ∧
  (∀ i j, i≠j → crosses f i j) ∧
  (∀ i j k, i≠j → j≠k → i≠k → ∀ x, ¬(f i x=f j x ∧ f j x=f k x))

/-- Every even number of curves at least four has an arrangement on the specified rectangle.
Every connected component of its open complement has area in [A,2048 A] for the same A>0. -/
theorem even_counterexamples (N : ℕ) (hn : 2 ≤ N) :
    ∃ f : Fin (2*N) → ℝ → ℝ, admissible f ∧ (regions (complement f)).ncard = 1+N*(2*N+1) ∧ ∃ A : ℝ, 0<A ∧
      ∀ p ∈ complement f, ENNReal.ofReal A ≤ volume (connectedComponentIn (complement f) p) ∧
        volume (connectedComponentIn (complement f) p) ≤ ENNReal.ofReal (2048*A) := by
  have hm : 0<width N := by
    have hh : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
    unfold width; positivity
  have hc : Fintype.card (Curve N)=2*N := by simp [Curve]
  let e := (Fintype.equivFinOfCardEq hc).symm
  let f := fun (i : Fin (2*N)) => graph hm (e i)
  have hpos : 0<xScale N*yScale N/512 := div_pos (mul_pos (xScale_pos hm) (yScale_pos hm)) (by norm_num)
  have heq : complement f=complement (graph hm) := by
    ext p; change (_ ∧ _ ∧ ∀ i, p.2≠graph hm (e i) p.1) ↔ (_ ∧ _ ∧ ∀ i, p.2≠graph hm i p.1)
    apply and_congr_right; intro _; apply and_congr_right; intro _; constructor
    · intro h i; obtain ⟨j,rfl⟩ := e.surjective i; exact h j
    · intro h j; exact h (e j)
  refine ⟨f,⟨fun _ => graph_diff hm _,fun _ _ hx => graph_range hm _ hx,?_,
    fun i j hij => graph_crosses hm _ _ (e.injective.ne hij),
    fun i j k hab hbc hac => graph_no_triple hm (e.injective.ne hab) (e.injective.ne hbc) (e.injective.ne hac)⟩,
    by rw [heq]; exact actual_cell_count hn hm,
    xScale N*yScale N/512,hpos,?_⟩
  · intro i x y hx hy h₁ h₂
    exact (only_one_turn hm (e i) hx h₁).trans (only_one_turn hm (e i) hy h₂).symm
  · rw [heq]; intro p hp
    simpa only [show 2048*(xScale N*yScale N/512)=4*(xScale N*yScale N) by ring] using actual_cell_bounds hn hm hp

/-- No threshold on the number of curves can force the source's ratio to exceed 2048. -/
theorem arbitrarily_many_counterexamples (threshold : ℕ) :
    ∃ m ≥ threshold, ∃ f : Fin m → ℝ → ℝ, admissible f ∧ (regions (complement f)).ncard = 1+m*(m+1)/2 ∧ ∃ A : ℝ, 0<A ∧
      ∀ p ∈ complement f, ENNReal.ofReal A ≤ volume (connectedComponentIn (complement f) p) ∧
        volume (connectedComponentIn (complement f) p) ≤ ENNReal.ofReal (2048*A) :=
  by
    let N := threshold+2
    refine ⟨2*N,by dsimp [N]; omega,?_⟩
    have heq : (2*N)*(2*N+1)/2=N*(2*N+1) := by
      rw [show (2*N)*(2*N+1)=N*(2*N+1)*2 by ring]; omega
    rw [heq]; exact even_counterexamples N (by dsimp [N]; omega)

end Slicing

end
end

/-! ## BoundaryArea -/
section

/-! Counting boundary points in the closure of a cell leaves its ordinary area unchanged. -/
noncomputable section
namespace Slicing
open Set Real MeasureTheory Filter

private def graphSet (f : ℝ → ℝ) : Set (ℝ×ℝ) := {p | p.2=f p.1}
private theorem graphSet_null {f : ℝ → ℝ} (hf : Continuous f) : volume (graphSet f)=0 := by
  have hm : MeasurableSet (graphSet f) := (isClosed_eq continuous_snd (hf.comp continuous_fst)).measurableSet
  rw [Measure.volume_eq_prod,Measure.prod_apply hm]
  have he (x : ℝ) : (fun y => (x,y)) ⁻¹' graphSet f={f x} := by ext y; rfl
  simp [he]

private theorem vertical_null (x : ℝ) : volume ({x} ×ˢ (univ : Set ℝ))=0 := by
  rw [Measure.volume_eq_prod,Measure.prod_prod]; simp

private theorem component_closed_within {X : Type*} [TopologicalSpace X] {U : Set X}
    {p z : X} (hp : p ∈ U) (hz : z ∈ U) (h : z ∈ closure (connectedComponentIn U p)) :
    z ∈ connectedComponentIn U p := by
  rw [connectedComponentIn_eq_image hp] at h ⊢
  have hh : (⟨z,hz⟩ : U) ∈ closure (connectedComponent (⟨p,hp⟩:U)) := closure_subtype.mpr h
  rw [isClosed_connectedComponent.closure_eq] at hh
  exact ⟨⟨z,hz⟩,hh,rfl⟩

theorem closed_cell_area {ι : Type*} [Countable ι] {f : ι → ℝ → ℝ}
    (hf : ∀ i, Continuous (f i)) {p : ℝ×ℝ} (hp : p ∈ complement f) :
    volume (closure (connectedComponentIn (complement f) p)) =
    volume (connectedComponentIn (complement f) p) := by
  let C := connectedComponentIn (complement f) p
  let bad := (({0} ×ˢ (univ : Set ℝ)) ∪ ({π} ×ˢ (univ : Set ℝ))) ∪
    ((graphSet (fun _ => -1)) ∪ (graphSet (fun _ => 1))) ∪ (⋃ i, graphSet (f i))
  have hbad : volume bad=0 := by
    exact measure_union_null (measure_union_null (measure_union_null (vertical_null _) (vertical_null _))
      (measure_union_null (graphSet_null continuous_const) (graphSet_null continuous_const)))
      (measure_iUnion_null fun i => graphSet_null (hf i))
  have hbox : closure C ⊆ Icc (0:ℝ) π ×ˢ Icc (-1:ℝ) 1 := by
    apply closure_minimal _ (isClosed_Icc.prod isClosed_Icc)
    intro z hz
    have h := connectedComponentIn_subset _ _ hz
    exact ⟨⟨h.1.1.le,h.1.2.le⟩,⟨h.2.1.1.le,h.2.1.2.le⟩⟩
  have hae : ∀ᵐ z ∂volume, z ∉ bad := ae_iff.mpr (by simpa using hbad)
  apply measure_congr
  filter_upwards [hae] with z hz
  apply propext
  change z ∈ closure C ↔ z ∈ C
  constructor
  · intro hh
    have B := hbox hh
    apply component_closed_within hp _ hh
    change z.1 ∈ Ioo 0 π ∧ z.2 ∈ Ioo (-1) 1 ∧ ∀ i, z.2≠f i z.1
    have hz' : z.1≠0 ∧ z.1≠π ∧ z.2≠ -1 ∧ z.2≠1 ∧ ∀ i, z.2≠f i z.1 := by
      simpa [bad,graphSet,not_or,and_assoc] using hz
    exact ⟨⟨lt_of_le_of_ne B.1.1 hz'.1.symm,lt_of_le_of_ne B.1.2 hz'.2.1⟩,
      ⟨lt_of_le_of_ne B.2.1 hz'.2.2.1.symm,lt_of_le_of_ne B.2.2 hz'.2.2.2.1⟩,hz'.2.2.2.2⟩
  · intro hz'; exact subset_closure hz'

/-- A source-level formulation directly comparing ordinary areas of two closed pieces. -/
theorem bounded_closed_piece_ratios (N : ℕ) (hn : 2 ≤ N) :
    ∃ f : Fin (2*N) → ℝ → ℝ, admissible f ∧ (regions (complement f)).ncard=1+N*(2*N+1) ∧
      ∀ p ∈ complement f, ∀ q ∈ complement f,
        volume.real (closure (connectedComponentIn (complement f) p)) /
          volume.real (closure (connectedComponentIn (complement f) q)) ≤ 2048 := by
  obtain ⟨f,hf,hc,A,hA,h⟩ := even_counterexamples N hn
  refine ⟨f,hf,hc,?_⟩
  intro p hp q hq
  have hcont := fun j => (hf.1 j).continuous
  simp only [measureReal_def,closed_cell_area hcont hp,closed_cell_area hcont hq]
  have h₁ := ENNReal.toReal_mono ENNReal.ofReal_ne_top (h p hp).2
  have fin : volume (connectedComponentIn (complement f) q) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h q hq).2
  have h₂ := ENNReal.toReal_mono fin (h q hq).1
  rw [ENNReal.toReal_ofReal hA.le] at h₂
  rw [ENNReal.toReal_ofReal (mul_nonneg (by norm_num) hA.le)] at h₁
  exact (div_le_iff₀ (hA.trans_le h₂)).2 (by linarith)

end Slicing

end
end

theorem OMA.disproof : ¬ (type_of% @OMA.S_ismailescu_rectangle_crossing_graph_area_ratio.main) := by
  intro H
  obtain ⟨M, hM⟩ := H 2048
  obtain ⟨f, ⟨deriv, inside, extrema, crossings, triples⟩, _, hbound⟩ :=
    Slicing.bounded_closed_piece_ratios (M+2) (by omega)
  obtain ⟨p, hp, q, hq, hhigh⟩ := hM (2*(M+2)) (by omega) (by omega) f
    ⟨fun i => (deriv i).differentiableOn, inside, extrema, crossings,
      fun i j k hij hjk hik x _ => triples i j k hij hjk hik x⟩
  exact hhigh.not_ge (hbound p hp q hq)
