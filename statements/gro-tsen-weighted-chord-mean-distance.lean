import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic

/-! Gro-Tsen asks whether increasing the chord penalty can increase expected point separation in a convex planar body.
Formalization by Hrishikesh Huilgolkar with AI assistance. -/

namespace OMA.S_gro_tsen_weighted_chord_mean_distance
open Set MeasureTheory
open scoped ENNReal

noncomputable def line (p q : ℂ) (t : ℝ) := p+(t:ℂ)*((q-p)/(‖q-p‖:ℂ))

def measuresChords (K : Set ℂ) (L : ℂ → ℂ → ℝ) : Prop :=
  ∀ p ∈ K, ∀ q ∈ K, p ≠ q → ∃ a b : ℝ,
    L p q=b-a ∧ ∀ t : ℝ, line p q t ∈ K ↔ t ∈ Icc a b

noncomputable def areaLaw (K : Set ℂ) : Measure ℂ :=
  (volume K)⁻¹ • volume.restrict K

noncomputable def tilted (K : Set ℂ) (L : ℂ → ℂ → ℝ) (c : ℝ) : Measure (ℂ × ℂ) :=
  let μ := (areaLaw K).prod (areaLaw K)
  let w := fun z : ℂ × ℂ => ENNReal.ofReal (Real.exp (-c*(L z.1 z.2-‖z.2-z.1‖)))
  (∫⁻ z, w z ∂μ)⁻¹ • μ.withDensity w

theorem main :
    ∀ K : Set ℂ, IsCompact K → Convex ℝ K → (interior K).Nonempty →
      ∀ L : ℂ → ℂ → ℝ, Measurable (fun z : ℂ × ℂ => L z.1 z.2) → measuresChords K L →
      AntitoneOn (fun c => ∫ z : ℂ × ℂ, dist z.1 z.2 ∂tilted K L c) (Ici 0) := by
  sorry

end OMA.S_gro_tsen_weighted_chord_mean_distance
