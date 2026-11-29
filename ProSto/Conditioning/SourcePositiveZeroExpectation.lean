import Mathlib

/-! Exact source assertion from `ch-conditionnement.tex:claim-106-34`:
a positive extended-valued random variable with zero expectation vanishes
almost surely. The result below is stated for any measure, hence also for the
source probability-space setting. -/

open MeasureTheory
open scoped ENNReal

namespace ProSto.Conditioning

/-- A measurable positive extended-valued random variable with zero
expectation is zero almost everywhere. -/
theorem source_positive_zero_expectation_ae
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Ω → ℝ≥0∞) (hX : Measurable X)
    (hmean : ∫⁻ ω, X ω ∂μ = 0) : X =ᵐ[μ] 0 := by
  exact (lintegral_eq_zero_iff hX).mp hmean

end ProSto.Conditioning
