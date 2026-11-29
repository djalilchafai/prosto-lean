import ProSto.Conditioning.SourceConditionalUniqueness
import Mathlib.MeasureTheory.Function.ConditionalLExpectation

/-! Identification for properties ch-conditionnement.tex423ff. The actual
Hilbert/truncation/signed candidates satisfy the defining event tests; source
weak uniqueness identifies their versions with the library CE operators. This
is a derived interface, not a target conditional-expectation premise. -/
open MeasureTheory Filter
open scoped ENNReal
namespace ProSto.Conditioning

theorem sourcePositiveCandidate_ae_eq_condLExp
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X : Ω → ℝ≥0∞) (hX : Measurable[mΩ] X) :
    sourcePositiveConditionalCandidate μ B hB X hX =ᵐ[μ] μ⁻[X | B] := by
  exact sourcePositiveConditional_unique μ B hB X _ _
    (sourcePositiveCandidate_measurable μ B hB X hX) (measurable_condLExp _ _ _)
    (sourcePositiveCandidate_setLIntegral_eq μ B hB X hX)
    (fun A hA => setLIntegral_condLExp hB μ X hA)

theorem sourceSignedCandidate_ae_eq_condExp
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X : Ω → ℝ) (hX : Integrable X μ) :
    sourceSignedConditionalCandidate μ B hB X hX =ᵐ[μ] μ[X | B] := by
  obtain ⟨hm, hi, ht⟩ := sourceSignedCandidate_properties μ B hB X hX
  exact sourceSignedConditional_unique μ B hB X _ _ hm
    stronglyMeasurable_condExp.measurable hi integrable_condExp ht
    (fun A hA => setIntegral_condExp hB hX hA)

end ProSto.Conditioning
