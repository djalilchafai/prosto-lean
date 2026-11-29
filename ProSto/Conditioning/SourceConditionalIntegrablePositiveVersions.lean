import ProSto.Conditioning.SourcePositiveConditionalBasicProperties
import ProSto.Conditioning.SourceSignedConditionalBasicProperties
import Mathlib.MeasureTheory.Function.ConditionalExpectation.LebesgueBochner

/-! Actual measurable nonnegative versions of integrable real inputs for
source DCT. Original variables need only L1/AE measurability; no completeness
or raw-measurable representative premise is imposed. All identifications
below are derived from the actual source constructions and event uniqueness. -/
open MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace ProSto.Conditioning

def sourceIntegrableOfReal {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    (f : Ω → ℝ) (hf : Integrable f μ) : Ω → ℝ≥0∞ :=
  fun ω => ENNReal.ofReal (hf.aestronglyMeasurable.mk f ω)

theorem sourceIntegrableOfReal_measurable
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) (f : Ω → ℝ) (hf : Integrable f μ) :
    Measurable (sourceIntegrableOfReal (mΩ := mΩ) μ f hf) :=
  ENNReal.measurable_ofReal.comp hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable

theorem sourceIntegrableOfReal_ae_eq
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) (f : Ω → ℝ) (hf : Integrable f μ) :
    sourceIntegrableOfReal (mΩ := mΩ) μ f hf =ᵐ[μ] fun ω => ENNReal.ofReal (f ω) := by
  filter_upwards [hf.aestronglyMeasurable.ae_eq_mk] with ω hω
  exact congrArg ENNReal.ofReal hω.symm

theorem sourcePositiveOfIntegrable_ae_eq_ofReal_signed
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (f : Ω → ℝ) (hf : Integrable f μ)
    (hp : 0 ≤ᵐ[μ] f) :
    sourcePositiveConditionalCandidate μ B hB (sourceIntegrableOfReal (mΩ := mΩ) μ f hf)
      (sourceIntegrableOfReal_measurable (mΩ := mΩ) μ f hf) =ᵐ[μ]
      fun ω => ENNReal.ofReal (sourceSignedConditionalCandidate μ B hB f hf ω) := by
  calc
    _ =ᵐ[μ] μ⁻[sourceIntegrableOfReal (mΩ := mΩ) μ f hf | B] :=
      sourcePositiveCandidate_ae_eq_condLExp μ B hB _ _
    _ =ᵐ[μ] μ⁻[(fun ω => ENNReal.ofReal (f ω)) | B] :=
      condLExp_congr_ae (sourceIntegrableOfReal_ae_eq (mΩ := mΩ) μ f hf)
    _ =ᵐ[μ] fun ω => ENNReal.ofReal (μ[f | B] ω) := condLExp_ofReal B hf hp
    _ =ᵐ[μ] _ := (sourceSignedCandidate_ae_eq_condExp μ B hB f hf).mono
      (fun ω h => congrArg ENNReal.ofReal h.symm)

theorem sourcePositiveOfIntegrable_toReal_ae_eq_signed
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (f : Ω → ℝ) (hf : Integrable f μ)
    (hp : 0 ≤ᵐ[μ] f) :
    (fun ω => (sourcePositiveConditionalCandidate μ B hB (sourceIntegrableOfReal (mΩ := mΩ) μ f hf)
      (sourceIntegrableOfReal_measurable (mΩ := mΩ) μ f hf) ω).toReal) =ᵐ[μ]
      sourceSignedConditionalCandidate μ B hB f hf := by
  filter_upwards [sourcePositiveOfIntegrable_ae_eq_ofReal_signed (mΩ := mΩ) μ B hB f hf hp,
    sourceSignedCandidate_nonneg μ B hB f hf hp] with ω he hn
  rw [he,ENNReal.toReal_ofReal hn]

end ProSto.Conditioning
