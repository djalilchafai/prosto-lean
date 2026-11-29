import ProSto.Conditioning.SourceConditionalExpectationGivenVariable
import Mathlib.MeasureTheory.Function.FactorsThrough

/-! Source occurrence `ch-conditionnement.tex:claim-669-131`, lines 669–712.

The source's Doob factorization is formalized for real-valued observations,
with the positive extended and signed integrable conditional expectations on
their source domains. -/

namespace ProSto.Conditioning
open MeasureTheory
open scoped ENNReal

/-- A measurable function with respect to the raw sigma algebra of an
observation into a standard Borel space factors measurably through that
observation. -/
theorem source_measurable_doob_factorization
    {Ω E Z : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
    (Y : Ω → E) (g : Ω → Z)
    (hg : Measurable[MeasurableSpace.comap Y inferInstance] g) :
    ∃ h : E → Z, Measurable h ∧ g = h ∘ Y :=
  hg.exists_eq_measurable_comp

/-- Doob factorization for positive extended conditional expectation given a
real-valued observation. -/
theorem source_positiveConditionalGivenVariable_doob_factorization
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ≥0∞) (hX : Measurable[mΩ] X)
    (Y : Ω → ℝ) (hY : Measurable Y) :
    ∃ h : ℝ → ℝ≥0∞, Measurable h ∧
      sourcePositiveConditionalGivenVariable P X hX Y hY = h ∘ Y := by
  let B : MeasurableSpace Ω := MeasurableSpace.comap Y inferInstance
  have hB : B ≤ mΩ := hY.comap_le
  have hg : Measurable[B]
      (sourcePositiveConditionalCandidate P B hB X hX) :=
    sourcePositiveCandidate_measurable P B hB X hX
  have hfactor := source_measurable_doob_factorization Y
    (sourcePositiveConditionalCandidate P B hB X hX) hg
  simpa [sourcePositiveConditionalGivenVariable, B] using hfactor

/-- Doob factorization for signed integrable conditional expectation given a
real-valued observation. -/
theorem source_signedConditionalGivenVariable_doob_factorization
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ) (hX : Integrable X P)
    (Y : Ω → ℝ) (hY : Measurable Y) :
    ∃ h : ℝ → ℝ, Measurable h ∧
      sourceSignedConditionalGivenVariable P X hX Y hY = h ∘ Y := by
  let B : MeasurableSpace Ω := MeasurableSpace.comap Y inferInstance
  have hB : B ≤ mΩ := hY.comap_le
  have hg : Measurable[B]
      (sourceSignedConditionalCandidate P B hB X hX) :=
    (sourceSignedCandidate_properties P B hB X hX).1
  have hfactor := source_measurable_doob_factorization Y
    (sourceSignedConditionalCandidate P B hB X hX) hg
  simpa [sourceSignedConditionalGivenVariable, B] using hfactor

end ProSto.Conditioning
