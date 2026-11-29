import ProSto.Conditioning.SourceConditionalEnlargementAEVersions
import ProSto.Conditioning.SourceConditionalEnlargementPositive
import ProSto.Conditioning.SourceConditionalEnlargementPositiveRectangleTests
import ProSto.Conditioning.SourceConditionalEnlargementConditionalIndependence
import ProSto.Conditioning.SourceConditionalEnlargementNullSigma

/-! Full source enlargement603–622: original signed and positive candidates,
actual conditional-independence footnote, raw null-event sigma identity and
its unconditional independence. Conditional independence means the actual
conditional-event factorization, pair by pair AE, without a regular kernel
or a single event uniform over an uncountable event family. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
noncomputable section
namespace ProSto.Conditioning

 theorem sourceSignedCandidate_enlargement_full_source
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B C : MeasurableSpace Ω) (hB : B ≤ mΩ) (hC : C ≤ mΩ)
    (X : Ω → ℝ) (hX : Integrable X P)
    (hIndep : Indep C (MeasurableSpace.comap X inferInstance ⊔ B) P) :
    letI : MeasurableSpace Ω := mΩ
    (sourceSignedConditionalCandidate P (B ⊔ C) (sup_le hB hC) X hX =ᵐ[P]
      sourceSignedConditionalCandidate P B hB X hX) ∧
      SourceConditionalIndependentOfSigma (mΩ:=mΩ) P B hB C hC X hX.aemeasurable := by
  letI : MeasurableSpace Ω := mΩ
  exact ⟨sourceSignedCandidate_enlargement P B C hB hC X hX hIndep,
    sourceConditionalIndependentOfSigma_of_indep_join P B C hB hC X hX.aemeasurable hIndep⟩

 theorem sourcePositiveCandidate_enlargement_full_source
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B C : MeasurableSpace Ω) (hB : B ≤ mΩ) (hC : C ≤ mΩ)
    (X : Ω → ℝ≥0∞) (hX : Measurable[mΩ] X)
    (hIndep : Indep C (MeasurableSpace.comap X inferInstance ⊔ B) P) :
    letI : MeasurableSpace Ω := mΩ
    (sourcePositiveConditionalCandidate P (B ⊔ C) (sup_le hB hC) X hX =ᵐ[P]
      sourcePositiveConditionalCandidate P B hB X hX) ∧
      SourceConditionalIndependentOfSigma (mΩ:=mΩ) P B hB C hC X hX.aemeasurable := by
  letI : MeasurableSpace Ω := mΩ
  exact ⟨sourcePositiveCandidate_enlargement P B C hB hC X hX hIndep,
    sourceConditionalIndependentOfSigma_of_indep_join P B C hB hC X hX.aemeasurable hIndep⟩

 theorem sourceSignedCandidate_null_enlargement
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X : Ω → ℝ) (hX : Integrable X P) :
    letI : MeasurableSpace Ω := mΩ
    sourceSignedConditionalCandidate P (B ⊔ sourceNullGeneratedSigma (mΩ:=mΩ) P)
      (sup_le hB (sourceNullGeneratedSigma_le P)) X hX =ᵐ[P]
        sourceSignedConditionalCandidate P B hB X hX := by
  letI : MeasurableSpace Ω := mΩ
  exact sourceSignedCandidate_enlargement P B _ hB (sourceNullGeneratedSigma_le P) X hX
    (sourceNullGeneratedSigma_independent P _)

 theorem sourcePositiveCandidate_null_enlargement
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X : Ω → ℝ≥0∞) (hX : Measurable[mΩ] X) :
    letI : MeasurableSpace Ω := mΩ
    sourcePositiveConditionalCandidate P (B ⊔ sourceNullGeneratedSigma (mΩ:=mΩ) P)
      (sup_le hB (sourceNullGeneratedSigma_le P)) X hX =ᵐ[P]
        sourcePositiveConditionalCandidate P B hB X hX := by
  letI : MeasurableSpace Ω := mΩ
  exact sourcePositiveCandidate_enlargement P B _ hB (sourceNullGeneratedSigma_le P) X hX
    (sourceNullGeneratedSigma_independent P _)

 theorem sourceConditionalIndependentOfNullSigma
    {Ω E : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : MeasurableSpace Ω) (hB : B ≤ mΩ)
    (X : Ω → E) (hX : AEMeasurable[mΩ] X P) :
    letI : MeasurableSpace Ω := mΩ
    SourceConditionalIndependentOfSigma (mΩ:=mΩ) P B hB (sourceNullGeneratedSigma (mΩ:=mΩ) P)
      (sourceNullGeneratedSigma_le P) X hX := by
  letI : MeasurableSpace Ω := mΩ
  exact sourceConditionalIndependentOfSigma_of_indep_join P B _ hB (sourceNullGeneratedSigma_le P)
    X hX (sourceNullGeneratedSigma_independent P _)

end ProSto.Conditioning
