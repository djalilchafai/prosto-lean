import ProSto.Conditioning.SourceConditionalUniqueness

/-!
# Full source construction and uniqueness of conditional expectation

Source: `ch-conditionnement.tex:espcon`, statement lines 133–167 and
construction lines 296–386. B is arbitrary below the ambient sigma-algebra.
The actual candidates come from Hilbert projection of bounded truncations,
MCT for positive extended X, and the signed-parts difference for integrable
real X. AE uniqueness is the source weak-equality proof on B. No general
Mathlib condExp/condLExp existence or RN theorem is invoked.
-/

open MeasureTheory Filter
open scoped ENNReal Topology

namespace ProSto.Conditioning

/-- Source positive branch, with arbitrary extended nonintegrable X,
expectation conservation and uniqueness up to AE equality. -/
theorem conditionalExpectation_source_positive
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X : Ω → ℝ≥0∞) (hX : Measurable[mΩ] X) :
    ∃ Y : Ω → ℝ≥0∞, Measurable[B] Y ∧
      (∀ A : Set Ω, MeasurableSet[B] A → ∫⁻ ω in A, Y ω ∂μ = ∫⁻ ω in A, X ω ∂μ) ∧
      (∫⁻ ω, Y ω ∂μ) = ∫⁻ ω, X ω ∂μ ∧
      (∀ Z : Ω → ℝ≥0∞, Measurable[B] Z →
        (∀ A : Set Ω, MeasurableSet[B] A → ∫⁻ ω in A, Z ω ∂μ = ∫⁻ ω in A, X ω ∂μ) →
        Z =ᵐ[μ] Y) := by
  let Y := sourcePositiveConditionalCandidate μ B hB X hX
  have hYMeas := sourcePositiveCandidate_measurable μ B hB X hX
  have hYTest := sourcePositiveCandidate_setLIntegral_eq μ B hB X hX
  refine ⟨Y, hYMeas, hYTest, ?_, ?_⟩
  · simpa using hYTest Set.univ MeasurableSet.univ
  · intro Z hZ hZTest
    exact sourcePositiveConditional_unique μ B hB X Z Y hZ hYMeas hZTest hYTest

/-- Source integrable-real branch, with signed-parts construction,
expectation conservation and uniqueness up to AE equality. -/
theorem conditionalExpectation_source_integrable
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X : Ω → ℝ) (hX : Integrable X μ) :
    ∃ Y : Ω → ℝ, Measurable[B] Y ∧ Integrable Y μ ∧
      (∀ A : Set Ω, MeasurableSet[B] A → ∫ ω in A, Y ω ∂μ = ∫ ω in A, X ω ∂μ) ∧
      (∫ ω, Y ω ∂μ) = ∫ ω, X ω ∂μ ∧
      (∀ Z : Ω → ℝ, Measurable[B] Z → Integrable Z μ →
        (∀ A : Set Ω, MeasurableSet[B] A → ∫ ω in A, Z ω ∂μ = ∫ ω in A, X ω ∂μ) →
        Z =ᵐ[μ] Y) := by
  let Y := sourceSignedConditionalCandidate μ B hB X hX
  obtain ⟨hYMeas, hYInt, hYTest⟩ := sourceSignedCandidate_properties μ B hB X hX
  refine ⟨Y, hYMeas, hYInt, hYTest, ?_, ?_⟩
  · simpa using hYTest Set.univ MeasurableSet.univ
  · intro Z hZ hZInt hZTest
    exact sourceSignedConditional_unique μ B hB X Z Y hZ hYMeas hZInt hYInt hZTest hYTest

/-- The explicit signed construction agrees with the original Hilbert
projection on L², by source AE uniqueness. This is a bridge between the
source's stages, not a substitute definition of either candidate. -/
theorem sourceSignedCandidate_ae_eq_L2Projection
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X : Ω → ℝ) (hX : MemLp X 2 μ) :
    sourceSignedConditionalCandidate μ B hB X
      (memLp_one_iff_integrable.mp (hX.mono_exponent one_le_two)) =ᵐ[μ]
      sourceL2ConditionalProjection μ B hB X hX := by
  obtain ⟨hSMeas, hSInt, hSTest⟩ := sourceSignedCandidate_properties μ B hB X
    (memLp_one_iff_integrable.mp (hX.mono_exponent one_le_two))
  have hPMeas := (sourceL2Projection_stronglyMeasurable μ B hB X hX).measurable
  have hPInt := (sourceL2Projection_memLp_and_integrable μ B hB X hX).2
  exact sourceSignedConditional_unique μ B hB X _ _ hSMeas hPMeas hSInt hPInt hSTest
    (sourceL2Projection_setIntegral_eq μ B hB X hX)

/-- Full original `espcon` existence/AE-uniqueness theorem, simultaneously
for all positive extended and integrable real inputs under an arbitrary
sub-sigma-algebra. All candidates are constructed by the source stages. -/
theorem source_espcon
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) :
    (∀ X : Ω → ℝ≥0∞, Measurable[mΩ] X →
      ∃ Y : Ω → ℝ≥0∞, Measurable[B] Y ∧
        (∀ A : Set Ω, MeasurableSet[B] A → ∫⁻ ω in A, Y ω ∂μ = ∫⁻ ω in A, X ω ∂μ) ∧
        (∀ Z : Ω → ℝ≥0∞, Measurable[B] Z →
          (∀ A : Set Ω, MeasurableSet[B] A → ∫⁻ ω in A, Z ω ∂μ = ∫⁻ ω in A, X ω ∂μ) → Z =ᵐ[μ] Y)) ∧
    (∀ X : Ω → ℝ, Integrable X μ →
      ∃ Y : Ω → ℝ, Measurable[B] Y ∧ Integrable Y μ ∧
        (∀ A : Set Ω, MeasurableSet[B] A → ∫ ω in A, Y ω ∂μ = ∫ ω in A, X ω ∂μ) ∧
        (∀ Z : Ω → ℝ, Measurable[B] Z → Integrable Z μ →
          (∀ A : Set Ω, MeasurableSet[B] A → ∫ ω in A, Z ω ∂μ = ∫ ω in A, X ω ∂μ) → Z =ᵐ[μ] Y)) := by
  constructor
  · intro X hX
    obtain ⟨Y, hMeas, hTest, _hExpectation, hUnique⟩ := conditionalExpectation_source_positive μ B hB X hX
    exact ⟨Y, hMeas, hTest, hUnique⟩
  · intro X hX
    obtain ⟨Y, hMeas, hInt, hTest, _hExpectation, hUnique⟩ := conditionalExpectation_source_integrable μ B hB X hX
    exact ⟨Y, hMeas, hInt, hTest, hUnique⟩

/-- The source normalization clause for positive B-measurable inputs. -/
theorem sourcePositiveCandidate_ae_eq_self
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X : Ω → ℝ≥0∞) (hX : Measurable[B] X) :
    sourcePositiveConditionalCandidate μ B hB X (hX.mono hB le_rfl) =ᵐ[μ] X := by
  exact sourcePositiveConditional_unique μ B hB X _ X
    (sourcePositiveCandidate_measurable μ B hB X (hX.mono hB le_rfl)) hX
    (sourcePositiveCandidate_setLIntegral_eq μ B hB X (hX.mono hB le_rfl)) (fun _ _ => rfl)

/-- The source normalization clause for integrable B-measurable inputs. -/
theorem sourceSignedCandidate_ae_eq_self
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X : Ω → ℝ)
    (hX : Integrable X μ) (hMeas : Measurable[B] X) :
    sourceSignedConditionalCandidate μ B hB X hX =ᵐ[μ] X := by
  obtain ⟨hYMeas, hYInt, hTest⟩ := sourceSignedCandidate_properties μ B hB X hX
  exact sourceSignedConditional_unique μ B hB X _ X hYMeas hMeas hYInt hX hTest (fun _ _ => rfl)

end ProSto.Conditioning
