import ProSto.Conditioning.SourceSignedConditionalConstruction
import ProSto.Conditioning.WeakEqualityPositive
import ProSto.Conditioning.WeakEqualityIntegrable

/-!
# Source AE uniqueness for an arbitrary sub-sigma-algebra

Source: `ch-conditionnement.tex:espcon`, lines 133–167, using
`egalitefaible` lines 111–127. Apply the source sign-event/truncated-sign-event
weak-equality proofs on (Ω,B,μ.trim), then transfer their AE equality to the
ambient measure. No completeness or discrete structure of B is assumed.
-/

open MeasureTheory Filter
open scoped ENNReal

namespace ProSto.Conditioning

/-- Positive extended candidates satisfying the same B-event tests agree
AE, including potentially nonintegrable/infinite candidates. -/
theorem sourcePositiveConditional_unique
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ)
    (X Y Z : Ω → ℝ≥0∞) (hY : Measurable[B] Y) (hZ : Measurable[B] Z)
    (hYTest : ∀ A : Set Ω, MeasurableSet[B] A → ∫⁻ ω in A, Y ω ∂μ = ∫⁻ ω in A, X ω ∂μ)
    (hZTest : ∀ A : Set Ω, MeasurableSet[B] A → ∫⁻ ω in A, Z ω ∂μ = ∫⁻ ω in A, X ω ∂μ) :
    Y =ᵐ[μ] Z := by
  have hProb : @IsProbabilityMeasure Ω B (μ.trim hB) := ⟨by
    rw [trim_measurableSet_eq hB MeasurableSet.univ, measure_univ]⟩
  apply ae_eq_of_ae_eq_trim (hm := hB)
  apply @positive_weak_integral_equality_implies_ae_equality Ω B (μ.trim hB) hProb Y Z hY hZ
  intro A hA
  rw [setLIntegral_trim hB hY hA, setLIntegral_trim hB hZ hA]
  exact (hYTest A hA).trans (hZTest A hA).symm

/-- Integrable real candidates satisfying the same B-event tests agree AE
by the source real sign-event proof on the trimmed subtribu. -/
theorem sourceSignedConditional_unique
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ)
    (X Y Z : Ω → ℝ) (hY : Measurable[B] Y) (hZ : Measurable[B] Z)
    (hYInt : Integrable Y μ) (hZInt : Integrable Z μ)
    (hYTest : ∀ A : Set Ω, MeasurableSet[B] A → ∫ ω in A, Y ω ∂μ = ∫ ω in A, X ω ∂μ)
    (hZTest : ∀ A : Set Ω, MeasurableSet[B] A → ∫ ω in A, Z ω ∂μ = ∫ ω in A, X ω ∂μ) :
    Y =ᵐ[μ] Z := by
  have hProb : @IsProbabilityMeasure Ω B (μ.trim hB) := ⟨by
    rw [trim_measurableSet_eq hB MeasurableSet.univ, measure_univ]⟩
  apply ae_eq_of_ae_eq_trim (hm := hB)
  apply @weak_integral_equality_implies_ae_equality Ω B (μ.trim hB) hProb
    Y Z hY hZ (hYInt.trim hB hY.stronglyMeasurable) (hZInt.trim hB hZ.stronglyMeasurable)
  intro A hA
  rw [← setIntegral_trim hB hY.stronglyMeasurable hA,
    ← setIntegral_trim hB hZ.stronglyMeasurable hA]
  exact (hYTest A hA).trans (hZTest A hA).symm

end ProSto.Conditioning
