import ProSto.Conditioning.SourceConditionalUniqueness
import Mathlib.MeasureTheory.Function.ConditionalLExpectation
import Mathlib.MeasureTheory.Function.ConditionalExpectation.RadonNikodym

/-! Source occurrence `ch-conditionnement.tex:claim-1187-178`, lines
1195–1204. On the conditioning σ-algebra, Mathlib's positive conditional
expectation is the Radon–Nikodym derivative of the trimmed weighted measure
with respect to the trimmed base measure. -/

open MeasureTheory
open scoped ENNReal

namespace ProSto.Conditioning

/-- The positive RN construction of conditional expectation: the conditional
expectation is measurable, integrable when X is integrable, has the defining
integral on every conditioning event, is unique almost surely, and is exactly
the RN derivative of the trimmed weighted measure when X is not already
measurable in the conditioning σ-algebra. -/
theorem source_conditionalExpectation_rnDerivative
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ)
    (X : Ω → ℝ≥0∞) (_hX : Measurable[mΩ] X)
    (hInt : ∫⁻ ω, X ω ∂P < ∞) :
    Measurable[B] (P⁻[X|B]) ∧
    (∫⁻ ω, P⁻[X|B] ω ∂P) < ∞ ∧
    (∀ A : Set Ω, MeasurableSet[B] A →
      ∫⁻ ω in A, P⁻[X|B] ω ∂P = ∫⁻ ω in A, X ω ∂P) ∧
    (∀ Z : Ω → ℝ≥0∞, Measurable[B] Z →
      (∀ A : Set Ω, MeasurableSet[B] A →
        ∫⁻ ω in A, Z ω ∂P = ∫⁻ ω in A, X ω ∂P) →
      Z =ᵐ[P] P⁻[X|B]) ∧
    (¬ Measurable[B] X →
      P⁻[X|B] = ((P.withDensity X).trim hB).rnDeriv (P.trim hB)) := by
  letI : IsProbabilityMeasure (P.trim hB) := ⟨by
    rw [trim_measurableSet_eq hB MeasurableSet.univ, measure_univ]⟩
  letI : SigmaFinite (P.trim hB) := inferInstance
  have hMeas : Measurable[B] (P⁻[X|B]) := measurable_condLExp B P X
  have hTotal : ∫⁻ ω, P⁻[X|B] ω ∂P = ∫⁻ ω, X ω ∂P :=
    lintegral_condLExp hB P X
  have hTests : ∀ A : Set Ω, MeasurableSet[B] A →
      ∫⁻ ω in A, P⁻[X|B] ω ∂P = ∫⁻ ω in A, X ω ∂P := by
    intro A hA
    exact setLIntegral_condLExp hB P X (s := A) hA
  refine ⟨hMeas, ?_, hTests, ?_, ?_⟩
  · rw [hTotal]
    exact hInt
  · intro Z hZ hZTests
    exact (sourcePositiveConditional_unique P B hB X (P⁻[X|B]) Z hMeas hZ
      hTests hZTests).symm
  · intro hNotMeas
    exact condLExp_of_not_sub_sigma_measurable hB P hNotMeas

end ProSto.Conditioning
