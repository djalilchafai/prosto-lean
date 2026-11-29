import ProSto.Conditioning.SourceConditionalUniqueness
import ProSto.Conditioning.DiscreteConditionalGeneratedSourceTheorem
import ProSto.Conditioning.DiscretePositiveConditionalGeneratedSourceTheorem
import ProSto.Conditioning.ConditionalExpectationSourceTheorem
import ProSto.Conditioning.SourceL2ConditionalProjection

/-! Source occurrence `ch-conditionnement.tex:claim-163-54`, lines 163–167:
weak event tests give AE uniqueness; the adjacent existence roadmap proceeds
through the discrete case, the L² orthogonal projection, and the general case.
The first theorem formalizes uniqueness; the second packages the corresponding
source construction endpoints. -/

open MeasureTheory
open scoped ENNReal
namespace ProSto.Conditioning

/-- Any two source conditional expectations with the same weak event tests are
almost surely equal, in both source value domains. -/
theorem sourceConditionalExpectation_weak_uniqueness
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) :
    (∀ (X Y Z : Ω → ℝ≥0∞), Measurable[B] Y → Measurable[B] Z →
      (∀ A : Set Ω, MeasurableSet[B] A →
        ∫⁻ ω in A, Y ω ∂P = ∫⁻ ω in A, X ω ∂P) →
      (∀ A : Set Ω, MeasurableSet[B] A →
        ∫⁻ ω in A, Z ω ∂P = ∫⁻ ω in A, X ω ∂P) →
      Y =ᵐ[P] Z) ∧
    (∀ (X Y Z : Ω → ℝ), Measurable[B] Y → Measurable[B] Z →
      Integrable Y P → Integrable Z P →
      (∀ A : Set Ω, MeasurableSet[B] A →
        ∫ ω in A, Y ω ∂P = ∫ ω in A, X ω ∂P) →
      (∀ A : Set Ω, MeasurableSet[B] A →
        ∫ ω in A, Z ω ∂P = ∫ ω in A, X ω ∂P) →
      Y =ᵐ[P] Z) := by
  constructor
  · intro X Y Z hY hZ hYTest hZTest
    exact sourcePositiveConditional_unique P B hB X Y Z hY hZ hYTest hZTest
  · intro X Y Z hY hZ hYInt hZInt hYTest hZTest
    exact sourceSignedConditional_unique P B hB X Y Z hY hZ hYInt hZInt hYTest hZTest


/-- The construction plan stated next to the uniqueness remark is represented
by both discrete constructions (positive extended-valued and real integrable),
the L² orthogonal projection, and unrestricted source existence. -/
theorem sourceConditionalExpectation_construction_routes :
    (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P]
      (B : ℕ → Set Ω) (_hB : ∀ n, MeasurableSet (B n))
      (_hD : Pairwise fun i j => Disjoint (B i) (B j))
      (_hMass : (∑' n, P (B n)) = 1)
      (X : Ω → ℝ≥0∞) (_hX : Measurable X),
      ∃ _hG : (MeasurableSpace.generateFrom (Set.range B)) ≤ mΩ,
        Measurable[(MeasurableSpace.generateFrom (Set.range B))]
          (discretePositiveConditionalCandidate P B X) ∧
        (∀ A, MeasurableSet[(MeasurableSpace.generateFrom (Set.range B))] A →
          ∫⁻ ω in A, discretePositiveConditionalCandidate P B X ω ∂P =
            ∫⁻ ω in A, X ω ∂P) ∧
        (∫⁻ ω, discretePositiveConditionalCandidate P B X ω ∂P =
          ∫⁻ ω, X ω ∂P)) ∧
    (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P]
      (B : ℕ → Set Ω) (_hB : ∀ n, MeasurableSet (B n))
      (_hD : Pairwise fun i j => Disjoint (B i) (B j))
      (_hMass : (∑' n, P (B n)) = 1)
      (X : Ω → ℝ) (_hX : Integrable X P),
      ∃ _hG : (MeasurableSpace.generateFrom (Set.range B)) ≤ mΩ,
        Measurable[(MeasurableSpace.generateFrom (Set.range B))]
          (discreteConditionalCandidate P B X) ∧
        Integrable (discreteConditionalCandidate P B X) P ∧
        (∀ A, MeasurableSet[(MeasurableSpace.generateFrom (Set.range B))] A →
          ∫ ω in A, discreteConditionalCandidate P B X ω ∂P = ∫ ω in A, X ω ∂P)) ∧
    (∀ {Ω : Type*} {mΩ : MeasurableSpace Ω}
      (P : Measure Ω) [IsProbabilityMeasure P]
      (B : MeasurableSpace Ω) (hB : B ≤ mΩ)
      (X : Ω → ℝ) (hX : MemLp X 2 P),
      StronglyMeasurable[B] (sourceL2ConditionalProjection P B hB X hX) ∧
      MemLp (sourceL2ConditionalProjection P B hB X hX) 2 P ∧
      (∀ A, MeasurableSet[B] A →
        ∫ ω in A, sourceL2ConditionalProjection P B hB X hX ω ∂P = ∫ ω in A, X ω ∂P)) ∧
    (∀ {Ω : Type*} {mΩ : MeasurableSpace Ω}
      (P : Measure Ω) [IsProbabilityMeasure P]
      (B : MeasurableSpace Ω) (_hB : B ≤ mΩ),
      (∀ X : Ω → ℝ≥0∞, Measurable[mΩ] X →
        ∃ Y : Ω → ℝ≥0∞, Measurable[B] Y ∧
          (∀ A : Set Ω, MeasurableSet[B] A →
            ∫⁻ ω in A, Y ω ∂P = ∫⁻ ω in A, X ω ∂P) ∧
          (∀ Z : Ω → ℝ≥0∞, Measurable[B] Z →
            (∀ A : Set Ω, MeasurableSet[B] A →
              ∫⁻ ω in A, Z ω ∂P = ∫⁻ ω in A, X ω ∂P) → Z =ᵐ[P] Y)) ∧
      (∀ X : Ω → ℝ, Integrable X P →
        ∃ Y : Ω → ℝ, Measurable[B] Y ∧ Integrable Y P ∧
          (∀ A : Set Ω, MeasurableSet[B] A →
            ∫ ω in A, Y ω ∂P = ∫ ω in A, X ω ∂P) ∧
          (∀ Z : Ω → ℝ, Measurable[B] Z → Integrable Z P →
            (∀ A : Set Ω, MeasurableSet[B] A →
              ∫ ω in A, Z ω ∂P = ∫ ω in A, X ω ∂P) → Z =ᵐ[P] Y))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Ω mΩ P _ B hB hD hMass X hX
    obtain ⟨hG, hMeas, hTest, _, hTotal⟩ :=
      discrete_positive_conditional_generated_source_theorem P B hB hD hMass X hX
    exact ⟨hG, hMeas, hTest, hTotal⟩
  · intro Ω mΩ P _ B hB hD hMass X hX
    obtain ⟨hG, hMeas, hInt, hTest, _, _, _⟩ :=
      discrete_integrable_conditional_generated_source_theorem P B hB hD hMass X hX
    exact ⟨hG, hMeas, hInt, hTest⟩
  · intro Ω mΩ P _ B hB X hX
    exact ⟨sourceL2Projection_stronglyMeasurable P B hB X hX,
      (sourceL2Projection_memLp_and_integrable P B hB X hX).1,
      fun A hA => sourceL2Projection_setIntegral_eq P B hB X hX A hA⟩
  · intro Ω mΩ P _ B hB
    exact source_espcon P B hB

end ProSto.Conditioning
