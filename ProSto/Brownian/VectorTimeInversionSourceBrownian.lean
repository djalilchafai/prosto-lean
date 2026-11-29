import ProSto.Brownian.VectorTimeInversionSourceIncrements
import ProSto.Brownian.EnglishBrownianNaturalZeroStartCompanion

/-! Full arbitrary-finite-dimensional zero-start companion of French414–419
and bmt, on the same original probability space. Gaussian/covariance finite
laws precede the strong-law path-continuity assembly. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian
variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {P : Measure Ω}
  [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → Fin d → ℝ}

theorem IsEnglishSourceBrownian.timeInversion_isEnglish
    (hB : IsEnglishSourceBrownian d P B) (h0 : ∀ᵐ ω ∂P, B 0 ω=0) :
    IsEnglishSourceBrownian d P (sourceVectorTimeInversion B) := by
  refine ⟨sourceVectorTimeInversion_measurable hB.measurable,
    hB.timeInversion_continuous_ae h0,?_,hB.timeInversion_increment_law h0⟩
  intro n u hu hs
  exact hB.timeInversion_hasIndepIncrements h0 n u hs.monotone

theorem IsEnglishSourceBrownian.timeInversion_natural_filtered
    (hB : IsEnglishSourceBrownian d P B) (h0 : ∀ᵐ ω ∂P, B 0 ω=0) :
    IsSourceFilteredBrownian d P
      (Filtration.natural (sourceVectorTimeInversion B)
        (fun t => (sourceVectorTimeInversion_measurable hB.measurable t).stronglyMeasurable))
      (sourceVectorTimeInversion B) :=
  (hB.timeInversion_isEnglish h0).natural_filtered_of_zero
    (Eventually.of_forall (sourceVectorTimeInversion_zero B))

theorem IsFrenchSourceBrownian.timeInversion_isFrench
    (hB : IsFrenchSourceBrownian d P B) (h0 : ∀ᵐ ω ∂P, B 0 ω=0) :
    IsFrenchSourceBrownian d P (sourceVectorTimeInversion B) :=
  (hB.toIsEnglishSourceBrownian.timeInversion_natural_filtered h0).isFrenchSourceBrownian

theorem IsFrenchSourceBrownian.timeInversion_natural_filtered
    (hB : IsFrenchSourceBrownian d P B) (h0 : ∀ᵐ ω ∂P, B 0 ω=0) :
    IsSourceFilteredBrownian d P
      (Filtration.natural (sourceVectorTimeInversion B)
        (fun t => (sourceVectorTimeInversion_measurable hB.toIsEnglishSourceBrownian.measurable t).stronglyMeasurable))
      (sourceVectorTimeInversion B) :=
  hB.toIsEnglishSourceBrownian.timeInversion_natural_filtered h0

end ProSto.Brownian
