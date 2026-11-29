import ProSto.Brownian.VectorTimeInversionSourceFiltrationBoundary

/-! French414–419 with the scalar bmt938–955 proof extended to every finite
source dimension: original-space Gaussian/covariance derivation and strong-law
continuity, own natural filtration, and original-filtration comparison. The
last comparison needs positive dimension; dimension zero is explicitly valid
for every original filtration. English402–406 needs the labelled zero-start
correction; its separately accepted nonzero-start counterexample is unchanged. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

theorem vectorTimeInversion_full_source_theorem
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} {P : Measure Ω}
    [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → Fin d → ℝ)
    (hB : IsFrenchSourceBrownian d P B) (h0 : ∀ᵐ ω ∂P, B 0 ω=0) :
    (∀ ω, sourceVectorTimeInversion B 0 ω=0) ∧
    IsGaussianProcess (sourceVectorTimeInversion B) P ∧
    (∀ t i, (∫ ω, sourceVectorTimeInversion B t ω i ∂P)=0) ∧
    (∀ i j s t, covariance (fun ω => sourceVectorTimeInversion B s ω i)
      (fun ω => sourceVectorTimeInversion B t ω j) P = if i=j then min (s : ℝ) t else 0) ∧
    IsFrenchSourceBrownian d P (sourceVectorTimeInversion B) ∧
    IsSourceFilteredBrownian d P
      (Filtration.natural (sourceVectorTimeInversion B)
        (fun t => (sourceVectorTimeInversion_measurable hB.toIsEnglishSourceBrownian.measurable t).stronglyMeasurable))
      (sourceVectorTimeInversion B) ∧
    (0 < d → ¬ Measurable[Filtration.natural B
      (fun t => (hB.toIsEnglishSourceBrownian.measurable t).stronglyMeasurable) (1/2)]
        (sourceVectorTimeInversion B (1/2))) ∧
    (d=0 → IsSourceFilteredBrownian d P
      (Filtration.natural B (fun t => (hB.toIsEnglishSourceBrownian.measurable t).stronglyMeasurable))
      (sourceVectorTimeInversion B)) := by
  refine ⟨sourceVectorTimeInversion_zero B,
    hB.toIsEnglishSourceBrownian.timeInversion_isGaussianProcess h0,
    hB.toIsEnglishSourceBrownian.timeInversion_mean_zero h0,
    hB.toIsEnglishSourceBrownian.timeInversion_coordinate_covariance h0,
    hB.timeInversion_isFrench h0,hB.timeInversion_natural_filtered h0,
    hB.toIsEnglishSourceBrownian.timeInversion_not_adapted_original_natural h0,?_⟩
  intro hd
  subst d
  exact sourceVectorTimeInversion_zero_dimension_filtered B _

end ProSto.Brownian
