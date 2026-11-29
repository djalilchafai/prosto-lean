import ProSto.Brownian.EnglishBrownianConditionalHeatTimeBoundary

/-! Source resolution: English135–157 omits the initial-independence premise
retained in French118–139/141–165. The unqualified initial conditional heat
representation is false under the weak-English definition. The actual
strong-French companion is frenchBrownian_initial_conditional_convolution_companion.
It is stated on original Ω, and specifies a version only almost everywhere.
The test-specific lack of a continuous conditional version also prevents a
classical time-differentiable conditional version at1. This does not assert
failure of the heat equation for every test, nor does it prove general bounded
Borel convolution smoothing or discharge the whole source region. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

theorem englishBrownian_initial_conditional_convolution_source_counterexample :
    IsEnglishSourceBrownian 1 (brownianSourceVectorProbability 1) (englishBrownianAnticipative 1) ∧
    Measurable englishHeatSingletonTest ∧
    (∀ x, ‖englishHeatSingletonTest x‖ ≤ 1) ∧
    (∀ᵐ ω ∂brownianSourceVectorProbability 1,
      (brownianSourceVectorProbability 1)[(fun ω =>
        englishHeatSingletonTest (englishBrownianAnticipative 1 1 ω)) |
          sourceBrownianInitialSigma (englishBrownianAnticipative 1)] ω = 1 ∧
      sourceBrownianHeatConvolution 1 englishHeatSingletonTest
        (englishBrownianAnticipative 1 0 ω) = 0) ∧
    ¬ ((brownianSourceVectorProbability 1)[(fun ω =>
        englishHeatSingletonTest (englishBrownianAnticipative 1 1 ω)) |
          sourceBrownianInitialSigma (englishBrownianAnticipative 1)] =ᵐ[brownianSourceVectorProbability 1]
      fun ω => sourceBrownianHeatConvolution 1 englishHeatSingletonTest
        (englishBrownianAnticipative 1 0 ω)) := by
  simpa only [← sourceBrownianHeatAverage_eq_convolution 1 (by norm_num)] using
    englishBrownian_initial_conditional_heat_source_counterexample

/-- The actual original-space conditional expectation, extended to negative
real times by time0 only to use the ordinary real derivative at positive1. -/
def englishHeatOriginalConditionalVersion (t : ℝ) : BrownianSourceVectorSample 1 → ℝ :=
  (brownianSourceVectorProbability 1)[(fun ω =>
    englishHeatSingletonTest (englishBrownianAnticipative 1 t.toNNReal ω)) |
      sourceBrownianInitialSigma (englishBrownianAnticipative 1)]

theorem englishBrownian_actual_conditional_heat_not_differentiable :
    ∀ᵐ ω ∂brownianSourceVectorProbability 1,
      ¬ DifferentiableAt ℝ (fun t => englishHeatOriginalConditionalVersion t ω) 1 := by
  apply englishBrownian_conditional_heat_no_differentiable_version
  intro t
  simp only [englishHeatOriginalConditionalVersion,Real.toNNReal_coe]
  exact Filter.EventuallyEq.rfl

end ProSto.Brownian
