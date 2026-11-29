import ProSto.Basics.StableLevyBoundedTestDisagreement
import ProSto.Basics.StableLevyCompoundFinitePrefixProbability

/-! Actual prefix approximation of every bounded continuous J1 test,
with its error derived from the Poisson first moment alone. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace ProSto.Basics
open ProSto.Poisson

theorem stableLevyCompound_prefix_integral_error (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (rate : ℝ) (hr : 0 < rate) (T : ℝ≥0) (hT : 0 < T) (k : ℕ) (hk : 0 < k)
    (f : StableLevyJ1Path →ᵇ ℝ) :
    |(∫ ω,f (stableLevyCompoundFinitePrefixJ1Trajectory k T ω) ∂stableLevyCompoundPathInput μ rate)-
      (∫ ω,f (stableLevyCompoundJ1Trajectory T ω) ∂stableLevyCompoundPathInput μ rate)| ≤
        2*‖f‖*(rate*(T : ℝ)/(k : ℝ)) := by
  haveI := stableLevyCompoundPathInput_probability μ rate hr
  let s : Set StableLevyCompoundPathSample := {ω | k < sourcePoissonCount ω.1.val T}
  have hs : MeasurableSet s := measurableSet_lt measurable_const
    ((measurable_sourcePoissonCount (T : ℝ)).comp (measurable_subtype_coe.comp measurable_fst))
  have hb := stableLevy_bounded_test_integral_disagreement (stableLevyCompoundPathInput μ rate)
    (stableLevyCompoundFinitePrefixJ1Trajectory k T) (stableLevyCompoundJ1Trajectory T)
    (stableLevyCompoundFinitePrefixJ1Trajectory_measurable k T) (stableLevyCompoundJ1Trajectory_measurable T)
    f s hs (fun ω hω => stableLevyCompoundFinitePrefixJ1Trajectory_eq k T hT ω (le_of_not_gt hω))
  apply hb.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top (stableLevyCompound_count_tail_bound μ rate hr T k hk)
  rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ rate*(T : ℝ)/(k : ℝ))] at hh
  exact hh

end ProSto.Basics
