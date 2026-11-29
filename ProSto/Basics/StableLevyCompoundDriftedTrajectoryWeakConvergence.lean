import ProSto.Basics.StableLevyCompoundTrajectoryWeakConvergence
import ProSto.Basics.StableLevyJ1LinearDriftContinuity
import ProSto.Basics.StableLevyDistributionDeterministicCoordinate

/-! Actual varying deterministic compensations of compound paths retain
their genuine J1 weak limit. No first moment of the jump marks is used. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

def stableLevyCompoundDriftedJ1Trajectory (d : ℝ) (T : ℝ≥0) (ω : StableLevyCompoundPathSample) : StableLevyJ1Path :=
  stableLevyJ1AddLinearDrift (-d*(T : ℝ)) (stableLevyCompoundJ1Trajectory T ω)

theorem stableLevyCompoundDriftedJ1Trajectory_apply (d : ℝ) (T : ℝ≥0) (ω : StableLevyCompoundPathSample)
    (t : StableLevyJ1Time) :
    (stableLevyCompoundDriftedJ1Trajectory d T ω).val t =
      stableLevyCompoundPath ω (stableLevyJ1ScaledTime T t)-d*(stableLevyJ1ScaledTime T t : ℝ) := by
  change -d*(T : ℝ)*(t : ℝ)+stableLevyCompoundPath ω (stableLevyJ1ScaledTime T t) =
    stableLevyCompoundPath ω (stableLevyJ1ScaledTime T t)-d*((T : ℝ)*(t : ℝ))
  ring

theorem stableLevyCompoundDriftedJ1Trajectory_measurable (d : ℝ) (T : ℝ≥0) :
    Measurable (stableLevyCompoundDriftedJ1Trajectory d T) :=
  stableLevyJ1AddLinearDrift_continuous.measurable.comp
    (measurable_const.prodMk (stableLevyCompoundJ1Trajectory_measurable T))

theorem stableLevyCompound_drifted_J1_distribution (T : ℝ≥0) (hT : 0 < T)
    (μ : ℕ → ProbabilityMeasure ℝ) (ν : ProbabilityMeasure ℝ)
    (r : ℕ → ℝ) (hr : ∀ n,0 < r n) (s : ℝ) (hs : 0 < s)
    (hμ : Tendsto μ atTop (𝓝 ν)) (hrlim : Tendsto r atTop (𝓝 s))
    (d : ℕ → ℝ) (e : ℝ) (hd : Tendsto d atTop (𝓝 e)) :
    letI (n : ℕ) := stableLevyCompoundPathInput_probability (μ n) (r n) (hr n)
    letI := stableLevyCompoundPathInput_probability ν s hs
    TendstoInDistribution (fun n => stableLevyCompoundDriftedJ1Trajectory (d n) T) atTop
      (stableLevyCompoundDriftedJ1Trajectory e T)
      (fun n => stableLevyCompoundPathInput (μ n) (r n)) (stableLevyCompoundPathInput ν s) := by
  haveI (n : ℕ) := stableLevyCompoundPathInput_probability (μ n) (r n) (hr n)
  haveI := stableLevyCompoundPathInput_probability ν s hs
  have hh := stableLevy_distribution_pair_deterministic _ _ _ _
    (stableLevyCompound_J1_distribution T hT μ ν r hr s hs hμ hrlim)
    (fun n => -d n*(T : ℝ)) (-e*(T : ℝ)) (hd.neg.mul_const _)
  exact hh.continuous_comp (stableLevyJ1AddLinearDrift_continuous.comp continuous_swap)

end ProSto.Basics
