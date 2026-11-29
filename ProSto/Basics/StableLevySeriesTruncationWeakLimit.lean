import ProSto.Basics.StableLevyJ1ActualTrajectoryLaws
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-! Actual weak J1 convergence of the independently constructed coupled
finite-band approximations. This is an auxiliary limit theorem; original
random-walk trajectory convergence remains a separate obligation. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
namespace ProSto.Basics

theorem stableLevySeriesTruncation_J1_distribution (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (T : ℝ≥0) :
    letI := stableLevySeriesProcessInput_probability α p hα hp0 hp1
    TendstoInDistribution (fun N => stableLevySeriesTruncationJ1Trajectory α p N T) atTop
      (stableLevySeriesJ1Trajectory α p hα2 T) (fun _ => stableLevySeriesProcessInput α p) (stableLevySeriesProcessInput α p) := by
  haveI := stableLevySeriesProcessInput_probability α p hα hp0 hp1
  exact tendstoInDistribution_of_ae_tendsto (fun N => (stableLevySeriesTruncationJ1Trajectory_measurable α p N T).aemeasurable)
    (stableLevySeriesJ1Trajectory_measurable α p hα2 T).aemeasurable
    (Eventually.of_forall (fun ω => stableLevySeriesTruncation_J1_tendsto α p hα2 ω T))

end ProSto.Basics
