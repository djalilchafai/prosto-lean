import ProSto.Basics.StableLevyOriginalThinnedCompoundLaw
import ProSto.Basics.StableLevyCompoundDriftedTrajectoryWeakConvergence

/-! The actual thinning identity also holds with any common deterministic
linear compensation. This uses a genuine continuous J1 map on the proved
raw path-law equality, and imposes no first moment on large marks. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

theorem stableLevyOriginal_thinned_drifted_compound_J1_law (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (a : ℕ → ℝ) (ε : ℝ) (n : ℕ) (r : ℝ) (hr : 0 < r)
    (hp : 0 < (stableLevyRareJumpProbability μ a ε n : ℝ)) (d : ℝ) (T : ℝ≥0) :
    (stableLevyCompoundPathInput (stableLevyOriginalLargeTransformLaw μ a ε n) r).map
      (stableLevyCompoundDriftedJ1Trajectory d T) =
    (stableLevyCompoundPathInput (stableLevyLargeJumpMarkProbability μ a ε n)
      (r*(stableLevyRareJumpProbability μ a ε n : ℝ))).map (stableLevyCompoundDriftedJ1Trajectory d T) := by
  have hh := congrArg (fun M : Measure StableLevyJ1Path =>
    M.map (fun x => stableLevyJ1AddLinearDrift (-d*(T : ℝ)) x))
    (stableLevyOriginal_thinned_compound_J1_law μ a ε n r hr hp T)
  have hF : Measurable (fun x => stableLevyJ1AddLinearDrift (-d*(T : ℝ)) x) :=
    stableLevyJ1AddLinearDrift_continuous.measurable.comp (measurable_const.prodMk measurable_id)
  rw [Measure.map_map hF (stableLevyCompoundJ1Trajectory_measurable T),
    Measure.map_map hF (stableLevyCompoundJ1Trajectory_measurable T)] at hh
  exact hh

end ProSto.Basics
