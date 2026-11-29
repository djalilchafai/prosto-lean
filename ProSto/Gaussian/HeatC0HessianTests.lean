import ProSto.Gaussian.HeatC0JointTranslation

/-! Norm-continuity of the actual quadratic Hessian tests as the direction varies. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ZeroAtInfty
noncomputable section
namespace ProSto.Gaussian

theorem heatC0Hessian_cross_bound {n : ℕ} {f : HeatGeneratorSpace n → ℝ}
    {C : ℝ} (hC : ∀ x, ‖sourceHeatHessian f x‖ ≤ C) (x z w : HeatGeneratorSpace n) :
    ‖sourceHeatHessian f x z w‖ ≤ C*‖z‖*‖w‖ := by
  calc _ ≤ ‖sourceHeatHessian f x z‖*‖w‖ := (sourceHeatHessian f x z).le_opNorm w
       _ ≤ (‖sourceHeatHessian f x‖*‖z‖)*‖w‖ := by
         gcongr; exact (sourceHeatHessian f x).le_opNorm z
       _ ≤ (C*‖z‖)*‖w‖ := by gcongr; exact hC x

theorem heatC0SecondTest_difference_bound {n : ℕ} {f : HeatGeneratorSpace n → ℝ}
    (hf : SourceHeatTestCore n f) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ x, ‖sourceHeatHessian f x‖ ≤ C) (z w : HeatGeneratorSpace n) :
    ‖heatC0SecondTest hf z-heatC0SecondTest hf w‖ ≤ C*‖z-w‖*(‖z‖+‖w‖) := by
  apply heatC0_norm_le (by positivity)
  intro x
  change ‖sourceHeatHessian f x z z-sourceHeatHessian f x w w‖ ≤ _
  have he : sourceHeatHessian f x z z-sourceHeatHessian f x w w =
      sourceHeatHessian f x (z-w) z+sourceHeatHessian f x w (z-w) := by
    simp only [map_sub,sub_apply]
    ring
  rw [he]
  calc _ ≤ ‖sourceHeatHessian f x (z-w) z‖+‖sourceHeatHessian f x w (z-w)‖ := norm_add_le _ _
       _ ≤ C*‖z-w‖*‖z‖+C*‖w‖*‖z-w‖ :=
         add_le_add (heatC0Hessian_cross_bound hC x _ _) (heatC0Hessian_cross_bound hC x _ _)
       _ = _ := by ring

theorem heatC0SecondTest_continuous {n : ℕ} {f : HeatGeneratorSpace n → ℝ}
    (hf : SourceHeatTestCore n f) : Continuous (heatC0SecondTest hf) := by
  obtain ⟨C,hC0,hC⟩ := sourceHeatHessian_bounded hf
  rw [continuous_iff_continuousAt]
  intro w
  change Tendsto (heatC0SecondTest hf) (𝓝 w) (𝓝 (heatC0SecondTest hf w))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hc : Continuous (fun z : HeatGeneratorSpace n => C*‖z-w‖*(‖z‖+‖w‖)) := by fun_prop
  have hz : Tendsto (fun z : HeatGeneratorSpace n => C*‖z-w‖*(‖z‖+‖w‖))
      (𝓝 w) (𝓝 0) := by simpa using hc.tendsto w
  exact squeeze_zero (fun z => norm_nonneg _) (heatC0SecondTest_difference_bound hf hC0 hC · w) hz

end ProSto.Gaussian
