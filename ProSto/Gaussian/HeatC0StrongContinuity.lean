import ProSto.Gaussian.HeatC0Action

/-! Strong continuity in the actual C₀ supremum norm follows from Gaussian
scaling and Bochner dominated convergence of translations. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ZeroAtInfty
noncomputable section
namespace ProSto.Gaussian

theorem heatC0Action_scaled {n : ℕ} (t : ℝ≥0) (f : HeatC0Space n) :
    heatC0Action t f =
      ∫ z, heatC0Translate (Real.sqrt (t:ℝ) • z) f ∂stdGaussian (HeatGeneratorSpace n) := by
  unfold heatC0Action sourceHeatLaw scaledStandardGaussian
  exact integral_map (by fun_prop) (heatC0Translate_continuous f).aestronglyMeasurable

theorem heatC0Operator_strongContinuous (n : ℕ) (f : HeatC0Space n) :
    Continuous (fun t : ℝ≥0 => heatC0Operator n t f) := by
  rw [continuous_iff_continuousAt]
  intro t
  change Tendsto (fun s : ℝ≥0 => heatC0Operator n s f) (𝓝 t) (𝓝 (heatC0Operator n t f))
  have hd := tendsto_integral_filter_of_dominated_convergence
    (μ := stdGaussian (HeatGeneratorSpace n))
    (F := fun s : ℝ≥0 => fun z => heatC0Translate (Real.sqrt (s:ℝ) • z) f)
    (f := fun z => heatC0Translate (Real.sqrt (t:ℝ) • z) f)
    (l := 𝓝 t) (fun _ => ‖f‖)
    (.of_forall fun s => ((heatC0Translate_continuous f).comp
      (by fun_prop : Continuous (fun z : HeatGeneratorSpace n => Real.sqrt (s:ℝ) • z))).aestronglyMeasurable)
    (.of_forall fun s => .of_forall fun z => heatC0Translate_norm_le _ f)
    (integrable_const ‖f‖)
    (.of_forall fun z => ((heatC0Translate_continuous f).comp
      (by fun_prop : Continuous (fun s : ℝ≥0 => Real.sqrt (s:ℝ) • z))).tendsto t)
  simpa only [heatC0Operator_apply,heatC0Action_scaled] using hd

end ProSto.Gaussian
