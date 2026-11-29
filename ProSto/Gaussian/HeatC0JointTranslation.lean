import ProSto.Gaussian.HeatC0ClassicalLaplacian

/-! Joint continuity of translations with the test function, in the C₀ norm. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ZeroAtInfty
noncomputable section
namespace ProSto.Gaussian

theorem heatC0Translate_add {n : ℕ} (y : HeatGeneratorSpace n) (f g : HeatC0Space n) :
    heatC0Translate y (f+g) = heatC0Translate y f+heatC0Translate y g := by
  apply ZeroAtInftyContinuousMap.ext
  intro x
  rfl

theorem heatC0Translate_sub {n : ℕ} (y : HeatGeneratorSpace n) (f g : HeatC0Space n) :
    heatC0Translate y (f-g) = heatC0Translate y f-heatC0Translate y g := by
  apply ZeroAtInftyContinuousMap.ext
  intro x
  rfl

theorem heatC0Translate_jointContinuous (n : ℕ) :
    Continuous (fun p : HeatGeneratorSpace n × HeatC0Space n => heatC0Translate p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  have hmajor : Tendsto (fun q : HeatGeneratorSpace n × HeatC0Space n => ‖q.2-p.2‖)
      (𝓝 p) (𝓝 0) := by
    have hc : Continuous (fun q : HeatGeneratorSpace n × HeatC0Space n => q.2-p.2) :=
      continuous_snd.sub continuous_const
    simpa using hc.norm.tendsto p
  have hn : Tendsto (fun q : HeatGeneratorSpace n × HeatC0Space n =>
      ‖heatC0Translate q.1 (q.2-p.2)‖) (𝓝 p) (𝓝 0) := by
    exact squeeze_zero (fun q => norm_nonneg _) (fun q => heatC0Translate_norm_le q.1 _) hmajor
  have hz : Tendsto (fun q : HeatGeneratorSpace n × HeatC0Space n =>
      heatC0Translate q.1 (q.2-p.2)) (𝓝 p) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hn
  have hfixed : Tendsto (fun q : HeatGeneratorSpace n × HeatC0Space n =>
      heatC0Translate q.1 p.2) (𝓝 p) (𝓝 (heatC0Translate p.1 p.2)) :=
    ((heatC0Translate_continuous p.2).comp continuous_fst).tendsto p
  have hh := hz.add hfixed
  have he : (fun q : HeatGeneratorSpace n × HeatC0Space n =>
      heatC0Translate q.1 (q.2-p.2)+heatC0Translate q.1 p.2) =
      fun q => heatC0Translate q.1 q.2 := by
    funext q
    rw [← heatC0Translate_add,sub_add_cancel]
  rw [he,zero_add] at hh
  exact hh

end ProSto.Gaussian
