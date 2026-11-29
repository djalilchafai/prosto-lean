import ProSto.Basics.StableLevyProcessSemigroupLaws

/-! Weak continuity of the actual stable convolution semigroup, including
time zero. No stochastic-continuity contract is supplied. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

theorem stableLevyProcessMarginal_sequence_continuity (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (u : ℕ → ℝ≥0) (s : ℝ≥0) (hu : Tendsto u atTop (𝓝 s)) :
    Tendsto (fun n => stableLevyProcessMarginalProbability α p hα hα2 hp0 hp1 (u n))
      atTop (𝓝 (stableLevyProcessMarginalProbability α p hα hα2 hp0 hp1 s)) := by
  apply ProbabilityMeasure.tendsto_of_tendsto_charFun
  intro θ
  change Tendsto (fun n => charFun (stableLevyProcessMarginal α p hα hα2 hp0 hp1 (u n)) θ)
    atTop (𝓝 (charFun (stableLevyProcessMarginal α p hα hα2 hp0 hp1 s) θ))
  simp_rw [stableLevyProcessMarginal_characteristic]
  have hr := NNReal.continuous_coe.continuousAt.tendsto.comp hu
  have hc := Complex.continuous_ofReal.continuousAt.tendsto.comp hr
  have hh := Complex.continuous_exp.continuousAt.tendsto.comp
    (hc.mul_const (stableLevyContinuousCharacteristicExponent α p θ))
  simpa only [Function.comp_def] using hh

theorem stableLevyProcessMarginal_zero_sequence (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (u : ℕ → ℝ≥0) (hu : Tendsto u atTop (𝓝 0)) :
    Tendsto (fun n => stableLevyProcessMarginalProbability α p hα hα2 hp0 hp1 (u n))
      atTop (𝓝 (Measure.dirac (0 : ℝ)).toProbabilityMeasure) := by
  have hh := stableLevyProcessMarginal_sequence_continuity α p hα hα2 hp0 hp1 u 0 hu
  have he : stableLevyProcessMarginalProbability α p hα hα2 hp0 hp1 0 =
      (Measure.dirac (0 : ℝ)).toProbabilityMeasure := by
    apply Subtype.ext
    exact stableLevyProcessMarginal_zero α p hα hα2 hp0 hp1
  rw [he] at hh
  exact hh

end ProSto.Basics
