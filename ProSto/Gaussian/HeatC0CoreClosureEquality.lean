import ProSto.Gaussian.HeatC0ClassicalTimeAverage

/-! The full generator graph equals the closure of the classical C_c∞ graph. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ZeroAtInfty ContDiff
noncomputable section
namespace ProSto.Gaussian

theorem heatC0AveragingOperator_tendsto_zero (n : ℕ) (f : HeatC0Space n) :
    Tendsto (fun t : ℝ≥0 => heatC0AveragingOperator n (t:ℝ) f) (𝓝[>] 0) (𝓝 f) := by
  have hc := heatC0RealOperator_strongContinuous n f
  have hd := intervalIntegral.integral_hasDerivAt_right
    (a := (0:ℝ)) (b := (0:ℝ)) (hc.intervalIntegrable 0 0)
    (hc.stronglyMeasurableAtFilter volume (𝓝 0)) hc.continuousAt
  have hl := (hasDerivWithinAt_iff_tendsto_slope' (s := Set.Ioi (0:ℝ))
    (by simp)).mp hd.hasDerivWithinAt
  have hh := hl.comp heatC0_coe_tendsto_right
  simpa only [slope_def_module,sub_zero,intervalIntegral.integral_same,
    heatC0RealOperator,Real.toNNReal_zero,heatC0Operator_zero,ContinuousLinearMap.id_apply,
    Function.comp_def,heatC0AveragingOperator_apply,heatC0IntegratedOperator_apply] using hh

theorem heatC0GeneratorGraph_le_closedClassicalGraph (n : ℕ) :
    heatC0GeneratorGraph n ≤ heatC0ClosedClassicalGraph n := by
  rintro ⟨f,g⟩ hg
  have hpair := (heatC0AveragingOperator_tendsto_zero n f).prodMk_nhds hg
  have hm : ∀ᶠ t : ℝ≥0 in 𝓝[>] 0,
      (heatC0AveragingOperator n (t:ℝ) f,(t:ℝ)⁻¹ • (heatC0Operator n t f-f)) ∈
        heatC0ClosedClassicalGraph n := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : (0:ℝ≥0) < t := ht
    have ht'' : (0:ℝ) < (t:ℝ) := by exact_mod_cast ht'
    simpa only [heatC0RealOperator,Real.toNNReal_coe] using
      heatC0_timeAverage_mem_closedClassicalGraph f (t:ℝ) ht''
  have hc : IsClosed (heatC0ClosedClassicalGraph n : Set (HeatC0Space n × HeatC0Space n)) := by
    rw [heatC0ClosedClassicalGraph_coe]
    exact isClosed_closure
  exact hc.mem_of_tendsto hpair hm

theorem heatC0ClosedClassicalGraph_eq_generator (n : ℕ) :
    heatC0ClosedClassicalGraph n = heatC0GeneratorGraph n :=
  le_antisymm (heatC0ClosedClassicalGraph_le_generator n)
    (heatC0GeneratorGraph_le_closedClassicalGraph n)

/-- The genuine full norm-generator is exactly the closed classical
half-Laplacian on compactly supported smooth tests. -/
theorem heatC0GeneratorGraph_eq_closure_classical (n : ℕ) :
    (heatC0GeneratorGraph n : Set (HeatC0Space n × HeatC0Space n)) =
      closure (heatC0ClassicalCoreGraph n) := by
  rw [← heatC0ClosedClassicalGraph_coe,heatC0ClosedClassicalGraph_eq_generator]

theorem heatC0GeneratorDomain_dense (n : ℕ) :
    Dense (heatC0GeneratorDomain n : Set (HeatC0Space n)) := by
  apply (heatC0ClassicalCore_dense n).mono
  intro f hf
  apply (heatC0Generator_mem_domain f).mpr
  have hcore := sourceHeatTestCore_of_smooth hf.1 hf.2
  exact ⟨heatC0ClassicalHalfLaplacian hcore,heatC0Generator_classical_core hcore⟩

end ProSto.Gaussian
