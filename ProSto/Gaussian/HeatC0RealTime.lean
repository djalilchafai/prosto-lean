import ProSto.Gaussian.HeatC0GeneratorCommutation
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Real right-time interfaces for the actual C₀ generator. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ZeroAtInfty
noncomputable section
namespace ProSto.Gaussian

def heatC0RealOperator (n : ℕ) (t : ℝ) : HeatC0Space n →L[ℝ] HeatC0Space n :=
  heatC0Operator n (Real.toNNReal t)

theorem heatC0RealOperator_strongContinuous (n : ℕ) (f : HeatC0Space n) :
    Continuous (fun t : ℝ => heatC0RealOperator n t f) :=
  (heatC0Operator_strongContinuous n f).comp continuous_real_toNNReal

theorem heatC0_toNNReal_tendsto_right :
    Tendsto Real.toNNReal (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ≥0)) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · simpa using (continuous_real_toNNReal.tendsto 0).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with h hh
    exact Real.toNNReal_pos.mpr hh

theorem HeatC0GeneratorHasValue.real_difference_quotient {n : ℕ} {f g : HeatC0Space n}
    (hg : HeatC0GeneratorHasValue f g) :
    Tendsto (fun h : ℝ => h⁻¹ • (heatC0RealOperator n h f-f)) (𝓝[>] 0) (𝓝 g) := by
  have hh := hg.comp heatC0_toNNReal_tendsto_right
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hpos : 0 < h := hh
  simp only [Function.comp_apply,heatC0RealOperator]
  rw [Real.coe_toNNReal h hpos.le]

end ProSto.Gaussian
