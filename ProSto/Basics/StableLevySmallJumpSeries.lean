import ProSto.Basics.StableLevyBandSeriesCompactBounds
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-! An actual measurable small-jump process, constructed as the uniform
compact limit of the independent centered dyadic bands on a measurable
probability-one set, with value zero on its measurable complement. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace ProSto.Basics
attribute [local instance] Classical.propDecidable

def stableLevySmallJumpSeries (α p : ℝ) (z : StableLevyBandSeriesSample) (t : ℝ≥0) : ℝ :=
  if stableLevyBandSeriesGood α p z then ∑' j,stableLevyDyadicBandProcess α p j z t else 0

def stableLevySmallJumpPartialSum (α p : ℝ) (N : ℕ) (z : StableLevyBandSeriesSample) (t : ℝ≥0) : ℝ :=
  if stableLevyBandSeriesGood α p z then ∑ j ∈ Finset.range N,stableLevyDyadicBandProcess α p j z t else 0

theorem stableLevySmallJumpPartialSum_measurable (α p : ℝ) (N : ℕ) (t : ℝ≥0) :
    Measurable (fun z => stableLevySmallJumpPartialSum α p N z t) :=
  Measurable.ite (stableLevyBandSeriesGood_measurable α p)
    (Finset.measurable_sum _ (fun j _ => stableLevyDyadicBandProcess_measurable α p j t)) measurable_const

theorem stableLevySmallJumpPartialSum_tendsto (α p : ℝ) (hα2 : α < 2)
    (z : StableLevyBandSeriesSample) (t : ℝ≥0) :
    Tendsto (fun N => stableLevySmallJumpPartialSum α p N z t) atTop (𝓝 (stableLevySmallJumpSeries α p z t)) := by
  by_cases hz : stableLevyBandSeriesGood α p z
  · simpa only [stableLevySmallJumpPartialSum,stableLevySmallJumpSeries,ite_eq_left hz] using
      (stableLevyBandSeriesGood_pointwise_summable α p hα2 z hz t).hasSum.tendsto_sum_nat
  · simpa only [stableLevySmallJumpPartialSum,stableLevySmallJumpSeries,ite_eq_right hz] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))

theorem stableLevySmallJumpSeries_measurable (α p : ℝ) (hα2 : α < 2) (t : ℝ≥0) :
    Measurable (fun z => stableLevySmallJumpSeries α p z t) := by
  exact measurable_of_tendsto_metrizable (fun N => stableLevySmallJumpPartialSum_measurable α p N t)
    (tendsto_pi_nhds.mpr (fun z => stableLevySmallJumpPartialSum_tendsto α p hα2 z t))

theorem stableLevySmallJumpSeries_isCadlag (α p : ℝ) (hα2 : α < 2) (z : StableLevyBandSeriesSample) :
    IsCadlag (stableLevySmallJumpSeries α p z) := by
  change IsCadlag (fun t => if stableLevyBandSeriesGood α p z then ∑' j,stableLevyDyadicBandProcess α p j z t else 0)
  by_cases hz : stableLevyBandSeriesGood α p z
  · simpa only [stableLevySmallJumpSeries,ite_eq_left hz] using stableLevyBandSeriesGood_isCadlag α p hα2 z hz
  · simpa only [stableLevySmallJumpSeries,ite_eq_right hz] using (IsCadlag.const : IsCadlag (fun _ : ℝ≥0 => (0 : ℝ)))

theorem stableLevySmallJumpPartialSum_uniform_compact (α p : ℝ) (hα2 : α < 2)
    (z : StableLevyBandSeriesSample) (T : ℝ≥0) :
    TendstoUniformlyOn (fun N t => stableLevySmallJumpPartialSum α p N z t) (stableLevySmallJumpSeries α p z) atTop (Iic T) := by
  change TendstoUniformlyOn
    (fun N t => if stableLevyBandSeriesGood α p z then ∑ j ∈ Finset.range N,stableLevyDyadicBandProcess α p j z t else 0)
    (fun t => if stableLevyBandSeriesGood α p z then ∑' j,stableLevyDyadicBandProcess α p j z t else 0) atTop (Iic T)
  by_cases hz : stableLevyBandSeriesGood α p z
  · simpa only [stableLevySmallJumpPartialSum,stableLevySmallJumpSeries,ite_eq_left hz] using
      stableLevyBandSeriesGood_uniform_convergence α p hα2 z hz T
  · simp only [stableLevySmallJumpPartialSum,stableLevySmallJumpSeries,ite_eq_right hz]
    exact (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)).tendstoUniformlyOn_const (Iic T)

theorem stableLevySmallJumpSeries_actual_ae (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ᵐ z ∂stableLevyBandSeriesInput α p,∀ t : ℝ≥0,
      stableLevySmallJumpSeries α p z t = ∑' j,stableLevyDyadicBandProcess α p j z t := by
  filter_upwards [stableLevyBandSeriesGood_ae α p hα hα2 hp0 hp1] with z hz
  intro t
  exact ite_eq_left hz

theorem stableLevySmallJumpSeries_zero (α p : ℝ) (z : StableLevyBandSeriesSample) :
    stableLevySmallJumpSeries α p z 0 = 0 := by
  unfold stableLevySmallJumpSeries
  split_ifs
  · have he (j : ℕ) : stableLevyDyadicBandProcess α p j z 0 = 0 := stableLevyCenteredCompoundPath_zero _ _ _
    simp only [he,tsum_zero]
  · rfl

end ProSto.Basics
