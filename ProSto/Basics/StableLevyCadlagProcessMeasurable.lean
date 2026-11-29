import ProSto.Basics.StableLevyCadlagProcessConstruction
import ProSto.Basics.StableLevyDenseRightApproxConvergence
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-! Actual measurable coordinates of the constructed total càdlàg
process. A single measurable good set is used throughout; no completeness
of the original countable-model measure is assumed. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

def stableLevyCadlagApprox (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (u : ℕ → ℝ≥0) (hu0 : u 0 = 0) (hu : DenseRange u)
    (t : ℝ≥0) (n : ℕ) (z : ℕ → ℝ) : ℝ :=
  (stableLevyCountableRegularGoodSet α p hα hα2 hp0 hp1 u hu0).indicator
    (fun z => z (stableLevyDenseRightApprox u hu t n)) z

theorem stableLevyCadlagApprox_measurable (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (u : ℕ → ℝ≥0) (hu0 : u 0 = 0) (hu : DenseRange u) (t : ℝ≥0) (n : ℕ) :
    Measurable (stableLevyCadlagApprox α p hα hα2 hp0 hp1 u hu0 hu t n) :=
  (measurable_pi_apply _).indicator (stableLevyCountableRegularGoodSet_spec α p hα hα2 hp0 hp1 u hu0).1

theorem stableLevyCadlagApprox_tendsto (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (u : ℕ → ℝ≥0) (hu0 : u 0 = 0) (hu : DenseRange u) (t : ℝ≥0) (z : ℕ → ℝ) :
    Tendsto (fun n => stableLevyCadlagApprox α p hα hα2 hp0 hp1 u hu0 hu t n z) atTop
      (𝓝 (stableLevyCadlagProcess α p hα hα2 hp0 hp1 u hu0 t z)) := by
  by_cases hz : z ∈ stableLevyCountableRegularGoodSet α p hα hα2 hp0 hp1 u hu0
  · have hh := (stableLevyCadlagProcess_dense_right_limit α p hα hα2 hp0 hp1 u hu0 t z hz).comp
      (stableLevyDenseRightApprox_tendsto_filter u hu t)
    simpa only [Function.comp_def,stableLevyCadlagApprox,Set.indicator_of_mem hz] using hh
  · simp only [stableLevyCadlagApprox,Set.indicator_of_notMem hz,stableLevyCadlagProcess,dite_eq_right hz]
    exact tendsto_const_nhds

theorem stableLevyCadlagProcess_measurable (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (u : ℕ → ℝ≥0) (hu0 : u 0 = 0) (hu : DenseRange u) (t : ℝ≥0) :
    Measurable (stableLevyCadlagProcess α p hα hα2 hp0 hp1 u hu0 t) :=
  measurable_of_tendsto_metrizable
    (fun n => stableLevyCadlagApprox_measurable α p hα hα2 hp0 hp1 u hu0 hu t n)
    (tendsto_pi_nhds.mpr (fun z => stableLevyCadlagApprox_tendsto α p hα hα2 hp0 hp1 u hu0 hu t z))

end ProSto.Basics
