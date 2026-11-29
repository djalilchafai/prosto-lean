import ProSto.Basics.StableLevyOrderedDifferenceLaws
import ProSto.Basics.StableLevyProcessMarginalContinuity
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! Actual stochastic right-continuity on the constructed countable time
model, derived from its stationary difference law and the semigroup's
weak continuity at zero. No path-regularity assumption is introduced. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

theorem stableLevyProcessMarginal_tail_zero (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (u : ℕ → ℝ≥0) (hu : Tendsto u atTop (𝓝 0)) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => stableLevyProcessMarginal α p hα hα2 hp0 hp1 (u n)
      {x : ℝ | ε ≤ |x|}) atTop (𝓝 0) := by
  let F : Set ℝ := {x | ε ≤ |x|}
  have hF : IsClosed F := isClosed_le continuous_const continuous_abs
  have h0 : (0 : ℝ) ∉ F := by simpa [F] using not_le.mpr hε
  have hfront : (0 : ℝ) ∉ frontier F := by
    intro hh
    exact h0 (hF.closure_eq ▸ frontier_subset_closure hh)
  have hnull : (Measure.dirac (0 : ℝ)) (frontier F) = 0 := by
    simp [Measure.dirac_apply,hfront]
  have hh := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    (stableLevyProcessMarginal_zero_sequence α p hα hα2 hp0 hp1 u hu) hnull
  simpa only [stableLevyProcessMarginalProbability,ProbabilityMeasure.coe_mk,F,Measure.coe_toProbabilityMeasure,Measure.dirac_apply,Set.indicator_of_notMem h0] using hh

theorem stableLevyCountableProcessLaw_right_stochastic_continuity (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (u : ℕ → ℝ≥0) (i : ℕ) (j : ℕ → ℕ)
    (hij : ∀ n, u i ≤ u (j n)) (hu : Tendsto (fun n => u (j n)) atTop (𝓝 (u i))) :
    TendstoInMeasure (stableLevyCountableProcessLaw α p hα hα2 hp0 hp1 u : Measure (ℕ → ℝ))
      (fun n x => x (j n)) atTop (fun x => x i) := by
  apply tendstoInMeasure_iff_dist.mpr
  intro ε hε
  have hd : Tendsto (fun n => u (j n)-u i) atTop (𝓝 0) := by
    simpa only [tsub_self] using hu.sub_const (u i)
  have hh := stableLevyProcessMarginal_tail_zero α p hα hα2 hp0 hp1 _ hd ε hε
  apply hh.congr'
  filter_upwards [] with n
  have hl := stableLevyCountableProcessLaw_sub α p hα hα2 hp0 hp1 u i (j n) (hij n)
  rw [← hl.map_eq,Measure.map_apply (by fun_prop) (isClosed_le continuous_const continuous_abs).measurableSet]
  congr 1

end ProSto.Basics
