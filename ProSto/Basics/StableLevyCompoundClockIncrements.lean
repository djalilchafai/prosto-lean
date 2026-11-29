import ProSto.Basics.StableLevyCompoundPoissonPathModel
import ProSto.Basics.StableLevyIndependentGroups
import ProSto.Poisson.PpsCharacterizationCountingIndependence
import ProSto.Poisson.PpsCharacterizationCountingIncrementLaw

/-! Actual independent Poisson clock increments inside the explicit
clock-times-marks compound model. The clock representation and laws are
proved accepted prerequisites, not extra compound-process contracts. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics
open ProSto.Poisson

theorem stableLevyCompoundPath_count_increment_hasLaw (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (rate : ℝ) (hr : 0 < rate) (s t : ℝ≥0) (hst : s ≤ t) :
    HasLaw (fun ω : StableLevyCompoundPathSample => sourcePoissonCount ω.1.val t-sourcePoissonCount ω.1.val s)
      (poissonMeasure (Real.toNNReal (rate*((t : ℝ)-(s : ℝ))))) (stableLevyCompoundPathInput μ rate) := by
  haveI := sourcePoissonGoodClockLaw_probability rate hr
  have hh := pps_counting_increment_poisson_law (sourcePoissonGoodClockLaw rate)
    (fun i w => w.val i) (fun i => (measurable_pi_apply i).comp measurable_subtype_coe)
    rate hr (sourcePoissonGoodClockLaw_coordinate_law rate hr) (sourcePoissonGoodClockLaw_independent rate hr) s t hst
  exact hh.fun_comp (measurePreserving_fst : MeasurePreserving Prod.fst
    (stableLevyCompoundPathInput μ rate) (sourcePoissonGoodClockLaw rate)).hasLaw

theorem stableLevyCompoundPath_count_increments_independent (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (rate : ℝ) (hr : 0 < rate) {k : ℕ} (u : Fin (k+1) → ℝ≥0) (hu : Monotone u) :
    iIndepFun (fun j : Fin k => fun ω : StableLevyCompoundPathSample =>
      sourcePoissonCount ω.1.val (u j.succ)-sourcePoissonCount ω.1.val (u j.castSucc))
      (stableLevyCompoundPathInput μ rate) := by
  haveI := sourcePoissonGoodClockLaw_probability rate hr
  haveI := stableLevyCompoundPathInput_probability μ rate hr
  have hc := pps_counting_increment_families_independent (sourcePoissonGoodClockLaw rate)
    (fun i w => w.val i) (fun i => (measurable_pi_apply i).comp measurable_subtype_coe)
    rate hr (sourcePoissonGoodClockLaw_coordinate_law rate hr) (sourcePoissonGoodClockLaw_independent rate hr) k u hu
  change iIndepFun (fun j : Fin k => fun w : SourcePoissonGoodClock =>
    sourcePoissonCount w.val (u j.succ)-sourcePoissonCount w.val (u j.castSucc)) (sourcePoissonGoodClockLaw rate) at hc
  exact stableLevy_independence_pullback (stableLevyCompoundPathInput μ rate) (sourcePoissonGoodClockLaw rate) Prod.fst
    (measurePreserving_fst : MeasurePreserving Prod.fst (stableLevyCompoundPathInput μ rate) (sourcePoissonGoodClockLaw rate))
    (fun (j : Fin k) (w : SourcePoissonGoodClock) => sourcePoissonCount w.val (u j.succ)-sourcePoissonCount w.val (u j.castSucc))
    (fun j => ((measurable_sourcePoissonCount _).comp measurable_subtype_coe).sub
      ((measurable_sourcePoissonCount _).comp measurable_subtype_coe)) hc

end ProSto.Basics
