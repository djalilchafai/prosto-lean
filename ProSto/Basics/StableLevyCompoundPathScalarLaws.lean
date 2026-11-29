import ProSto.Basics.StableLevyCompoundPathIncrementLaws
import ProSto.Poisson.SourcePoissonNaturalPast

/-! Scalar stationary increment laws and the actual pointwise zero start
of the compound model, including equal observation times. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics
open ProSto.Poisson

theorem stableLevyCompoundPath_sub_hasLaw (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (rate : ℝ) (hr : 0 < rate) (s t : ℝ≥0) (hst : s ≤ t) :
    HasLaw (fun ω : StableLevyCompoundPathSample => stableLevyCompoundPath ω t-stableLevyCompoundPath ω s)
      (stableLevyCompoundPoissonLaw μ (Real.toNNReal (rate*((t : ℝ)-(s : ℝ))))) (stableLevyCompoundPathInput μ rate) := by
  let u : Fin 2 → ℝ≥0 := ![s,t]
  have hu : Monotone u := Fin.monotone_iff_le_succ.mpr (by
    intro i
    have hi : i = 0 := Fin.eq_zero i
    subst i
    exact hst)
  let ν := fun j : Fin 1 => stableLevyCompoundPoissonLaw μ
    (Real.toNNReal (rate*((u j.succ : ℝ)-(u j.castSucc : ℝ))))
  have hl := stableLevyCompoundPath_increment_vector_hasLaw μ rate hr u hu
  have he : HasLaw (fun z : Fin 1 → ℝ => z 0) (ν 0) (Measure.pi ν) := (measurePreserving_eval ν 0).hasLaw
  have hh := he.fun_comp hl
  change HasLaw (fun ω : StableLevyCompoundPathSample => stableLevyCompoundPath ω t-stableLevyCompoundPath ω s)
    (stableLevyCompoundPoissonLaw μ (Real.toNNReal (rate*((t : ℝ)-(s : ℝ))))) (stableLevyCompoundPathInput μ rate) at hh
  exact hh

theorem stableLevyCompoundPath_zero (ω : StableLevyCompoundPathSample) : stableLevyCompoundPath ω 0 = 0 := by
  unfold stableLevyCompoundPath
  rw [show sourcePoissonCount ω.1.val (0 : ℝ≥0) = 0 from sourcePoissonCount_zero ω.1.val ω.1.property.1 ω.1.property.2]
  exact Finset.sum_range_zero _

end ProSto.Basics
