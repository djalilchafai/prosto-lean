import ProSto.Basics.StableLevyCompoundPoissonPathModel
import ProSto.Poisson.PoissonBusParadoxCountVariance

/-! Actual first and second clock moments inside the compound model,
transported from the proved Poisson weights. No clock moment is assumed. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics
open ProSto.Poisson

theorem stableLevyCompoundPath_real_count_hasLaw (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (rate : ℝ) (hr : 0 < rate) (t : ℝ≥0) :
    HasLaw (fun ω : StableLevyCompoundPathSample => (sourcePoissonCount ω.1.val t : ℝ))
      (realPoissonUnitLaw ⟨rate*(t : ℝ),mul_nonneg hr.le t.property⟩) (stableLevyCompoundPathInput μ rate) := by
  have hc := stableLevyCompoundPath_count_law μ rate hr t
  have he : HasLaw (Nat.cast : ℕ → ℝ) (realPoissonUnitLaw ⟨rate*(t : ℝ),mul_nonneg hr.le t.property⟩)
      (poissonMeasure ⟨rate*(t : ℝ),mul_nonneg hr.le t.property⟩) := ⟨by fun_prop,rfl⟩
  exact he.fun_comp hc

theorem stableLevyCompoundPath_count_memLp_two (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (rate : ℝ) (hr : 0 < rate) (t : ℝ≥0) :
    MemLp (fun ω : StableLevyCompoundPathSample => (sourcePoissonCount ω.1.val t : ℝ)) 2 (stableLevyCompoundPathInput μ rate) := by
  apply (stableLevyCompoundPath_real_count_hasLaw μ rate hr t).memLp
  exact (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr
    (poissonBus_real_poisson_second _).1

theorem stableLevyCompoundPath_count_mean (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (rate : ℝ) (hr : 0 < rate) (t : ℝ≥0) :
    (∫ ω : StableLevyCompoundPathSample, (sourcePoissonCount ω.1.val t : ℝ) ∂stableLevyCompoundPathInput μ rate) = rate*(t : ℝ) :=
  (stableLevyCompoundPath_real_count_hasLaw μ rate hr t).integral_eq.trans (integral_id_realPoissonUnitLaw _)

theorem stableLevyCompoundPath_count_second (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (rate : ℝ) (hr : 0 < rate) (t : ℝ≥0) :
    (∫ ω : StableLevyCompoundPathSample, (sourcePoissonCount ω.1.val t : ℝ)^2 ∂stableLevyCompoundPathInput μ rate) =
      (rate*(t : ℝ))^2+rate*(t : ℝ) := by
  have hh := (stableLevyCompoundPath_real_count_hasLaw μ rate hr t).integral_comp
    (f := fun x : ℝ => x^2) (by fun_prop)
  exact hh.trans (poissonBus_real_poisson_second _).2

end ProSto.Basics
