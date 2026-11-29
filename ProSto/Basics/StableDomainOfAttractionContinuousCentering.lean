import ProSto.Basics.StableLevyCompensationDrift
import ProSto.Basics.StableDomainOfAttractionCenteringSquare
import ProSto.Basics.StableDomainOfAttractionScaledSecondMoment

/-! Actual original-law continuous compensation and its relation to
truncated centering. Ordinary first moments are never required. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
noncomputable section
namespace ProSto.Basics

def stableDomainContinuousCenteringMean (μ : Measure ℝ) (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∫ x, stableLevyContinuousTruncation (x/a n) ∂μ

def stableDomainCompensationDifferenceMean (μ : Measure ℝ) (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∫ x, stableLevyCompensationDifference (x/a n) ∂μ

theorem stableDomainContinuousCentering_integrable (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (A : ℝ) : Integrable (fun x : ℝ => stableLevyContinuousTruncation (x/A)) μ := by
  apply (integrable_const (1 : ℝ)).mono'
    (stableLevyContinuousTruncation_continuous.measurable.comp (measurable_id.div_const A)).aestronglyMeasurable
  exact Eventually.of_forall (fun x => stableLevyContinuousTruncation_abs_le_one (x/A))

theorem stableDomainCompensationDifference_integrable (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (A : ℝ) : Integrable (fun x : ℝ => stableLevyCompensationDifference (x/A)) μ := by
  apply (integrable_const (2 : ℝ)).mono'
    (stableLevyCompensationDifference_measurable.comp (measurable_id.div_const A)).aestronglyMeasurable
  exact Eventually.of_forall (fun x => stableLevyCompensationDifference_abs_bound (x/A))

theorem stableDomainContinuousCenteringMean_identity (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (a : ℕ → ℝ) (n : ℕ) (hn : 0 < a n) :
    stableDomainContinuousCenteringMean μ a n = stableDomainTruncatedMean μ (a n)/a n-
      stableDomainCompensationDifferenceMean μ a n := by
  have hT : Integrable (fun x : ℝ => stableDomainTruncate 1 (x/a n)) μ := by
    apply (integrable_const (1 : ℝ)).mono'
      ((stableDomainTruncate_measurable 1).comp (measurable_id.div_const _)).aestronglyMeasurable
    exact Eventually.of_forall (fun x => stableDomainTruncate_bound 1 (by norm_num) (x/a n))
  have he : (fun x : ℝ => stableLevyContinuousTruncation (x/a n)) =
      fun x => stableDomainTruncate 1 (x/a n)-stableLevyCompensationDifference (x/a n) := by
    funext x
    unfold stableLevyCompensationDifference
    ring
  rw [stableDomainContinuousCenteringMean,he,integral_sub hT
    (stableDomainCompensationDifference_integrable μ (a n))]
  simp_rw [stableDomainTruncate_div 1 (a n) _ hn,one_mul]
  rw [integral_div]
  rfl

theorem stableDomainContinuousCenteringMean_tendsto_zero (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (a : ℕ → ℝ) (ha : Tendsto a atTop atTop) :
    Tendsto (stableDomainContinuousCenteringMean μ a) atTop (𝓝 0) := by
  have hh := tendsto_integral_of_dominated_convergence (fun _ : ℝ => (1 : ℝ))
    (fun n => (stableDomainContinuousCentering_integrable μ (a n)).aestronglyMeasurable)
    (integrable_const 1)
    (fun n => Eventually.of_forall (fun x => stableLevyContinuousTruncation_abs_le_one (x/a n)))
    (Eventually.of_forall (fun x =>
      (stableLevyContinuousTruncation_continuous.tendsto 0).comp
        (tendsto_const_nhds.div_atTop ha : Tendsto (fun n => x/a n) atTop (𝓝 0))))
  have hz : stableLevyContinuousTruncation 0 = 0 := by
    simp [stableLevyContinuousTruncation]
  change Tendsto (fun n => ∫ x, stableLevyContinuousTruncation (x/a n) ∂μ) atTop (𝓝 0)
  simpa only [hz,integral_zero] using hh

end ProSto.Basics
