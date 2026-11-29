import ProSto.Basics.StableLevyM1OriginalHorizonPolygonBound

/-! The actual capped final-increment expectation tends to zero under
only normalization divergence and the actual bounded canonical centering.
No first or higher moment is required. -/
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

def stableLevyM1CappedIncrement (μ : Measure ℝ) (a : ℕ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  min 1 |x/a n-stableDomainContinuousCenteringMean μ a n|

def stableLevyM1CappedIncrementMean (μ : Measure ℝ) (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∫ x,stableLevyM1CappedIncrement μ a n x ∂μ

theorem stableLevyM1CappedIncrement_nonneg (μ : Measure ℝ) (a : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    0 ≤ stableLevyM1CappedIncrement μ a n x := le_min (by norm_num) (abs_nonneg _)

theorem stableLevyM1CappedIncrement_measurable (μ : Measure ℝ) (a : ℕ → ℝ) (n : ℕ) :
    Measurable (stableLevyM1CappedIncrement μ a n) := by unfold stableLevyM1CappedIncrement;fun_prop

theorem stableLevyM1CappedIncrement_integrable (μ : Measure ℝ) [IsProbabilityMeasure μ] (a : ℕ → ℝ) (n : ℕ) :
    Integrable (stableLevyM1CappedIncrement μ a n) μ :=
  Integrable.mono' (integrable_const (1 : ℝ)) (stableLevyM1CappedIncrement_measurable μ a n).aestronglyMeasurable
    (Eventually.of_forall (fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (stableLevyM1CappedIncrement_nonneg μ a n x)]
      exact min_le_left _ _))

theorem stableLevyM1CappedIncrementMean_tendsto_zero (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (a : ℕ → ℝ) (ha : Tendsto a atTop atTop) : Tendsto (stableLevyM1CappedIncrementMean μ a) atTop (𝓝 0) := by
  have hc := stableDomainContinuousCenteringMean_tendsto_zero μ a ha
  have hp (x : ℝ) : Tendsto (fun n => stableLevyM1CappedIncrement μ a n x) atTop (𝓝 0) := by
    have hd := ((tendsto_const_nhds.div_atTop ha : Tendsto (fun n => x/a n) atTop (𝓝 0)).sub hc).abs
    simpa only [stableLevyM1CappedIncrement,sub_self,abs_zero,min_eq_right (by norm_num : (0 : ℝ) ≤ 1)] using
      (tendsto_const_nhds (x := (1 : ℝ))).min hd
  have hh := tendsto_integral_of_dominated_convergence (fun _ : ℝ => (1 : ℝ))
    (fun n => (stableLevyM1CappedIncrement_integrable μ a n).aestronglyMeasurable)
    (integrable_const 1 : Integrable (fun _ : ℝ => (1 : ℝ)) μ)
    (fun n => Eventually.of_forall (fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (stableLevyM1CappedIncrement_nonneg μ a n x)]
      exact min_le_left _ _)) (Eventually.of_forall hp)
  change Tendsto (fun n => ∫ x,stableLevyM1CappedIncrement μ a n x ∂μ) atTop (𝓝 0)
  simpa only [integral_zero] using hh

theorem stableLevyM1CappedIncrementMean_nonneg (μ : Measure ℝ) (a : ℕ → ℝ) (n : ℕ) :
    0 ≤ stableLevyM1CappedIncrementMean μ a n := integral_nonneg (stableLevyM1CappedIncrement_nonneg μ a n)

theorem stableLevyM1OriginalLastIncrement_integral {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hl : ∀ k,HasLaw (X k) μ P) (a : ℕ → ℝ) (n : ℕ) (H : ℝ≥0) :
    (∫ ω,min 1 |stableLevyM1OriginalLastIncrement X μ a n H ω| ∂P) = stableLevyM1CappedIncrementMean μ a n :=
  (hl (ProSto.Brownian.donskerFloorClock n H)).integral_comp (stableLevyM1CappedIncrement_measurable μ a n).aestronglyMeasurable

end ProSto.Basics
