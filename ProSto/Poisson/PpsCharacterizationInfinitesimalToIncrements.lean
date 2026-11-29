import ProSto.Poisson.PpsCharacterizationSourceClauses

/-! Source `pps-carac` (iii) ⇒ (ii): the printed uniform finite-convolution,
right/left quotient, and integrating-factor ODE chain is applied to every
actual shifted process. Actual singleton probabilities give genuine Poisson
increment laws; no stationarity or marginal law is an extra hypothesis. -/
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
namespace ProSto.Poisson

theorem pps_source_infinitesimal_implies_poisson_increments
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → ℝ → ℕ) (rate : ℝ) (hr : 0 < rate)
    (hN : ∀ t : ℝ, 0 ≤ t → Measurable (fun ω => N ω t))
    (hmono : ∀ᵐ ω ∂P, ∀ s t : ℝ, 0 ≤ s → s ≤ t → N ω s ≤ N ω t)
    (hIII : PpsSourceInfinitesimalBernoulli P N rate) :
    PpsSourcePoissonIncrements P N rate := by
  refine ⟨hIII.1, fun s t hs hst => ?_⟩
  let r : ℝ≥0 := Real.toNNReal (rate*(t-s))
  have hduration : 0 ≤ t-s := sub_nonneg.mpr hst
  have hrreal : (r : ℝ) = rate*(t-s) := Real.coe_toNNReal _ (mul_nonneg hr.le hduration)
  have hf : Measurable (fun ω => N ω t - N ω s) := (hN t (hs.trans hst)).sub (hN s hs)
  change HasLaw (fun ω => N ω t - N ω s) (poissonMeasure r) P
  refine ⟨hf.aemeasurable, ?_⟩
  apply Measure.ext_of_singleton
  intro k
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  rw [Measure.map_apply hf (measurableSet_singleton k)]
  change (P {ω | N ω t - N ω s = k}).toReal = (poissonMeasure r).real {k}
  rw [poissonMeasure_real_singleton, hrreal]
  have h := pps_shifted_count_marginal_law P N rate s (t-s) hs hduration hN hmono hIII.1 hIII.2 k
  simpa only [ppsShiftedCount, show s+(t-s)=t by ring, neg_mul] using h

end ProSto.Poisson
