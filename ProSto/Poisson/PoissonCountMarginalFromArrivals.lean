import ProSto.Poisson.PoissonArrivalCountCdfDifference
import ProSto.Poisson.PoissonGammaCdfIntegrationByParts
import Mathlib.Probability.Distributions.Poisson.Basic

/-!
# Source `stato` clause (iv), from the actual exponential waiting construction

The proof follows the printed order: original iid waits give Gamma arrival
laws by convolution; adjacent Gamma CDFs differ by the integration-by-parts
boundary term; the actual count atom is their difference. The zero-count
case uses the first exponential waiting time. No marginal/ODE contract is
assumed, and no packaged Poisson-process theorem is used.
-/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal
noncomputable section
namespace ProSto.Poisson

theorem sourcePoisson_count_zero_probability
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P)
    (t : ℝ) (ht : 0 ≤ t) :
    (P {ω | sourcePoissonCount (fun i => E i ω) t = 0}).toReal = Real.exp (-(rate*t)) := by
  have he : {ω | sourcePoissonCount (fun i => E i ω) t = 0} =ᵐ[P] {ω | t < E 0 ω} := by
    filter_upwards [sourcePoisson_clock_good_ae P E rate hr hlaw hind] with ω hw
    apply propext
    simpa [sourcePoissonArrival, ht] using
      sourcePoissonCount_eq_iff_bracket (fun i => E i ω) t ht hw.1 hw.2 0
  rw [measure_congr he]
  have hm : P {ω | t < E 0 ω} = expMeasure rate (Ioi t) := by
    rw [← (hlaw 0).map_eq, Measure.map_apply_of_aemeasurable (hlaw 0).aemeasurable measurableSet_Ioi]
    rfl
  rw [hm, ExponentialMeasureMemoryless.expMeasure_tail_formula rate hr t ht,
    ENNReal.toReal_ofReal (Real.exp_nonneg _)]
  simp only [neg_mul]

/-- The literal source Poisson atom formula, from Gamma arrivals and IBP. -/
theorem sourcePoisson_count_atom_probability
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i))
    (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P)
    (t : ℝ) (ht : 0 ≤ t) (m : ℕ) :
    (P {ω | sourcePoissonCount (fun i => E i ω) t = m}).toReal =
      Real.exp (-(rate*t)) * (rate*t)^m / (m.factorial : ℝ) := by
  cases m with
  | zero => simpa using sourcePoisson_count_zero_probability P E rate hr hlaw hind t ht
  | succ n =>
    rw [sourcePoisson_count_cdf_difference P E hE rate hr hlaw hind n t ht,
      poisson_gamma_cdf_successor rate hr n t ht]
    ring

/-- Actual count law, with no unexplained Poisson marginal input. -/
theorem sourcePoisson_count_has_poisson_law
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i))
    (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P)
    (t : ℝ) (ht : 0 ≤ t) :
    HasLaw (fun ω => sourcePoissonCount (fun i => E i ω) t)
      (poissonMeasure ⟨rate*t, mul_nonneg hr.le ht⟩) P := by
  let r : ℝ≥0 := ⟨rate*t, mul_nonneg hr.le ht⟩
  change HasLaw (fun ω => sourcePoissonCount (fun i => E i ω) t) (poissonMeasure r) P
  have hm : Measurable (fun ω => sourcePoissonCount (fun i => E i ω) t) :=
    (measurable_sourcePoissonCount t).comp (measurable_pi_iff.mpr hE)
  refine ⟨hm.aemeasurable, ?_⟩
  apply Measure.ext_of_singleton
  intro m
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top (poissonMeasure r) {m})).mp
  rw [Measure.map_apply hm (measurableSet_singleton m)]
  change (P {ω | sourcePoissonCount (fun i => E i ω) t = m}).toReal =
    (poissonMeasure r).real {m}
  rw [sourcePoisson_count_atom_probability P E hE rate hr hlaw hind t ht m,
    poissonMeasure_real_singleton r m]
  rfl

end ProSto.Poisson
