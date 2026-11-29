import ProSto.Poisson.SourcePoissonCountingMap
import ProSto.Poisson.ExponentialClockSourceCumulative
import ProSto.Poisson.ExponentialMeasureMemoryless
import Mathlib.Probability.Independence.InfinitePi
set_option linter.style.haveILetI false

/-! Source `pps-markov-faible`: the actual iid exponential clock is strictly
positive and nonexplosive almost surely. These path properties are derived,
not left as interfaces on the final counting-process theorem. -/
open MeasureTheory ProbabilityTheory Filter Set
noncomputable section
namespace ProSto.Poisson

/-- Actual exponential waiting laws give strictly positive waits. -/
theorem sourcePoisson_wait_positive_ae
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ n, HasLaw (E n) (expMeasure rate) P) :
    ∀ᵐ ω ∂P, ∀ n, 0 < E n ω := by
  apply ae_all_iff.mpr
  intro n
  apply ((hlaw n).ae_iff (by fun_prop)).mpr
  rw [ae_iff]
  rw [show {a : ℝ | ¬ 0 < a} = Iic 0 by ext a; simp]
  haveI : IsProbabilityMeasure (expMeasure rate) := isProbabilityMeasure_expMeasure hr
  rw [← ofReal_cdf, cdf_expMeasure_eq hr]
  simp

/-- A common probability-one set supports the entire source counting path. -/
theorem sourcePoisson_clock_good_ae
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ n, HasLaw (E n) (expMeasure rate) P) (hind : iIndepFun E P) :
    ∀ᵐ ω ∂P, (∀ i, 0 < E i ω) ∧
      (∀ x : ℝ, ∃ n, x < sourcePoissonArrival (fun i => E i ω) n) := by
  filter_upwards [sourcePoisson_wait_positive_ae P E rate hr hlaw,
    exponentialClock_source_constant_rate_nonexplosion P E rate hr hlaw hind] with ω hp hu
  refine ⟨hp, ?_⟩
  intro x
  have he := hu.2.eventually (eventually_gt_atTop x)
  obtain ⟨n, hn⟩ := he.exists
  exact ⟨n, hn⟩

/-- The canonical iid construction has the actual infinite waiting-sequence law. -/
theorem sourcePoisson_iid_wait_sequence_law
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i))
    (rate : ℝ) (_hr : 0 < rate)
    (hlaw : ∀ n, HasLaw (E n) (expMeasure rate) P) (hind : iIndepFun E P) :
    HasLaw (fun ω i => E i ω) (Measure.infinitePi (fun _ : ℕ => expMeasure rate)) P := by
  haveI : IsProbabilityMeasure (expMeasure rate) := isProbabilityMeasure_expMeasure _hr
  exact hind.hasLaw_infinitePi hlaw (measurable_pi_iff.mpr hE).aemeasurable

end ProSto.Poisson
