import ProSto.Poisson.SourcePoissonInverseClockLimit
import ProSto.Poisson.ExponentialFiniteExpectation
import ProSto.Martingales.IIDStrongLawReverseSourceTheorem

/-! `pps-lgn-tlc`, the printed alternative proof: the source iid strong law
for actual exponential waits, followed by deterministic clock inversion. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal
noncomputable section
namespace ProSto.Poisson

theorem sourcePoisson_arrival_ratio_ae
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i))
    (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => sourcePoissonArrival (fun i => E i ω) n / (n : ℝ))
      atTop (𝓝 (1/rate)) := by
  have heq (i : ℕ) : IdentDistrib (E i) (E 0) P P :=
    (hlaw i).identDistrib (hlaw 0)
  have hi : Integrable (E 0) P := (hlaw 0).integrable (integrable_id_expMeasure hr)
  have hm : (∫ ω, E 0 ω ∂P) = 1/rate :=
    (hlaw 0).integral_eq.trans (integral_id_expMeasure hr)
  simpa only [sourcePoissonArrival, hm] using
    (ProSto.Martingales.iidStrongLaw_reverse_source E hE hind heq hi).1

theorem sourcePoisson_count_strongLaw
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i))
    (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P) :
    ∀ᵐ ω ∂P, Tendsto
      (fun t : ℝ≥0 => (sourcePoissonCount (fun i => E i ω) t : ℝ) / (t : ℝ))
      atTop (𝓝 rate) := by
  filter_upwards [sourcePoisson_clock_good_ae P E rate hr hlaw hind,
    sourcePoisson_arrival_ratio_ae P E hE rate hr hlaw hind] with ω hw hlim
  simpa only [one_div, inv_inv] using
    sourcePoissonCount_ratio_of_arrival_ratio _ hw.1 hw.2 (1/rate) (by positivity) hlim

end ProSto.Poisson
