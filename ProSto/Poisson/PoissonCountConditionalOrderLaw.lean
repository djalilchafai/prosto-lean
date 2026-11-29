import ProSto.Poisson.PoissonCountRestrictedOrderLaw
import ProSto.Poisson.PoissonCountOrderNormalization
import ProSto.Poisson.PoissonCountMarginalFromArrivals

/-! Source `stato` (v): the normalized conditional law is the actual law
of sorted iid uniforms. The count probability and normalization are derived
from original waits, rather than imposed as contracts. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Poisson

theorem sourcePoisson_count_conditional_order_law
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i))
    (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P)
    (n : ℕ) (t : ℝ) (ht : 0 < t) :
    (ProbabilityTheory.cond P {ω | sourcePoissonCount (fun k => E k ω) t = n}).map
      (fun ω (i : Fin n) => sourcePoissonArrival (fun k => E k ω) (i.val+1)) =
        poissonUniformOrderStatisticLaw n t := by
  have hY : Measurable (fun ω (i : Fin n) => sourcePoissonArrival (fun k => E k ω) (i.val+1)) :=
    Measurable.of_eval fun i => (measurable_sourcePoissonArrival _).comp (Measurable.of_eval hE)
  have hpa : P {ω | sourcePoissonCount (fun k => E k ω) t = n} =
      ENNReal.ofReal (Real.exp (-(rate*t)) * (rate*t)^n / (n.factorial : ℝ)) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top P _),
      sourcePoisson_count_atom_probability P E hE rate hr hlaw hind t ht.le n]
  rw [ProbabilityTheory.cond, Measure.map_smul _ hY.aemeasurable.restrict,
    sourcePoisson_count_restricted_order_law P E hE rate hr hlaw hind n t ht,
    smul_smul, hpa, poisson_count_order_normalization rate t hr ht n,
    poisson_uniform_order_statistic_density n t ht, poissonUniformOrderDensity,
    withDensity_indicator (poissonUniformSimplex_measurable n t), withDensity_const]

end ProSto.Poisson
