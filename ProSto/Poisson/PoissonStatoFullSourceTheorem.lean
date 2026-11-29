import ProSto.Poisson.PoissonArrivalConditionalOrderLaw
import ProSto.Poisson.PoissonOrderStatisticBoundaryCases

/-!
# Full source `stato`, structure of Poisson arrival times

`ch-poisson.tex:768–826`, all five clauses, from arbitrary-space measurable
iid exponential waits. The proof chain follows the printed triangular
change of variables, Gamma convolution, conditional density ratio,
Gamma-CDF integration by parts, and restriction of the joint density.

The source Gamma and nonempty joint-density statements are indexed by n+1.
The zero initial arrival is Dirac zero. Conditional STU at the next arrival
is a regular conditional kernel, identified almost everywhere and given by
the actual sorted-uniform law at every positive conditioning time. Count
conditioning at t=0 is meaningful only for the nonnull count-zero event;
positive counts there are explicitly proved null.
-/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Poisson

theorem poisson_stato_full_source
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i))
    (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P) :
    (∀ n : ℕ, P.map (fun ω (i : Fin (n+1)) =>
      sourcePoissonArrival (fun k => E k ω) (i.val+1)) =
        volume.withDensity (poissonArrivalOrderedDensity rate n)) ∧
    (∀ n : ℕ,
      HasLaw (fun ω => sourcePoissonArrival (fun k => E k ω) (n+1))
        (gammaMeasure ((n : ℝ)+1) rate) P ∧
      P.map (fun ω => sourcePoissonArrival (fun k => E k ω) (n+1)) =
        volume.withDensity (fun x => ENNReal.ofReal
          (if 0 < x then poissonArrivalGammaDensity rate n x else 0))) ∧
    (∀ n : ℕ,
      (condDistrib (fun ω (i : Fin n) => sourcePoissonArrival (fun k => E k ω) (i.val+1))
        (fun ω => sourcePoissonArrival (fun k => E k ω) (n+1)) P
          =ᵐ[gammaMeasure ((n : ℝ)+1) rate] poissonUniformOrderKernel n) ∧
      ∀ t : ℝ, 0 < t → poissonUniformOrderKernel n t = poissonUniformOrderStatisticLaw n t) ∧
    (∀ (t : ℝ) (ht : 0 ≤ t),
      HasLaw (fun ω => sourcePoissonCount (fun k => E k ω) t)
        (poissonMeasure ⟨rate*t, mul_nonneg hr.le ht⟩) P) ∧
    (∀ (n : ℕ) (t : ℝ), 0 ≤ t → (0 < t ∨ n = 0) →
      (ProbabilityTheory.cond P {ω | sourcePoissonCount (fun k => E k ω) t = n}).map
        (fun ω (i : Fin n) => sourcePoissonArrival (fun k => E k ω) (i.val+1)) =
          poissonUniformOrderStatisticLaw n t) ∧
    HasLaw (fun ω => sourcePoissonArrival (fun k => E k ω) 0) (Measure.dirac 0) P ∧
    (∀ n : ℕ, P {ω | sourcePoissonCount (fun k => E k ω) 0 = n+1} = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, sourcePoisson_initial_arrival_law P E, ?_⟩
  · exact sourcePoisson_arrival_vector_has_ordered_density P E hE rate hr hlaw hind
  · intro n
    exact ⟨sourcePoisson_arrival_gamma_law P E rate hr hlaw hind n,
      sourcePoisson_arrival_has_printed_gamma_density P E rate hr hlaw hind n⟩
  · intro n
    exact ⟨sourcePoisson_arrival_conditional_order_law P E hE rate hr hlaw hind n,
      poissonUniformOrderKernel_apply_pos n⟩
  · exact sourcePoisson_count_has_poisson_law P E hE rate hr hlaw hind
  · exact sourcePoisson_count_conditional_order_law_nonnull P E hE rate hr hlaw hind
  · exact sourcePoisson_positive_count_at_zero_null P E hE rate hr hlaw hind

end ProSto.Poisson
