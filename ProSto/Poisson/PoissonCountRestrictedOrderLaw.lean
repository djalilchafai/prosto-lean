import ProSto.Poisson.PoissonCountArrivalCutEvent
import ProSto.Poisson.PoissonCountArrivalRestrictedDensity
import ProSto.Poisson.PoissonArrivalSplitDensity
import ProSto.Poisson.ExponentialMeasureMemoryless

/-! Source `stato` (v), before normalization: the actual arrival vector
restricted to the count event has constant density on the ordered simplex.
The final-arrival variable is integrated by its exponential survival tail. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Poisson

theorem sourcePoisson_count_restricted_order_law
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i))
    (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P)
    (n : ℕ) (t : ℝ) (ht : 0 < t) :
    (P.restrict {ω | sourcePoissonCount (fun k => E k ω) t = n}).map
      (fun ω (i : Fin n) => sourcePoissonArrival (fun k => E k ω) (i.val+1)) =
        (ENNReal.ofReal (Real.exp (-rate*t)) * ENNReal.ofReal (rate^n)) •
          volume.restrict (poissonUniformSimplex n t) := by
  let Z := fun ω => (sourcePoissonArrival (fun k => E k ω) (n+1),
    fun i : Fin n => sourcePoissonArrival (fun k => E k ω) (i.val+1))
  have hZ : Measurable Z := ((measurable_sourcePoissonArrival _).comp
    (Measurable.of_eval hE)).prodMk (Measurable.of_eval fun i =>
      (measurable_sourcePoissonArrival _).comp (Measurable.of_eval hE))
  have he := sourcePoisson_count_event_arrival_cut P E rate hr hlaw hind n t ht.le
  rw [Measure.restrict_congr_set he]
  change (P.restrict (Z ⁻¹' poissonCountArrivalCut n t)).map (Prod.snd ∘ Z) = _
  rw [← Measure.map_map measurable_snd hZ,
    ← Measure.restrict_map hZ (poissonCountArrivalCut_measurable n t)]
  have hj := sourcePoisson_arrival_split_density P E hE rate hr hlaw hind n
  change P.map Z = _ at hj
  rw [hj, poisson_count_arrival_restricted_density rate hr n t ht, Measure.map_snd_prod]
  simp only [Measure.restrict_apply_univ]
  rw [ExponentialMeasureMemoryless.expMeasure_tail_formula rate hr t ht.le, smul_smul]

end ProSto.Poisson
