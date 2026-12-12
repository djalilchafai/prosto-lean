import ProSto.Poisson.SourcePoissonCanonicalClock
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Probability.Independence.InfinitePi

/-! A nonvacuous original iid exponential model whose every sample is a
positive nonexplosive clock. It is the canonical infinite product restricted
to its measurable probability-one good-clock subtype. This supports exact
natural-filtration arrival-time probes without completing the filtration. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace ProSto.Poisson

def sourcePoissonGoodClockSet : Set (ℕ → ℝ) :=
  {w | (∀ i, 0 < w i) ∧ ∀ x : ℝ, ∃ n, x < sourcePoissonArrival w n}

theorem sourcePoissonGoodClockSet_measurable : MeasurableSet sourcePoissonGoodClockSet := by
  have he : sourcePoissonGoodClockSet =
      {w | (∀ i, 0 < w i) ∧ ∀ k : ℕ, ∃ n, (k : ℝ) < sourcePoissonArrival w n} := by
    ext w
    constructor
    · exact fun h => ⟨h.1, fun k => h.2 k⟩
    · rintro ⟨hp, hu⟩
      refine ⟨hp, fun x => ?_⟩
      obtain ⟨k, hk⟩ := exists_nat_gt x
      obtain ⟨n, hn⟩ := hu k
      exact ⟨n, hk.trans hn⟩
  rw [he, Set.ofPred_and]
  apply MeasurableSet.inter
  · change MeasurableSet {w : ℕ → ℝ | ∀ i, 0 < w i}
    simp only [← Set.iInter_ofPred]
    exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (measurable_pi_apply i)
  · change MeasurableSet {w : ℕ → ℝ | ∀ k : ℕ, ∃ n, (k : ℝ) < sourcePoissonArrival w n}
    simp only [← Set.iInter_ofPred, ← Set.iUnion_ofPred]
    exact MeasurableSet.iInter fun k => MeasurableSet.iUnion fun n =>
      measurableSet_lt measurable_const (measurable_sourcePoissonArrival n)

abbrev SourcePoissonGoodClock := sourcePoissonGoodClockSet

def sourcePoissonGoodClockLaw (rate : ℝ) : Measure SourcePoissonGoodClock :=
  (sourcePoissonWaitLaw rate).comap ((↑) : SourcePoissonGoodClock → (ℕ → ℝ))

theorem sourcePoissonGoodClockLaw_map (rate : ℝ) (hr : 0 < rate) :
    (sourcePoissonGoodClockLaw rate).map ((↑) : SourcePoissonGoodClock → (ℕ → ℝ)) =
      sourcePoissonWaitLaw rate := by
  rw [sourcePoissonGoodClockLaw, map_comap_subtypeVal sourcePoissonGoodClockSet_measurable]
  exact Measure.restrict_eq_self_of_ae_mem (sourcePoissonWaitLaw_good_ae rate hr)

theorem sourcePoissonGoodClockLaw_probability (rate : ℝ) (hr : 0 < rate) :
    IsProbabilityMeasure (sourcePoissonGoodClockLaw rate) := by
  let : IsProbabilityMeasure ((sourcePoissonGoodClockLaw rate).map
      ((↑) : SourcePoissonGoodClock → (ℕ → ℝ))) := by
    rw [sourcePoissonGoodClockLaw_map rate hr]
    exact sourcePoissonWaitLaw_isProbability rate hr
  exact Measure.isProbabilityMeasure_of_map measurable_subtypeVal.aemeasurable

theorem sourcePoissonGoodClockLaw_coordinate_law (rate : ℝ) (hr : 0 < rate) (i : ℕ) :
    HasLaw (fun w : SourcePoissonGoodClock => w.val i) (expMeasure rate) (sourcePoissonGoodClockLaw rate) := by
  have hp : HasLaw ((↑) : SourcePoissonGoodClock → (ℕ → ℝ)) (sourcePoissonWaitLaw rate)
      (sourcePoissonGoodClockLaw rate) :=
    ⟨measurable_subtypeVal.aemeasurable, sourcePoissonGoodClockLaw_map rate hr⟩
  exact (sourcePoissonWaitLaw_coordinate_law rate hr i).fun_comp hp

theorem sourcePoissonGoodClockLaw_independent (rate : ℝ) (hr : 0 < rate) :
    iIndepFun (fun i (w : SourcePoissonGoodClock) => w.val i) (sourcePoissonGoodClockLaw rate) := by
  let : IsProbabilityMeasure (sourcePoissonGoodClockLaw rate) := sourcePoissonGoodClockLaw_probability rate hr
  apply (iIndepFun_iff_map_fun_eq_infinitePi_map₀'
    (fun i => (sourcePoissonGoodClockLaw_coordinate_law rate hr i).aemeasurable)).mpr
  change (sourcePoissonGoodClockLaw rate).map ((↑) : SourcePoissonGoodClock → (ℕ → ℝ)) = _
  rw [sourcePoissonGoodClockLaw_map rate hr]
  simp_rw [(sourcePoissonGoodClockLaw_coordinate_law rate hr _).map_eq]
  rfl

end ProSto.Poisson
