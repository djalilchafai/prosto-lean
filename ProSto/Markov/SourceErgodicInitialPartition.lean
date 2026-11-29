import ProSto.Markov.SourceConditioningAtInitialState
import ProSto.Markov.CanonicalInitialRestrictionAndPowers

/-! Initial-state conditioning and the countable union of the full-measure fibers. -/
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {Ω E : Type*} [MeasurableSpace Ω] [Countable E] [MeasurableSpace E]
  [MeasurableSingletonClass E] [DecidableEq E]

/-- For every x the restricted path law is the corresponding weighted
point-start law, and ordinary conditional probability gives the latter at
every positive atom of the initial distribution. -/
theorem ergodic_initial_fiber_path_law (S : SourceMarkovProcess Ω E) (x : E) :
    (S.measure.map S.trajectory).restrict {w | w 0=x} =
      S.initialLaw x • (canonicalSourceLawFrom S.transition S.transition_row_sum x).measure ∧
    (0 < S.initialLaw x → (sourceInitialCondition S x).map S.trajectory =
      (canonicalSourceLawFrom S.transition S.transition_row_sum x).measure) := by
  refine ⟨?_,sourceInitialCondition_trajectory_law S x⟩
  rw [sourceMarkovProcess_map_eq_canonical S x]
  exact canonicalSourceLaw_restrict_initial _ _ _ _ x x

/-- The union of the full-probability events on their own initial fibers has
probability one. Events can be arbitrary measurable events of the original space. -/
theorem ergodic_initial_fiber_union (S : SourceMarkovProcess Ω E) (A : E → Set Ω)
    (hm : ∀ x, MeasurableSet (A x))
    (hprob : ∀ x, 0 < S.initialLaw x → sourceInitialCondition S x (A x) = 1) :
    S.measure (⋃ x : E, {ω | S.trajectory ω 0=x} ∩ A x) = 1 := by
  let _ := S.probability
  have mf (x : E) : MeasurableSet {ω | S.trajectory ω 0=x} :=
    (measurableSet_singleton x).preimage (sourceMarkovProcess_coordinate_measurable S 0)
  apply (mem_ae_iff_prob_eq_one (MeasurableSet.iUnion (fun x => (mf x).inter (hm x)))).mp
  have hgood (x : E) : ∀ᵐ ω ∂S.measure, S.trajectory ω 0=x → ω∈A x := by
    rw [ae_iff]
    have eq : {ω | ¬ (S.trajectory ω 0=x → ω∈A x)} =
        {ω | S.trajectory ω 0=x} ∩ (A x)ᶜ := by ext; simp
    rw [eq]
    by_cases hz : S.initialLaw x=0
    · exact measure_mono_null inter_subset_left ((S.initial_atom x).trans hz)
    · have hp := (source_initial_conditional_probability_expectation (V:=ℝ) S x (pos_iff_ne_zero.mpr hz))
      let _ := hp.1
      have hzero := (prob_compl_eq_zero_iff (hm x)).mpr (hprob x (pos_iff_ne_zero.mpr hz))
      rw [hp.2.1] at hzero
      exact (ENNReal.div_eq_zero_iff.mp hzero).resolve_right ((S.initial_atom x) ▸ measure_ne_top _ _)
  filter_upwards [ae_all_iff.mpr hgood] with ω hω
  exact Set.mem_iUnion.mpr ⟨S.trajectory ω 0,rfl,hω _ rfl⟩

end ProSto.Markov
