import ProSto.Basics.SigmaFilterProbabilityBoundary
import ProSto.Basics.UniformFairBitsSimulationSource
import Mathlib.Analysis.Real.Cardinality

/-! Boundary to the posed simulation problem ch-rappels:69–75.
The actual target is the powerset of the reals with its small-or-cosmall sigma
algebra and actual zero/one law. This is not a claim that the source asserts
universal realizability; it explains why such an interpretation needs a domain. -/
open MeasureTheory ProbabilityTheory Filter Set Cardinal
open scoped ENNReal
attribute [local instance] Classical.propDecidable
noncomputable section
namespace ProSto.Basics
namespace ArbitraryTargetSimulationBoundary

abbrev Target := Set ℝ

def largeFilter : Filter Target :=
  Filter.cocardinal Target (Cardinal.isRegular_succ Cardinal.aleph0_le_continuum)

instance largeFilter_countable : CountableInterFilter largeFilter := by
  unfold largeFilter
  exact CardinalInterFilter.toCountableInterFilter _
    (lt_of_le_of_lt Cardinal.aleph0_le_continuum (Order.lt_succ _))

instance largeFilter_neBot : largeFilter.NeBot := by
  refine Filter.neBot_iff.mpr ?_
  intro h
  have he : (∅ : Set Target) ∈ largeFilter := by rw [h]; simp
  have hc : Cardinal.mk Target < Order.succ Cardinal.continuum := by
    simpa [largeFilter] using he
  have hge : Order.succ Cardinal.continuum ≤ Cardinal.mk Target := by
    rw [Cardinal.mk_set,Cardinal.mk_real]
    exact Order.succ_le_iff.mpr (Cardinal.cantor _)
  exact (not_lt_of_ge hge) hc

instance targetMeasurableSpace : MeasurableSpace Target :=
  sigmaFilterMeasurableSpace largeFilter

def targetLaw : Measure Target := sigmaFilterProbability largeFilter

instance targetLaw_probability : IsProbabilityMeasure targetLaw :=
  sigmaFilterProbability_probability largeFilter

theorem range_small (f : ℝ → Target) : (range f)ᶜ ∈ largeFilter := by
  change Cardinal.mk (((range f)ᶜ)ᶜ : Set Target) < Order.succ Cardinal.continuum
  rw [compl_compl]
  exact lt_of_le_of_lt (Cardinal.mk_range_le.trans_eq Cardinal.mk_real) (Order.lt_succ _)

theorem range_measurable (f : ℝ → Target) : MeasurableSet (range f) :=
  Or.inr (range_small f)

theorem targetLaw_range_zero (f : ℝ → Target) : targetLaw (range f) = 0 := by
  rw [targetLaw,sigmaFilterProbability_apply largeFilter _ (range_measurable f)]
  have hn : range f ∉ largeFilter := by
    intro h
    have he := Filter.inter_mem h (range_small f)
    rw [inter_compl_self] at he
    exact Filter.empty_notMem largeFilter he
  exact ite_eq_right hn

theorem no_real_input_law (P : Measure ℝ) [IsProbabilityMeasure P]
    (f : ℝ → Target) : ¬ HasLaw f targetLaw P := by
  intro hf
  have h := hf.map_eq
  have hp : P.map f (range f) = 1 := by
    rw [Measure.map_apply_of_aemeasurable hf.aemeasurable (range_measurable f)]
    simp
  rw [h,targetLaw_range_zero] at hp
  exact zero_ne_one hp

theorem not_uniform_simulable : ¬ UniformSimulable targetLaw := by
  rintro ⟨f,_,hf⟩
  exact no_real_input_law uniformUnitLaw f hf

theorem not_fair_bit_simulable : ¬ FairBitSimulable targetLaw := by
  intro h
  exact not_uniform_simulable ((uniform_fair_bits_closed_representation_equivalence targetLaw).mpr h)

end ArbitraryTargetSimulationBoundary
end ProSto.Basics
