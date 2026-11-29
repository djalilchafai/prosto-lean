import ProSto.Markov.SourceIrreducibleInvariantMeasureStructure
import ProSto.Markov.FiniteAndIidPositiveRecurrence

/-! Invariant probabilities and finite or infinite invariant measures in
the positive/null alternatives, French Markov chapter lines 1914–1949. -/
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] [DecidableEq E]

private theorem source_mass_as_atom_sum (μ : Measure E) : μ univ = ∑' z : E, μ {z} := by
  have h := congrArg (fun η : Measure E => η univ) (Measure.sum_smul_dirac μ)
  rw [Measure.sum_apply _ MeasurableSet.univ] at h
  simpa only [Measure.smul_apply,smul_eq_mul,measure_univ,mul_one] using h.symm

theorem positive_null_invariant_measure_dichotomy (K : E → E → ℝ≥0∞) (hr : ∀ z, ∑' y,K z y=1)
    (hi : ∀ u v, sourceKernelLeads K u v) (hc : CanonicalKernelRecurrent K hr) (x : E) :
    (∀ μ : Measure E, chapterInvariantMeasure K μ → μ=μ {x} • returnOccupationMeasure K hr x) ∧
    (((∀ y, chapterPositiveRecurrent K hr y) ∧
      (∀ μ : Measure E, chapterInvariantMeasure K μ → μ univ < ⊤) ∧
      (∃! π : Measure E, IsProbabilityMeasure π ∧ chapterInvariantMeasure K π) ∧
      (∀ π : Measure E, IsProbabilityMeasure π → chapterInvariantMeasure K π →
        ∀ y, π {y}=(canonicalMeanReturnTime K hr y)⁻¹)) ∨
     ((∀ y, chapterNullRecurrent K hr y) ∧
      (∀ μ : Measure E, chapterInvariantMeasure K μ → μ univ = ⊤) ∧
      (¬ ∃ π : Measure E, IsProbabilityMeasure π ∧ chapterInvariantMeasure K π) ∧ Infinite E)) := by
  have isRec (y : E) := (sourceStateRecurrent_iff_actual_return K hr y).mpr (hc y)
  refine ⟨fun μ hm => ((irreducible_recurrent_invariant_ray K hr hi hc x).2.1 μ hm).1,?_⟩
  rcases irreducible_recurrent_invariant_dichotomy K hr hi hc x with h|h
  · left
    refine ⟨fun y => ⟨isRec y,h.1 y⟩,fun μ hm => ?_,?_,fun π hp hm => h.2.2.2 _ hm.2.2 (probabilityMeasure_atom_sum π hp)⟩
    · rw [source_mass_as_atom_sum]
      exact h.2.2.1 _ hm.2.2 hm.2.1 (sourceMeasure_has_positive_atom μ hm.1)
    · obtain ⟨w,hw,hu⟩ := h.2.1
      let π : Measure E := Measure.sum (fun z => w z • Measure.dirac z)
      have atoms (y : E) : π {y}=w y := Measure.sum_smul_dirac_singleton
      have hp : IsProbabilityMeasure π := ⟨by rw [source_mass_as_atom_sum]; simpa only [atoms] using hw.2⟩
      letI := hp
      refine ⟨π,⟨hp,NeZero.ne _,fun y => measure_ne_top _ _,?_⟩,fun ν hν => ?_⟩
      · change ∀ y, (∑' z,K z y * π {z})=π {y}
        intro y; simpa only [atoms] using hw.1 y
      · have he := hu (fun z => ν {z}) ⟨hν.2.2.2,probabilityMeasure_atom_sum ν hν.1⟩
        exact Measure.ext_of_singleton (fun z => (congrFun he z).trans (atoms z).symm)
  · right
    refine ⟨fun y => ⟨isRec y,h.1 y⟩,fun μ hm => ?_,?_,h.2.2.2⟩
    · rw [source_mass_as_atom_sum]
      exact h.2.2.1 _ hm.2.2 hm.2.1 (sourceMeasure_has_positive_atom μ hm.1)
    · rintro ⟨π,hp,hm⟩
      exact h.2.1 ⟨_,hm.2.2,probabilityMeasure_atom_sum π hp⟩

theorem finite_and_infinite_positive_recurrence_examples :
    (∀ (K : E → E → ℝ≥0∞) (hr : ∀ z, ∑' y,K z y=1), (∀ u v, sourceKernelLeads K u v) →
      Finite E → ∀ y, chapterPositiveRecurrent K hr y) ∧
    (let K := iidProbabilityKernel geometricIidMass
     let hr := iidProbabilityKernel_row_sum geometricIidMass geometricIidMass_sum
     Infinite ℕ ∧ (∀ u v, sourceKernelLeads K u v) ∧ ∀ y, chapterPositiveRecurrent K hr y) := by
  constructor
  · intro K hr hi hE y
    letI := hE
    have h := finite_irreducible_positiveRecurrent K hr hi y
    exact ⟨(sourceStateRecurrent_iff_actual_return K hr y).mpr (h.1 y),h.2.1 y⟩
  · intro K hr
    have h := geometricIid_infinite_positiveRecurrent
    exact ⟨h.1,iidProbabilityKernel_irreducible _ geometricIidMass_pos,
      fun y => ⟨(sourceStateRecurrent_iff_actual_return K hr y).mpr (h.2.1 y),(h.2.2.1 y).1⟩⟩

theorem invariant_occupation_proportional_means (K : E → E → ℝ≥0∞) (hr : ∀ z, ∑' y,K z y=1)
    (hi : ∀ u v, sourceKernelLeads K u v) (hc : CanonicalKernelRecurrent K hr) (x y : E) :
    let R := returnOccupationMeasure K hr
    let T := canonicalMeanReturnTime K hr
    R x=(R x) {y} • R y ∧ (R x) univ=T x ∧ (R y) univ=T y ∧
    T x=(R x) {y} * T y ∧
    (chapterPositiveRecurrent K hr x ↔ chapterPositiveRecurrent K hr y) ∧
    (chapterNullRecurrent K hr x ↔ chapterNullRecurrent K hr y) ∧
    ∀ π : Measure E, IsProbabilityMeasure π → chapterInvariantMeasure K π →
      (∀ z, π {z}/π {x}=canonicalReturnOccupationWeight K hr x z) ∧
      π {x}=((R x) univ)⁻¹ ∧ π {x}=(T x)⁻¹ := by
  intro R T
  have isRec (z : E) := (sourceStateRecurrent_iff_actual_return K hr z).mpr (hc z)
  have atoms (z : E) := ((return_occupation_mass_and_invariance K hr z).2.2.2 hi).2 (isRec z)
  have mass (z : E) : (R z) univ=T z := by
    change (R z) univ = canonicalMeanReturnTime K hr z
    rw [source_mass_as_atom_sum,canonicalMeanReturnTime_eq_tsum]
    exact tsum_congr (atoms z).2
  refine ⟨((irreducible_recurrent_invariant_ray K hr hi hc y).2.1 _ (atoms x).1).1,
    mass x,mass y,?_,?_,?_,fun π hprob hπ => ?_⟩
  · rw [(atoms x).2 y]
    exact canonicalMeanReturnTime_proportional K hr hi x y (hc x) (hc y)
  · simpa only [chapterPositiveRecurrent,isRec,true_and] using canonicalMeanReturnTime_lt_top_iff K hr hi x y (hc x) (hc y)
  · simpa only [chapterNullRecurrent,isRec,true_and] using canonicalMeanReturnTime_eq_top_iff K hr hi x y (hc x) (hc y)
  · have he := (invariantProbability_eq_inv_meanReturnTime K hr _ hπ.2.2 (probabilityMeasure_atom_sum π hprob) hi x (hc x)).2
    exact ⟨invariant_ratio_eq_canonicalReturnOccupation_of_recurrent K hr _ hπ.2.2 hπ.2.1
      (sourceMeasure_has_positive_atom π hπ.1) hi x (hc x),by rw [mass x]; exact he,he⟩

theorem original_invariant_law_implies_positive_recurrence (K : E → E → ℝ≥0∞)
    (hr : ∀ z, ∑' y,K z y=1) (hi : ∀ u v, sourceKernelLeads K u v) (π : Measure E)
    [IsProbabilityMeasure π] (hπ : chapterInvariantMeasure K π) : ∀ y, chapterPositiveRecurrent K hr y :=
  archived_irreducible_invariant_law_positive_recurrence K hr hi π hπ

end ProSto.Markov
