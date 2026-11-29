import ProSto.Markov.InvariantMeasureReturnReward
import ProSto.Markov.SourceReturnOccupationMassBalance
import ProSto.Markov.SourceInvariantConeConvexity
import ProSto.Markov.SourcePositiveAndNullExamples

/-! The irreducible-kernel invariant measure theorem, excluding the separate
three transient examples, in the French chapter, lines 1819–1844. -/
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] [DecidableEq E]

theorem irreducible_measure_positive_and_dominates (K : E → E → ℝ≥0∞) (hr : ∀ x, ∑' y,K x y=1)
    (hi : ∀ u v, sourceKernelLeads K u v) (μ : Measure E) (hm : chapterInvariantMeasure K μ) :
    (∀ y : E, 0<μ {y}) ∧ ∀ x y : E, canonicalReturnOccupationWeight K hr x y ≤ μ {y}/μ {x} := by
  have hp := sourceMeasure_has_positive_atom μ hm.1
  exact ⟨invariantENNWeight_pos_of_irreducible K _ hm.2.2 hp hi,
    canonicalReturnOccupation_le_invariant_ratio K hr _ hm.2.2 hm.2.1 hp hi⟩

theorem irreducible_transient_recurrent_measure_alternatives (K : E → E → ℝ≥0∞)
    (hr : ∀ x, ∑' y,K x y=1) (hi : ∀ u v, sourceKernelLeads K u v) (x : E) :
    (CanonicalKernelTransient K hr ∨ CanonicalKernelRecurrent K hr) ∧
    ¬(CanonicalKernelTransient K hr ∧ CanonicalKernelRecurrent K hr) ∧
    (CanonicalKernelTransient K hr →
      (∀ μ : Measure E, chapterInvariantMeasure K μ → μ univ=⊤) ∧ Infinite E ∧
      ¬ ∃ μ : Measure E, IsProbabilityMeasure μ ∧ chapterInvariantMeasure K μ) := by
  have h := irreducible_recurrent_or_transient K hr hi x
  refine ⟨h.1.symm,fun hp => h.2 hp.symm,fun ht => ?_⟩
  obtain ⟨hm,_,inf⟩ := irreducible_transient_invariant_measures K hr hi ht x
  have mass (μ : Measure E) (hμ : chapterInvariantMeasure K μ) : μ univ=⊤ := by
    have hu := congrArg (fun η : Measure E => η univ) (Measure.sum_smul_dirac μ)
    rw [Measure.sum_apply _ MeasurableSet.univ] at hu
    simp only [Measure.smul_apply,smul_eq_mul,measure_univ,mul_one] at hu
    exact hu.symm.trans (hm _ hμ.2.2 (sourceMeasure_has_positive_atom μ hμ.1))
  exact ⟨mass,inf,fun ⟨μ,hp,hi⟩ => ENNReal.one_ne_top (hp.measure_univ.symm.trans (mass μ hi))⟩

theorem irreducible_recurrent_invariant_ray (K : E → E → ℝ≥0∞)
    (hr : ∀ x, ∑' y,K x y=1) (hi : ∀ u v, sourceKernelLeads K u v)
    (hc : CanonicalKernelRecurrent K hr) (x : E) :
    let R := returnOccupationMeasure K hr x
    let v := canonicalReturnOccupationWeight K hr x
    let C : Set (E → ℝ) := {f | ∃ μ : Measure E, chapterInvariantMeasure K μ ∧ ∀ y, f y=(μ {y}).toReal}
    chapterInvariantMeasure K R ∧
      (∀ μ : Measure E, chapterInvariantMeasure K μ →
        μ=μ {x} • R ∧ ∀ y, μ {y}=μ {x}*v y) ∧
      (∀ y, v y*canonicalReturnOccupationWeight K hr y x=1) ∧
      Module.finrank ℝ (Submodule.span ℝ C)=1 := by
  intro R v C
  have hrx := (sourceStateRecurrent_iff_actual_return K hr x).mpr (hc x)
  obtain ⟨hR,atoms⟩ := (return_occupation_mass_and_invariance K hr x).2.2.2 hi |>.2 hrx
  have ray (μ : Measure E) (hm : chapterInvariantMeasure K μ) : μ=μ {x} • R ∧ ∀ y, μ {y}=μ {x}*v y := by
    have he := invariantWeight_eq_scaled_canonicalReturnOccupation K hr (fun y => μ {y}) hm.2.2 hm.2.1
      (sourceMeasure_has_positive_atom μ hm.1) hi x (hc x)
    refine ⟨Measure.ext_of_singleton fun y => ?_,he⟩
    change μ {y}=μ {x}*R {y}
    exact (he y).trans (congrArg (μ {x} * ·) (atoms y).symm)
  let f := fun y => (v y).toReal
  have hx : v x=1 := sourceChain_meanVisits_self _ x (canonicalSourceLawFrom_initial_self K hr x)
  have hne : f≠0 := by intro he; have hz := congrFun he x; simpa [f,hx] using hz
  have hspan : Submodule.span ℝ C=Submodule.span ℝ ({f} : Set (E → ℝ)) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro g ⟨μ,hm,hg⟩
      have he : g = (μ {x}).toReal • f := by
        funext y; rw [hg,(ray μ hm).2 y,ENNReal.toReal_mul]; rfl
      exact he ▸ Submodule.smul_mem _ _ (Submodule.subset_span (mem_singleton f))
    · apply Submodule.span_mono; apply singleton_subset_iff.mpr
      exact ⟨R,hR,fun y => congrArg ENNReal.toReal (atoms y).symm⟩
  refine ⟨hR,ray,fun y => canonicalReturnOccupation_reciprocal K hr hi x y (hc x) (hc y),?_⟩
  rw [hspan]; exact finrank_span_singleton hne

theorem archived_irreducible_invariant_law_positive_recurrence (K : E → E → ℝ≥0∞)
    (hr : ∀ x, ∑' y,K x y=1) (hi : ∀ u v, sourceKernelLeads K u v)
    (μ : Measure E) [IsProbabilityMeasure μ] (hm : chapterInvariantMeasure K μ) :
    ∀ x, chapterPositiveRecurrent K hr x := by
  have h := irreducible_invariantProbability_positiveRecurrent K hr _ hm.2.2 (probabilityMeasure_atom_sum μ inferInstance) hi
  exact fun x => ⟨(sourceStateRecurrent_iff_actual_return K hr x).mpr (h.1 x),(h.2 x).1⟩

end ProSto.Markov
