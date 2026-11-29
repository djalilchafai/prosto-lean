import ProSto.Markov.SourceFiniteInvariantTransientStates
import ProSto.Markov.FiniteSourceClassRestriction
import ProSto.Markov.SourceLatticeWalkTransition
import Mathlib.MeasureTheory.Measure.Count

/-! Counting measure on the simple cubic lattice and the effect of an
accessible absorbing cemetery state, French archived lines 1903–1910. -/
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Markov

theorem cubic_walk_counting_invariant :
    let E := Fin 3 → ℤ
    let K := fun x y : E => latticeWalkStepKernel 3 (by decide) x {y}
    chapterInvariantMeasure K Measure.count ∧ (∀ x : E, Measure.count {x}=1) ∧
    Measure.count (univ : Set E)=⊤ := by
  intro E K
  have symm (x y : E) : K x y = K y x := by
    change latticeWalkStepKernel 3 _ x {y} = latticeWalkStepKernel 3 _ y {x}
    rw [latticeWalkStepKernel_atom,latticeWalkStepKernel_atom]
    have h (i : Fin 3) : (x i-y i).natAbs=(y i-x i).natAbs := by
      rw [← Int.natAbs_neg (x i-y i),neg_sub]
    simp_rw [h]
  have mass : Measure.count (univ : Set E)=⊤ := Measure.count_apply_infinite infinite_univ
  refine ⟨⟨?_,fun x => (Measure.count_singleton x).trans_ne ENNReal.one_ne_top,fun y => ?_⟩,
    Measure.count_singleton,mass⟩
  · intro hz; simp [hz] at mass
  · simp only [Measure.count_singleton,mul_one]
    rw [show (fun z => K z y) = K y from funext (fun z => symm z y)]
    exact probabilityMeasure_atom_sum _ ((latticeWalkStepKernel_markov 3 (by decide)).isProbabilityMeasure y)

theorem accessible_absorbing_cemetery_unique_law {E : Type*} [Countable E] [MeasurableSpace E]
    [MeasurableSingletonClass E] [DecidableEq E] (K : E → E → ℝ≥0∞) (hr : ∀ z, ∑' y,K z y=1)
    (c z : E) (hz : z ≠ c) (habs : K c c=1) (haccess : ∀ y ≠ c, sourceKernelLeads K y c) :
    ¬ (∀ u v, sourceKernelLeads K u v) ∧ sourceStateRecurrent K hr c ∧
    (∀ y ≠ c, sourceStateTransient K hr y) ∧
    ∀ μ : Measure E, (IsProbabilityMeasure μ ∧ chapterInvariantMeasure K μ) ↔ μ = Measure.dirac c := by
  have hclosed := (absorbingState_iff_diagonal_one K hr c).mpr habs
  have hrow := (closedSet_iff_no_exit_edge K hr {c}).mp hclosed
  have no (y : E) (h : y≠c) : ¬ sourceKernelLeads K c y := by
    rintro ⟨n,_,hp⟩
    exact hp.ne' (sourceKernel_power_zero_outside K {c} hrow c (mem_singleton c) n y h)
  have ht (y : E) (h : y≠c) : sourceStateTransient K hr y := by
    apply (sourceStateTransient_iff_not_recurrent K hr y).mpr
    intro hy
    have hb := sourceStateRecurrent_reachable_hits_back K hr hy (haccess y h)
    exact no y h ((canonicalReturnProbability_pos_iff_leads K hr c y).mp (hb ▸ zero_lt_one))
  refine ⟨fun hi => no z hz (hi c z),(absorbing_state_positive_recurrent K hr c hclosed).2.1,ht,fun μ => ⟨?_,?_⟩⟩
  · rintro ⟨hprob,hμ⟩
    letI := hprob
    have he (y : E) (h : y ≠ c) := ((finite_invariant_measure_transient_targets K hr μ hμ.2.2).1 y (ht y h)).2.2
    have hsum := probabilityMeasure_atom_sum μ hprob
    rw [tsum_eq_single c he] at hsum
    apply Measure.ext_of_singleton
    intro y
    by_cases h : y=c
    · subst y; simpa using hsum
    · simp [he y h,Measure.dirac_apply,Ne.symm h]
  · rintro rfl
    refine ⟨inferInstance,NeZero.ne _,fun y => measure_ne_top _ _,fun y => ?_⟩
    simp only [Measure.dirac_apply,measurableSet_singleton,indicator_apply,mem_singleton_iff,Pi.one_apply,mul_ite,mul_one,mul_zero]
    rw [tsum_eq_single c (fun j hj => by simp [Ne.symm hj])]
    by_cases h : c=y
    · simp [← h,habs]
    · simp [h,hrow c (mem_singleton c) y (Ne.symm h)]

end ProSto.Markov
