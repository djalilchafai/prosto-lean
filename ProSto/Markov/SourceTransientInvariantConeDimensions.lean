import ProSto.Markov.SourceIntegerWalkInvariantCone
import ProSto.Markov.InvariantMeasureReturnReward
import ProSto.Markov.DermanInvariantConeEmpty
import ProSto.Markov.ReflectedOutwardInvariantCone
import ProSto.Markov.BiasedIntegerInvariantCone

/-! The three possible invariant-measure cone behaviors for irreducible
transient kernels, French lines 1832–1833. -/
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Markov

def invariantSingletonVectors {E : Type*} [MeasurableSpace E] (K : E → E → ℝ≥0∞) : Set (E → ℝ) :=
  {v | ∃ μ : Measure E, chapterInvariantMeasure K μ ∧ ∀ i, v i=(μ {i}).toReal}

theorem transient_invariant_measure_cone_examples :
    (CanonicalKernelTransient dermanKernel dermanKernel_row_sum ∧
      (∀ x y, sourceKernelLeads dermanKernel x y) ∧ invariantSingletonVectors dermanKernel=∅) ∧
    (CanonicalKernelTransient reflectedOutwardKernel reflectedOutwardKernel_row_sum ∧
      (∀ x y, sourceKernelLeads reflectedOutwardKernel x y) ∧
      Module.finrank ℝ (Submodule.span ℝ (invariantSingletonVectors reflectedOutwardKernel))=1) ∧
    (CanonicalKernelTransient biasedIntegerKernel biasedIntegerKernel_row_sum ∧
      (∀ x y, sourceKernelLeads biasedIntegerKernel x y) ∧
      Module.finrank ℝ (Submodule.span ℝ (invariantSingletonVectors biasedIntegerKernel))=2) := by
  refine ⟨⟨dermanKernel_transient,dermanKernel_irreducible,?_⟩,
    ⟨reflectedOutwardKernel_transient,reflectedOutwardKernel_irreducible,?_⟩,
    biasedIntegerKernel_transient,biasedIntegerKernel_irreducible,?_⟩
  · apply Set.eq_empty_iff_forall_notMem.mpr
    rintro f ⟨μ,hm,_⟩
    exact dermanKernel_no_sourceInvariantMeasure ⟨_,hm.2.2,hm.2.1,sourceMeasure_has_positive_atom μ hm.1⟩
  · let w := reflectedOutwardWeight
    let ν := Measure.sum (fun z : ℕ => w z • Measure.dirac z)
    have mass (j : ℕ) : ν {j}=w j := Measure.sum_smul_dirac_singleton
    have hi : chapterInvariantMeasure reflectedOutwardKernel ν := by
      refine ⟨?_,fun z => (mass z).symm ▸ (reflectedOutwardWeight_pos_finite z).2,?_⟩
      · intro hz; have h := mass 0; rw [hz] at h
        exact (reflectedOutwardWeight_pos_finite 0).1.ne' h.symm
      · intro y; simp only [mass]; exact reflectedOutwardWeight_invariant y
    let f := fun y => (w y).toReal
    have hne : f≠0 := by
      intro he; have h := congrFun he 0
      exact (ENNReal.toReal_pos (reflectedOutwardWeight_pos_finite 0).1.ne' (reflectedOutwardWeight_pos_finite 0).2).ne' h
    have hf : f∈invariantSingletonVectors reflectedOutwardKernel :=
      ⟨ν,hi,fun j => congrArg ENNReal.toReal (mass j).symm⟩
    have hspan : Submodule.span ℝ (invariantSingletonVectors reflectedOutwardKernel) = Submodule.span ℝ {f} := by
      apply le_antisymm
      · apply Submodule.span_le.mpr
        rintro g ⟨μ,hm,hg⟩
        obtain ⟨c,_,_,he⟩ := transient_invariantCone_one_ray.2.2.2.2 _ hm.2.2 hm.2.1 (sourceMeasure_has_positive_atom μ hm.1)
        have hv : g=c.toReal • f := by
          funext y; exact (hg y).trans ((congrArg ENNReal.toReal (he y)).trans ENNReal.toReal_mul)
        rw [hv]; exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_singleton f))
      · exact Submodule.span_mono (singleton_subset_iff.mpr hf)
    rw [hspan]; exact finrank_span_singleton hne
  · have hk : (fun x y : ℤ => integerWalkStepKernel (ENNReal.ofReal (2/3)) x {y})=biasedIntegerKernel := by
      funext x y
      rw [integerWalkStepKernel_diagonals,biasedIntegerKernel]
      have hp : ENNReal.ofReal (2/3)=((2/3 : NNReal):ℝ≥0∞) := by
        apply (ENNReal.toReal_eq_toReal_iff' ENNReal.ofReal_ne_top ENNReal.coe_ne_top).mp
        norm_num [ENNReal.toReal_ofReal]
      have hq : 1-ENNReal.ofReal (2/3)=((1/3 : NNReal):ℝ≥0∞) := by
        rw [show (1:ℝ≥0∞)=ENNReal.ofReal 1 by simp,←ENNReal.ofReal_sub _ (by norm_num : (0 : ℝ) ≤ 2/3)]
        apply (ENNReal.toReal_eq_toReal_iff' ENNReal.ofReal_ne_top ENNReal.coe_ne_top).mp
        norm_num [ENNReal.toReal_ofReal]
      split_ifs <;> first | omega | simp_all
    have hd := (integer_walk_biased_cone_dimension (2/3) (by norm_num) (by norm_num) (by norm_num)).2.2.2
    change Module.finrank ℝ (Submodule.span ℝ (invariantSingletonVectors _))=2 at hd
    rw [hk] at hd
    exact hd
end ProSto.Markov
