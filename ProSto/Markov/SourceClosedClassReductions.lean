import ProSto.Markov.SourceClassDecompositionAlternatives
import ProSto.Markov.SourceClosedSetAbsorbingState
import ProSto.Markov.FiniteSourceClassRestriction

/-! Reduction to the kernel on a class, `ch-markov.tex` lines 960 and 962. -/

open Set
open scoped ENNReal
namespace ProSto.Markov

variable {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] [DecidableEq E]
  (K : E → E → ℝ≥0∞) (hK : ∀ x, ∑' y, K x y = 1) (C : Set E)

private theorem restricted_closed_class (hC : C ∈ sourceIrreducibleClasses K)
    (hc : sourceKernelClassClosed K hK C) :
    ∃ hrow : ∀ u, ∑' v, sourceRestrictedKernel K C u v = 1,
      SourceCycleIrreducible (sourceRestrictedKernel K C) ∧
      (∀ n (u v : C), countableKernelPower (sourceRestrictedKernel K C) n u v =
        countableKernelPower K n u v) ∧
      (∀ u v : C, kernelGreenPotential (sourceRestrictedKernel K C) u v = kernelGreenPotential K u v) ∧
      (∀ u : C, sourceStateRecurrent (sourceRestrictedKernel K C) hrow u ↔ sourceStateRecurrent K hK u) := by
  have noExit := (closedSet_iff_no_exit_edge K hK C).mp hc
  have hrow (u : C) : ∑' v, sourceRestrictedKernel K C u v = 1 := by
    change (∑' v : C, K u v) = 1
    rw [tsum_subtype_eq_of_support_subset]
    · exact hK u
    · intro v hv
      by_contra hn
      exact hv (noExit u u.prop v hn)
  have powers := sourceRestrictedKernel_power K C noExit
  have green (u v : C) : kernelGreenPotential (sourceRestrictedKernel K C) u v = kernelGreenPotential K u v :=
    tsum_congr (fun n => powers n u v)
  refine ⟨hrow, ?_, powers, green, fun u => ?_⟩
  · obtain ⟨z, rfl⟩ := hC
    refine (kernel_irreducible_iff_one_class_and_communication _ hrow).2.mpr
      ⟨⟨⟨z, sourceCommunicationClass_self K z⟩⟩, fun u v => ?_⟩
    have comm := sourceKernelCommunicates_trans K (sourceKernelCommunicates_symm K u.prop) v.prop
    rcases comm with he | ⟨uv, vu⟩
    · exact Or.inl (Subtype.ext he)
    · have lift {a b : sourceCommunicationClass K z} (h : sourceKernelLeads K a b) :
          sourceKernelLeads (sourceRestrictedKernel K _) a b := by
        obtain ⟨n, hn, hp⟩ := h
        exact ⟨n, hn, (powers n a b).symm ▸ hp⟩
      exact Or.inr ⟨lift uv, lift vu⟩
  · rw [sourceStateRecurrent_iff_green, sourceStateRecurrent_iff_green, green u u]

/-- The restriction to a recurrence class is itself case (1), with the
original powers and Green kernel on all member pairs. -/
theorem recurrence_class_reduces_to_case_one (hr : sourceIsRecurrenceClass K hK C) :
    ∃ hrow : ∀ u, ∑' v, sourceRestrictedKernel K C u v = 1,
      SourceCycleIrreducible (sourceRestrictedKernel K C) ∧
      CanonicalKernelRecurrent (sourceRestrictedKernel K C) hrow ∧
      (∀ n (u v : C), countableKernelPower (sourceRestrictedKernel K C) n u v =
        countableKernelPower K n u v) ∧
      ∀ u v : C, kernelGreenPotential (sourceRestrictedKernel K C) u v = kernelGreenPotential K u v := by
  have hc := (source_recurrenceClass_criterion_and_closed K hK C).2 hr
  obtain ⟨hrow, irr, powers, green, recur⟩ := restricted_closed_class K hK C hr.1 hc
  exact ⟨hrow, irr, fun u => (sourceStateRecurrent_iff_actual_return _ _ u).mp
    ((recur u).mpr (hr.2 u u.prop)), powers, green⟩

/-- A closed transient class gives case (2) under restriction and therefore
contains infinitely many states. Closedness is a separate source hypothesis. -/
theorem closed_transient_class_reduces_to_case_two (ht : sourceIsTransientClass K hK C)
    (hc : sourceKernelClassClosed K hK C) :
    ∃ hrow : ∀ u, ∑' v, sourceRestrictedKernel K C u v = 1,
      SourceCycleIrreducible (sourceRestrictedKernel K C) ∧
      CanonicalKernelTransient (sourceRestrictedKernel K C) hrow ∧ Infinite C ∧
      (∀ n (u v : C), countableKernelPower (sourceRestrictedKernel K C) n u v =
        countableKernelPower K n u v) ∧
      ∀ u v : C, kernelGreenPotential (sourceRestrictedKernel K C) u v = kernelGreenPotential K u v := by
  obtain ⟨hrow, irr, powers, green, recur⟩ := restricted_closed_class K hK C ht.1 hc
  have trans (u : C) : sourceStateTransient (sourceRestrictedKernel K C) hrow u :=
    (sourceStateTransient_iff_not_recurrent _ _ u).mpr fun hr =>
      (sourceStateTransient_iff_not_recurrent K hK u).mp (ht.2 u u.prop) ((recur u).mp hr)
  obtain ⟨u⟩ := irr.1
  exact ⟨hrow, irr, trans, (irreducible_transient_invariant_measures _ hrow irr.2 trans u).2.2,
    powers, green⟩

end ProSto.Markov
