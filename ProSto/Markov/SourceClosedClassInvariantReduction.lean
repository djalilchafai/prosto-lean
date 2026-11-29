import ProSto.Markov.SourceClosedClassReductions
import ProSto.Markov.ArchivedDirichletKilledRow

/-! Reduction to irreducible chains at the opening of the invariant-measure
section, lines 1618–1622. -/
open Set
open scoped ENNReal
noncomputable section
namespace ProSto.Markov

variable {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] [DecidableEq E]
  (K : E → E → ℝ≥0∞) (hK : ∀ x, ∑' y, K x y = 1) (C : Set E)

/-- Each closed communication class gives a stochastic irreducible
restriction with exactly the original transition powers and Green entries. -/
theorem closed_class_irreducible_reduction (hC : C ∈ sourceIrreducibleClasses K)
    (hc : sourceKernelClassClosed K hK C) :
    (∀ u : C, ∑' v, sourceRestrictedKernel K C u v = 1) ∧
      SourceCycleIrreducible (sourceRestrictedKernel K C) ∧
      (∀ n (u v : C), countableKernelPower (sourceRestrictedKernel K C) n u v =
        countableKernelPower K n u v) ∧
      ∀ u v : C, kernelGreenPotential (sourceRestrictedKernel K C) u v = kernelGreenPotential K u v := by
  rcases (source_irreducibleClass_homogeneous K hK hC).1 with hr | ht
  · obtain ⟨hrow,hi,_,hp,hg⟩ := recurrence_class_reduces_to_case_one K hK C hr
    exact ⟨hrow,hi,hp,hg⟩
  · obtain ⟨hrow,hi,_,_,hp,hg⟩ := closed_transient_class_reduces_to_case_two K hK C ht hc
    exact ⟨hrow,hi,hp,hg⟩

/-- A nonclosed communication class is transient and restriction loses
mass in at least one row, precluding the same stochastic reduction. -/
theorem nonclosed_class_strict_substochastic (hC : C ∈ sourceIrreducibleClasses K)
    (hc : ¬ sourceKernelClassClosed K hK C) :
    sourceIsTransientClass K hK C ∧
      (∀ u : C, (∑' v, sourceRestrictedKernel K C u v) ≤ 1) ∧
      ∃ u : C, (∑' v, sourceRestrictedKernel K C u v) < 1 := by
  have ht : sourceIsTransientClass K hK C := (source_irreducibleClass_homogeneous K hK hC).1.resolve_left
    (fun hr => hc ((source_recurrenceClass_criterion_and_closed K hK C).2 hr))
  have hedge := mt (closedSet_iff_no_exit_edge K hK C).mpr hc
  push_neg at hedge
  obtain ⟨x,hx,y,hy,hxy⟩ := hedge
  exact ⟨ht,dirichlet_killed_substochastic K hK C ⟨y,hy,x,hx,pos_iff_ne_zero.mpr hxy⟩⟩

end ProSto.Markov
