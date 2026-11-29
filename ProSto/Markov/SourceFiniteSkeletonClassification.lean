import ProSto.Markov.SourceClosedClassReductions
import ProSto.Markov.SourceDirectedTransitionGraph

/-! In finite state space, communication classes and their recurrence status
are determined by the directed support of the original stochastic kernel. -/
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Finite E] [Countable E] [DecidableEq E] [MeasurableSpace E] [MeasurableSingletonClass E]

theorem finite_state_recurrent_iff_class_closed (K : E → E → ℝ≥0∞) (hr : ∀ z, ∑' y, K z y=1) (x : E) :
    sourceStateRecurrent K hr x ↔ sourceKernelClassClosed K hr (sourceCommunicationClass K x) := by
  refine ⟨sourceRecurrentClass_closed K hr x,?_⟩
  intro closed
  by_contra hn
  have transient := (sourceStateTransient_iff_not_recurrent K hr x).mpr hn
  have ht := (source_transientClass_iff_transient_representative K hr _).2 ⟨x,transient,rfl⟩
  obtain ⟨_,_,_,hi,_⟩ := closed_transient_class_reduces_to_case_two K hr _ ht closed
  exact (not_finite_iff_infinite.mpr hi) inferInstance

theorem finite_state_transient_iff_one_way_reachable (K : E → E → ℝ≥0∞) (hr : ∀ z, ∑' y, K z y=1) (x : E) :
    sourceStateTransient K hr x ↔ ∃ y, sourceKernelLeads K x y ∧ ¬ sourceKernelLeads K y x := by
  constructor
  · intro ht
    have nc := (sourceStateTransient_iff_not_recurrent K hr x).mp ht
    rw [finite_state_recurrent_iff_class_closed,closedSet_iff_no_exit_edge] at nc
    push_neg at nc
    obtain ⟨u,hu,y,hy,edge⟩ := nc
    have uy : sourceKernelLeads K u y := ⟨1,by decide,by simpa [countableKernelPower_one] using pos_iff_ne_zero.mpr edge⟩
    have xy : sourceKernelLeads K x y := by
      rcases hu with h | ⟨xu,_⟩
      · exact h ▸ uy
      · exact sourceKernelLeads_trans K xu uy
    exact ⟨y,xy,fun yx => hy (Or.inr ⟨xy,yx⟩)⟩
  · rintro ⟨y,xy,no⟩
    apply (sourceStateTransient_iff_not_recurrent K hr x).mpr
    intro rec
    have back := sourceStateRecurrent_reachable_hits_back K hr rec xy
    apply no ((canonicalReturnProbability_pos_iff_leads K hr y x).mp (back ▸ zero_lt_one))

theorem finite_transition_skeleton_determines_partition (K J : E → E → ℝ≥0∞)
    (hr : ∀ z, ∑' y, K z y=1) (hs : ∀ z, ∑' y, J z y=1)
    (support : ∀ x y, 0 < K x y ↔ 0 < J x y) :
    (∀ x y, sourceKernelLeads K x y ↔ sourceKernelLeads J x y) ∧
      (∀ x, sourceCommunicationClass K x = sourceCommunicationClass J x) ∧
      {x | sourceStateRecurrent K hr x} = {x | sourceStateRecurrent J hs x} ∧
      {x | sourceStateTransient K hr x} = {x | sourceStateTransient J hs x} := by
  have reach (x y : E) : sourceKernelLeads K x y ↔ sourceKernelLeads J x y := by
    simp only [sourceKernelLeads_iff_nonemptyTransitionWalk, support]
  have transient (x : E) : sourceStateTransient K hr x ↔ sourceStateTransient J hs x := by
    simp only [finite_state_transient_iff_one_way_reachable,reach]
  refine ⟨reach,fun x => ?_,?_,Set.ext transient⟩
  · ext y
    simp only [sourceCommunicationClass,Set.mem_setOf_eq,sourceKernelCommunicates,reach]
  · ext x
    simp only [Set.mem_setOf_eq]
    have t := transient x
    rw [sourceStateTransient_iff_not_recurrent,sourceStateTransient_iff_not_recurrent] at t
    exact not_iff_not.mp t

end ProSto.Markov
