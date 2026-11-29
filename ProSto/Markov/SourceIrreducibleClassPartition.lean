import ProSto.Markov.CommunicationClassesFullSourceTheorem
import Mathlib.Data.Setoid.Partition

/-! The decomposition into irreducible classes in `ch-markov.tex` lines 896–906. -/

open Set
open scoped ENNReal
namespace ProSto.Markov

variable {E : Type*} [DecidableEq E] (K : E → E → ℝ≥0∞)

/-- The source family of irreducible classes consists of the full communication classes. -/
def sourceIrreducibleClasses : Set (Set E) := range (sourceCommunicationClass K)

theorem source_communication_equivalence : Equivalence (sourceKernelCommunicates K) :=
  (sourceCommunicationSetoid K).iseqv

/-- These sets are exactly the equivalence classes. Each state belongs to
one and only one of them, and the empty set is never a class. -/
theorem source_irreducibleClasses_partition :
    sourceIrreducibleClasses K = (sourceCommunicationSetoid K).classes ∧
      Setoid.IsPartition (sourceIrreducibleClasses K) := by
  have eq_class (x : E) : sourceCommunicationClass K x =
      {y | sourceKernelCommunicates K y x} :=
    Set.ext fun _ => ⟨sourceKernelCommunicates_symm K, sourceKernelCommunicates_symm K⟩
  have eq_family : sourceIrreducibleClasses K = (sourceCommunicationSetoid K).classes := by
    ext C
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x, eq_class x⟩
    · rintro ⟨x, rfl⟩
      exact ⟨x, eq_class x⟩
  exact ⟨eq_family, eq_family ▸ (sourceCommunicationSetoid K).isPartition_classes⟩

variable [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E]
  (hK : ∀ x, ∑' y, K x y = 1)

/-- A recurrence class in the source terminology. -/
def sourceIsRecurrenceClass (C : Set E) : Prop :=
  C ∈ sourceIrreducibleClasses K ∧ ∀ x ∈ C, sourceStateRecurrent K hK x

/-- A transient class in the source terminology. -/
def sourceIsTransientClass (C : Set E) : Prop :=
  C ∈ sourceIrreducibleClasses K ∧ ∀ x ∈ C, sourceStateTransient K hK x

theorem source_irreducibleClass_homogeneous {C : Set E} (hC : C ∈ sourceIrreducibleClasses K) :
    (sourceIsRecurrenceClass K hK C ∨ sourceIsTransientClass K hK C) ∧
      ¬ (sourceIsRecurrenceClass K hK C ∧ sourceIsTransientClass K hK C) := by
  obtain ⟨x, rfl⟩ := hC
  obtain ⟨hr | ht, exclusive⟩ := sourceCommunicationClass_homogeneous K hK x
  · exact ⟨Or.inl ⟨⟨x, rfl⟩, hr⟩, fun h => exclusive ⟨h.1.2, h.2.2⟩⟩
  · exact ⟨Or.inr ⟨⟨x, rfl⟩, ht⟩, fun h => exclusive ⟨h.1.2, h.2.2⟩⟩

/-- The archived restatement at line 902 compares any two members of a class. -/
theorem source_recurrence_constant_on_irreducibleClass {C : Set E}
    (hC : C ∈ sourceIrreducibleClasses K) {x y : E} (hx : x ∈ C) (hy : y ∈ C) :
    sourceStateRecurrent K hK x ↔ sourceStateRecurrent K hK y := by
  obtain ⟨z, rfl⟩ := hC
  exact sourceStateRecurrent_iff_communicates K hK
    (sourceKernelCommunicates_trans K (sourceKernelCommunicates_symm K hx) hy)

/-- A class consists of recurrent states exactly when it has a recurrent
representative. Every such class has zero positive-exit probability. -/
theorem source_recurrenceClass_criterion_and_closed (C : Set E) :
    (sourceIsRecurrenceClass K hK C ↔
      ∃ x, sourceStateRecurrent K hK x ∧ sourceCommunicationClass K x = C) ∧
    (sourceIsRecurrenceClass K hK C → sourceKernelClassClosed K hK C) := by
  constructor
  · constructor
    · rintro ⟨⟨x, rfl⟩, hr⟩
      exact ⟨x, hr x (sourceCommunicationClass_self K x), rfl⟩
    · rintro ⟨x, hr, rfl⟩
      exact ⟨⟨x, rfl⟩, fun _ hy => (sourceStateRecurrent_iff_communicates K hK hy).mp hr⟩
  · rintro ⟨⟨x, rfl⟩, hr⟩
    exact sourceRecurrentClass_closed K hK x (hr x (sourceCommunicationClass_self K x))

/-- The classes consisting of transient states are precisely the communication
classes of transient representatives. -/
theorem source_transientClass_iff_transient_representative (C : Set E) :
    sourceIsTransientClass K hK C ↔
      ∃ x, sourceStateTransient K hK x ∧ sourceCommunicationClass K x = C := by
  constructor
  · rintro ⟨⟨x, rfl⟩, ht⟩
    exact ⟨x, ht x (sourceCommunicationClass_self K x), rfl⟩
  · rintro ⟨x, ht, rfl⟩
    exact ⟨⟨x, rfl⟩, fun _ hy => (sourceStateTransient_iff_communicates K hK hy).mp ht⟩

end ProSto.Markov
