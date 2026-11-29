import ProSto.Markov.SourceKernelAndChainClassification

/-! The two classification displays in `ch-markov.tex`, lines 942–949 and 951–958. -/

open Set
open scoped ENNReal
namespace ProSto.Markov

variable {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] [DecidableEq E]
  (K : E → E → ℝ≥0∞) (hK : ∀ x, ∑' y, K x y = 1)

/-- In the single-class case, precisely one of the two kernel types occurs.
The class in either branch is the whole space. The transient branch forces infinity. -/
theorem irreducible_class_display_alternatives (hirr : SourceCycleIrreducible K) :
    sourceIrreducibleClasses K = {univ} ∧
    ((CanonicalKernelRecurrent K hK ∧ sourceIsRecurrenceClass K hK univ ∧
        ∃! C, sourceIsRecurrenceClass K hK C) ∨
      (CanonicalKernelTransient K hK ∧ sourceIsTransientClass K hK univ ∧
        (∃! C, sourceIsTransientClass K hK C) ∧ Infinite E)) ∧
    ¬ (CanonicalKernelRecurrent K hK ∧ CanonicalKernelTransient K hK) := by
  obtain ⟨x⟩ := hirr.1
  have hfamily := (kernel_irreducible_iff_one_class_and_communication K hK).1.mp hirr
  have hu : univ ∈ sourceIrreducibleClasses K := hfamily ▸ mem_singleton _
  have unique_class {C : Set E} (hC : C ∈ sourceIrreducibleClasses K) : C = univ := by
    rwa [hfamily, mem_singleton_iff] at hC
  obtain ⟨hr | ht, exclusive⟩ := irreducible_recurrent_or_transient K hK hirr.2 x
  · have hR : sourceIsRecurrenceClass K hK univ :=
      ⟨hu, fun y _ => (sourceStateRecurrent_iff_actual_return K hK y).mpr (hr y)⟩
    exact ⟨hfamily, Or.inl ⟨hr, hR, univ, hR, fun _ h => unique_class h.1⟩, exclusive⟩
  · have hT : sourceIsTransientClass K hK univ := ⟨hu, fun y _ => ht y⟩
    exact ⟨hfamily, Or.inr ⟨ht, hT, ⟨univ, hT, fun _ h => unique_class h.1⟩,
      (irreducible_transient_invariant_measures K hK hirr.2 ht x).2.2⟩, exclusive⟩

/-- Displays (3)–(5) on a nonempty state space. In the residual branch no
recurrent state exists and there are at least two distinct transient classes. -/
theorem reducible_class_display_alternatives [Nonempty E] (hred : ¬ SourceCycleIrreducible K) :
    (transientStates K hK = ∅ ∧ ∃ C D, C ≠ D ∧
      sourceIsRecurrenceClass K hK C ∧ sourceIsRecurrenceClass K hK D) ∨
    ((∃ C, sourceIsRecurrenceClass K hK C) ∧ (transientStates K hK).Nonempty) ∨
    (recurrentStates K hK = ∅ ∧ ∃ C D, C ≠ D ∧
      sourceIsTransientClass K hK C ∧ sourceIsTransientClass K hK D) := by
  classical
  have noncomm : ¬ ∀ x y, sourceKernelCommunicates K x y :=
    fun h => hred ((kernel_irreducible_iff_one_class_and_communication K hK).2.mpr ⟨inferInstance, h⟩)
  push Not at noncomm
  obtain ⟨x, y, hxy⟩ := noncomm
  have distinct : sourceCommunicationClass K x ≠ sourceCommunicationClass K y :=
    fun he => hxy ((sourceCommunicationClass_eq_iff K x y).mp he)
  by_cases emptyT : transientStates K hK = ∅
  · have hr := (kernel_recurrent_transient_iff_empty_sets K hK).1.mpr emptyT
    have cls (z : E) : sourceIsRecurrenceClass K hK (sourceCommunicationClass K z) :=
      ⟨⟨z, rfl⟩, fun v _ => (sourceStateRecurrent_iff_actual_return K hK v).mpr (hr v)⟩
    exact Or.inl ⟨emptyT, _, _, distinct, cls x, cls y⟩
  · by_cases emptyR : recurrentStates K hK = ∅
    · have ht := (kernel_recurrent_transient_iff_empty_sets K hK).2.mpr emptyR
      have cls (z : E) : sourceIsTransientClass K hK (sourceCommunicationClass K z) :=
        ⟨⟨z, rfl⟩, fun v _ => ht v⟩
      exact Or.inr (Or.inr ⟨emptyR, _, _, distinct, cls x, cls y⟩)
    · obtain ⟨z, hz⟩ := Set.nonempty_iff_ne_empty.mpr emptyR
      have hC := (source_recurrenceClass_criterion_and_closed K hK (sourceCommunicationClass K z)).1
      exact Or.inr (Or.inl ⟨⟨_, hC.mpr ⟨z, hz, rfl⟩⟩, Set.nonempty_iff_ne_empty.mpr emptyT⟩)

end ProSto.Markov
