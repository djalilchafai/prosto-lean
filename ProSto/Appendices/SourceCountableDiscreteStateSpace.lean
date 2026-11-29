import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Mathlib.Topology.Order

/-! The appendices fix a countable state space with the discrete sigma algebra
(`ch-appendices.tex:4`). On a countable type, measurability of singletons
already forces every event to be measurable. -/
namespace ProSto.Appendices

theorem source_discrete_topology_all_sets_open
    {E : Type*} [TopologicalSpace E] [DiscreteTopology E]
    (A : Set E) : IsOpen A := isOpen_discrete A

theorem source_countable_discrete_all_events_measurable
    {E : Type*} [Countable E] [MeasurableSpace E]
    [MeasurableSingletonClass E] (A : Set E) : MeasurableSet A :=
  (Set.to_countable A).measurableSet

theorem source_countable_discrete_measurableSpace_eq_top
    (E : Type*) [Countable E] [MeasurableSpace E]
    [MeasurableSingletonClass E] :
    (inferInstance : MeasurableSpace E) = ⊤ := by
  apply le_antisymm le_top
  intro A _
  exact source_countable_discrete_all_events_measurable A

end ProSto.Appendices
