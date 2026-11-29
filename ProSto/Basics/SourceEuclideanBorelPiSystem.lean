import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.PiSystem

/-! A reusable countable generating pi-system for second-countable Borel
spaces, in particular every EuclideanSpace R (Fin p), including p=0.
Take all finite intersections from the standard countable topological basis.
The empty intersection supplies the whole space. -/
open Set TopologicalSpace MeasureTheory
noncomputable section
namespace ProSto.Basics

def sourceCountableBorelPiSystem (α : Type*) [TopologicalSpace α]
    [SecondCountableTopology α] : Set (Set α) :=
  range (fun t : Finset (countableBasis α) => ⋂ U ∈ t, (U : Set α))

theorem sourceCountableBorelPiSystem_countable (α : Type*) [TopologicalSpace α]
    [SecondCountableTopology α] : (sourceCountableBorelPiSystem α).Countable :=
  countable_range _

theorem sourceCountableBorelPiSystem_isPiSystem (α : Type*) [TopologicalSpace α]
    [SecondCountableTopology α] : IsPiSystem (sourceCountableBorelPiSystem α) := by
  classical
  rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ _
  refine ⟨s ∪ t, ?_⟩
  ext x
  simp only [mem_iInter, Finset.mem_union, mem_inter_iff]
  constructor
  · intro hx
    exact ⟨fun U hU => hx U (Or.inl hU), fun U hU => hx U (Or.inr hU)⟩
  · rintro ⟨hs, ht⟩ U (hU | hU)
    · exact hs U hU
    · exact ht U hU

theorem sourceCountableBorelPiSystem_generateFrom (α : Type*) [TopologicalSpace α]
    [SecondCountableTopology α] :
    borel α = MeasurableSpace.generateFrom (sourceCountableBorelPiSystem α) := by
  rw [(isBasis_countableBasis α).borel_eq_generateFrom]
  symm
  apply le_antisymm
  · apply MeasurableSpace.generateFrom_le
    rintro _ ⟨t, rfl⟩
    apply Finset.measurableSet_biInter
    intro U _
    exact MeasurableSpace.measurableSet_generateFrom U.property
  · apply MeasurableSpace.generateFrom_mono
    intro U hU
    refine ⟨{⟨U, hU⟩}, ?_⟩
    simp

def sourceEuclideanBorelPiSystem (p : ℕ) : Set (Set (EuclideanSpace ℝ (Fin p))) :=
  sourceCountableBorelPiSystem (EuclideanSpace ℝ (Fin p))

/-- No dimension-positivity hypothesis: the zero-dimensional singleton also
has a countable generating pi-system for its full Borel measurable space. -/
theorem sourceEuclideanBorelPiSystem_spec (p : ℕ) :
    (sourceEuclideanBorelPiSystem p).Countable ∧
    (inferInstance : MeasurableSpace (EuclideanSpace ℝ (Fin p))) =
      MeasurableSpace.generateFrom (sourceEuclideanBorelPiSystem p) ∧
    IsPiSystem (sourceEuclideanBorelPiSystem p) := by
  exact ⟨sourceCountableBorelPiSystem_countable _,
    BorelSpace.measurable_eq.trans (sourceCountableBorelPiSystem_generateFrom _),
    sourceCountableBorelPiSystem_isPiSystem _⟩

end ProSto.Basics
