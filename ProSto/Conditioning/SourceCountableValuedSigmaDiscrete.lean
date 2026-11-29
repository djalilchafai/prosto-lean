import Mathlib

/-! A countably-valued random variable has a countable complete family of
measurable, pairwise-disjoint level sets, as stated in
`ch-conditionnement.tex:claim-207-58` (lines 218–220). -/

open MeasureTheory Set

namespace ProSto.Conditioning

/-- The level sets of a countably-valued map are a complete family of cells. -/
theorem source_countableRange_fibers_complete
    {Ω E : Type*} (Y : Ω → E) (_hY : (Set.range Y).Countable) :
    (⋃ y : Set.range Y, Y ⁻¹' ({(y : E)} : Set E)) = Set.univ := by
  ext ω
  simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff,
    Set.mem_univ, iff_true]
  exact ⟨⟨Y ω, ⟨ω, rfl⟩⟩, rfl⟩

/-- Distinct values give disjoint level sets. -/
theorem source_countableRange_fibers_pairwise_disjoint
    {Ω E : Type*} (Y : Ω → E) :
    Pairwise fun y₁ y₂ : Set.range Y =>
      Disjoint (Y ⁻¹' ({(y₁ : E)} : Set E)) (Y ⁻¹' ({(y₂ : E)} : Set E)) := by
  intro y₁ y₂ hne
  apply Set.disjoint_left.mpr
  intro ω hω₁ hω₂
  apply hne
  apply Subtype.ext
  exact hω₁.symm.trans hω₂

/-- If `Y` is measurable into a space with measurable singletons, its attained
level sets are measurable in the original sigma-algebra. -/
theorem source_countableRange_fibers_measurable
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [MeasurableSingletonClass E]
    (Y : Ω → E) (hY : Measurable Y) (y : Set.range Y) :
    MeasurableSet (Y ⁻¹' ({(y : E)} : Set E)) := by
  exact hY (measurableSet_singleton _)

end ProSto.Conditioning
