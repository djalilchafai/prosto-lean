import ProSto.Conditioning.ConditionalKernelStandardBorelAssembly

/-! Source occurrence `ch-conditionnement.tex:claim-1030-163`, lines
1030–1038. A standard-Borel target is represented by a measurable subset of
`ℝ`; the represented joint law is concentrated on that subset and transports
back to the original law. -/

open MeasureTheory Set
open scoped ENNReal ProbabilityTheory

namespace ProSto.Conditioning

/-- The source reduction of a standard-Borel conditional-law problem to a
real-valued one, with the support and pullback identities made explicit. -/
theorem source_conditionalLaw_real_reduction
    {F E : Type*} [MeasurableSpace F] [MeasurableSpace E]
    (μ : Measure (F × E)) [IsProbabilityMeasure μ]
    [StandardBorelSpace E] :
    ∃ D : Set ℝ, MeasurableSet D ∧ ∃ h : E ≃ᵐ D, ∃ z₀ : ℝ, z₀ ∈ D ∧
      IsProbabilityMeasure (realRepresentedJointMeasure μ D h) ∧
      realRepresentedJointMeasure μ D h ((Set.univ : Set F) ×ˢ Dᶜ) = 0 ∧
      jointMeasureOnSupport (realRepresentedJointMeasure μ D h) D h = μ ∧
      jointFirstMarginal (realRepresentedJointMeasure μ D h) = μ.map Prod.fst := by
  obtain ⟨D, hD, ⟨h⟩⟩ := MeasureTheory.exists_subset_real_measurableEquiv E
  have hENonempty : Nonempty E := by
    by_contra hEmpty
    have hUnivEmpty : (Set.univ : Set (F × E)) = ∅ := by
      ext p
      exact (hEmpty ⟨p.2⟩).elim
    have hμZero : μ Set.univ = 0 := by rw [hUnivEmpty, measure_empty]
    have hμOne : μ Set.univ = 1 := measure_univ
    rw [hμZero] at hμOne
    norm_num at hμOne
  let x₀ : E := Classical.choice hENonempty
  refine ⟨D, hD, h, (h x₀).1, (h x₀).2, ?_, ?_, ?_, ?_⟩
  · exact realRepresentedJointMeasure_isProbability μ D h
  · exact realRepresentedJointMeasure_support_null μ D hD h
  · exact realRepresentedJointMeasure_pullback μ D hD h
  · exact realRepresentedJointMeasure_firstMarginal μ D hD h

end ProSto.Conditioning
