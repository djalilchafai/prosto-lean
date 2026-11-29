import ProSto.Conditioning.ConditionalLawSourceTheorem

/-! Source occurrence `ch-conditionnement.tex:claim-1014-162`, lines
1014–1028: the conditional-law construction is characterized by the setwise
disintegration identity on measurable rectangles. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ProSto.Conditioning

/-- Setwise disintegration of the joint law: probabilities of rectangles are
integrals of the conditional-kernel event probabilities against the law of
`Y`. -/
theorem source_conditionalLaw_rectangle_formula
    {Ω F E : Type*} [MeasurableSpace Ω] [MeasurableSpace F] [MeasurableSpace E]
    [StandardBorelSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → E) (Y : Ω → F) (hX : Measurable X) (hY : Measurable Y) :
    ∃ K : Kernel F E, IsMarkovKernel K ∧
      ∀ A : Set E, MeasurableSet A → ∀ B : Set F, MeasurableSet B →
        P {ω | X ω ∈ A ∧ Y ω ∈ B} =
          ∫⁻ y in B, K y A ∂P.map Y := by
  obtain ⟨K, hK, hJoint, _, _, _, _⟩ :=
    conditionalLaw_source_theorem P X Y hX hY
  refine ⟨K, hK, ?_⟩
  intro A hA B hB
  have hPair : Measurable (fun ω => (Y ω, X ω)) := hY.prodMk hX
  calc
    P {ω | X ω ∈ A ∧ Y ω ∈ B} =
        P.map (fun ω => (Y ω, X ω)) (B ×ˢ A) := by
          rw [Measure.map_apply hPair (hB.prod hA)]
          congr 1
          ext ω
          simp [and_comm]
    _ = (P.map Y ⊗ₘ K) (B ×ˢ A) := by rw [hJoint]
    _ = ∫⁻ y in B, K y A ∂P.map Y := Measure.compProd_apply_prod hB hA

end ProSto.Conditioning
