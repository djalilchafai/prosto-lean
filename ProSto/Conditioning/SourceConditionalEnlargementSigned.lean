import ProSto.Conditioning.SourceConditionalEnlargementRectangleTests

/-! Source enlargement603–619 for the actual L¹ signed construction:
rectangle tests from independence, monotone-class extension, then source
AE uniqueness. No input event-factorization or output contract is supplied. -/
open MeasureTheory ProbabilityTheory Set Filter
noncomputable section
namespace ProSto.Conditioning

 theorem sourceSignedCandidate_enlargement
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B C : MeasurableSpace Ω) (hB : B ≤ mΩ) (hC : C ≤ mΩ)
    (X : Ω → ℝ) (hX : Integrable X P)
    (hIndep : Indep C (MeasurableSpace.comap X inferInstance ⊔ B) P) :
    letI : MeasurableSpace Ω := mΩ
    sourceSignedConditionalCandidate P (B ⊔ C) (sup_le hB hC) X hX =ᵐ[P]
      sourceSignedConditionalCandidate P B hB X hX := by
  letI : MeasurableSpace Ω := mΩ
  obtain ⟨hy,hi,ht⟩ := sourceSignedCandidate_properties P B hB X hX
  obtain ⟨hyg,hig,htg⟩ := sourceSignedCandidate_properties P (B ⊔ C) (sup_le hB hC) X hX
  apply sourceSignedConditional_unique P (B ⊔ C) (sup_le hB hC) X _ _ hyg
    (hy.mono le_sup_left le_rfl) hig hi htg
  intro A hA
  symm
  apply sourceEnlargement_integral_monotone_class P B C hB hC X _ hX hi ?_ A hA
  rintro E ⟨D,G,hD,hG,rfl⟩
  obtain ⟨h1,h2,h3⟩ := sourceSignedCandidate_enlargement_rectangle_chain P B C hB hC X hX hIndep D G hD hG
  rw [h1,h3,h2]

end ProSto.Conditioning
