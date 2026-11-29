import ProSto.Conditioning.SourceConditionalEnlargementPiSystem
import ProSto.Conditioning.SourceSignedConditionalBasicProperties
import Mathlib.Probability.Independence.Integration

/-! Actual source rectangle chain613–616, from primitive independence of
C and sigma(X) sup B, with no assumed event-factorization contract. -/
open MeasureTheory ProbabilityTheory Set Filter
noncomputable section
namespace ProSto.Conditioning

 theorem sourceEnlargement_indicator_setIntegral
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ)
    (A D : Set Ω) (hA : MeasurableSet A) :
    (∫ ω in D, A.indicator X ω ∂P)=(∫ ω in A ∩ D, X ω ∂P) := by
  rw [integral_indicator hA,Measure.restrict_restrict hA]

 theorem sourceEnlargement_rectangle_factor
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B C H : MeasurableSpace Ω) (hB : B ≤ mΩ) (hC : C ≤ mΩ) (hBH : B ≤ H)
    (X : Ω → ℝ) (hX : Integrable X P) (hmX : Measurable[H] X)
    (hIndep : Indep C H P) (A D : Set Ω) (hA : MeasurableSet[B] A) (hD : MeasurableSet[C] D) :
    letI : MeasurableSpace Ω := mΩ
    (∫ ω in A ∩ D, X ω ∂P)=P.real D*(∫ ω in A, X ω ∂P) := by
  letI : MeasurableSpace Ω := mΩ
  have hmT : Measurable[H] (A.indicator X) := hmX.indicator (hBH A hA)
  have hiT : Integrable (A.indicator X) P := hX.indicator (hB A hA)
  have hind : Indep C (MeasurableSpace.comap (A.indicator X) inferInstance) P :=
    indep_of_indep_of_le_right hIndep hmT.comap_le
  have he := hind.setIntegral_eq_mul hC hiT.aestronglyMeasurable.aemeasurable hD aestronglyMeasurable_id
  change (∫ ω in D, A.indicator X ω ∂P)=P.real D*(∫ ω, A.indicator X ω ∂P) at he
  rw [sourceEnlargement_indicator_setIntegral P X A D (hB A hA),integral_indicator (hB A hA)] at he
  exact he

 theorem sourceSignedCandidate_enlargement_rectangle_chain
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B C : MeasurableSpace Ω) (hB : B ≤ mΩ) (hC : C ≤ mΩ)
    (X : Ω → ℝ) (hX : Integrable X P)
    (hIndep : Indep C (MeasurableSpace.comap X inferInstance ⊔ B) P)
    (A D : Set Ω) (hA : MeasurableSet[B] A) (hD : MeasurableSet[C] D) :
    letI : MeasurableSpace Ω := mΩ
    let Y := sourceSignedConditionalCandidate P B hB X hX
    ((∫ ω in A ∩ D, X ω ∂P)=P.real D*(∫ ω in A, X ω ∂P)) ∧
      ((∫ ω in A, X ω ∂P)=(∫ ω in A, Y ω ∂P)) ∧
      ((∫ ω in A ∩ D, Y ω ∂P)=P.real D*(∫ ω in A, Y ω ∂P)) := by
  letI : MeasurableSpace Ω := mΩ
  let H := MeasurableSpace.comap X inferInstance ⊔ B
  letI : MeasurableSpace Ω := mΩ
  have hBH : B ≤ H := le_sup_right
  have hXH : Measurable[H] X := Measurable.of_comap_le le_sup_left
  have hy := sourceSignedCandidate_properties P B hB X hX
  refine ⟨sourceEnlargement_rectangle_factor P B C H hB hC hBH X hX hXH hIndep A D hA hD,
    (hy.2.2 A hA).symm,?_⟩
  exact sourceEnlargement_rectangle_factor P B C H hB hC hBH _ hy.2.1
    (hy.1.mono hBH le_rfl) hIndep A D hA hD

end ProSto.Conditioning
