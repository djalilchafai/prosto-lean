import ProSto.Conditioning.SourceConditionalEnlargementRectangleTests
import ProSto.Conditioning.SourceConditionalNoisePositiveTests
import ProSto.Conditioning.SourcePositiveConditionalBasicProperties

/-! The literal positive rectangle chain613–616 also holds when the
expectation is infinite or the C-event is null. Actual independence yields
its Tonelli factorization; no infinity subtraction is used. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
noncomputable section
namespace ProSto.Conditioning

 theorem sourceEnlargement_positive_rectangle_factor
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B C H : MeasurableSpace Ω) (hB : B ≤ mΩ) (hC : C ≤ mΩ) (hBH : B ≤ H)
    (X : Ω → ℝ≥0∞) (hX : Measurable[mΩ] X) (hmX : Measurable[H] X)
    (hIndep : Indep C H P) (A D : Set Ω) (hA : MeasurableSet[B] A) (hD : MeasurableSet[C] D) :
    letI : MeasurableSpace Ω := mΩ
    (∫⁻ ω in A ∩ D, X ω ∂P)=P D*(∫⁻ ω in A, X ω ∂P) := by
  letI : MeasurableSpace Ω := mΩ
  let T := A.indicator X
  let Z := D.indicator (fun _ => (1:ℝ≥0∞))
  have hmT : Measurable T := hX.indicator (hB A hA)
  have hmTF : Measurable[H] T := hmX.indicator (hBH A hA)
  have hz : Measurable[C] Z := measurable_const.indicator hD
  have hind : Indep (MeasurableSpace.comap T inferInstance) C P :=
    (indep_of_indep_of_le_right hIndep hmTF.comap_le).symm
  have he := sourceConditionalNoise_positive_multiplier_identity P C hC T (fun _ => ()) Z
    hmT measurable_const hz hind (Prod.fst : ℝ≥0∞ × Unit → ℝ≥0∞) measurable_fst
  have hl : (fun ω => T ω*Z ω)=(A ∩ D).indicator X := by
    funext ω
    by_cases ha : ω ∈ A <;> by_cases hd : ω ∈ D <;> simp [T,Z,Set.indicator,ha,hd]
  have hr : (fun ω => sourceConditionalNoisePositiveAverage P T
      (Prod.fst : ℝ≥0∞ × Unit → ℝ≥0∞) ()*Z ω)=
      fun ω => (∫⁻ v, T v ∂P)*Z ω := rfl
  rw [hl,lintegral_indicator (hB A hA |>.inter (hC D hD)),hr,
    lintegral_const_mul _ ((hz.mono hC le_rfl)),
    show (∫⁻ ω, Z ω ∂P)=P D by simp [Z,lintegral_indicator (hC D hD)],
    show (∫⁻ ω, T ω ∂P)=(∫⁻ ω in A, X ω ∂P) by exact lintegral_indicator (hB A hA) X,mul_comm] at he
  exact he

 theorem sourcePositiveCandidate_enlargement_rectangle_chain
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B C : MeasurableSpace Ω) (hB : B ≤ mΩ) (hC : C ≤ mΩ)
    (X : Ω → ℝ≥0∞) (hX : Measurable[mΩ] X)
    (hIndep : Indep C (MeasurableSpace.comap X inferInstance ⊔ B) P)
    (A D : Set Ω) (hA : MeasurableSet[B] A) (hD : MeasurableSet[C] D) :
    letI : MeasurableSpace Ω := mΩ
    let Y := sourcePositiveConditionalCandidate P B hB X hX
    ((∫⁻ ω in A ∩ D, X ω ∂P)=P D*(∫⁻ ω in A, X ω ∂P)) ∧
      ((∫⁻ ω in A, X ω ∂P)=(∫⁻ ω in A, Y ω ∂P)) ∧
      ((∫⁻ ω in A ∩ D, Y ω ∂P)=P D*(∫⁻ ω in A, Y ω ∂P)) := by
  letI : MeasurableSpace Ω := mΩ
  let H := MeasurableSpace.comap X inferInstance ⊔ B
  letI : MeasurableSpace Ω := mΩ
  have hBH : B ≤ H := le_sup_right
  have hXH : Measurable[H] X := Measurable.of_comap_le le_sup_left
  have hy := sourcePositiveCandidate_measurable P B hB X hX
  refine ⟨sourceEnlargement_positive_rectangle_factor P B C H hB hC hBH X hX hXH hIndep A D hA hD,
    (sourcePositiveCandidate_setLIntegral_eq P B hB X hX A hA).symm,?_⟩
  exact sourceEnlargement_positive_rectangle_factor P B C H hB hC hBH _
    (hy.mono hB le_rfl) (hy.mono hBH le_rfl) hIndep A D hA hD

end ProSto.Conditioning
