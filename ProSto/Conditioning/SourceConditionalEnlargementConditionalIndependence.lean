import ProSto.Conditioning.SourceConditionalEnlargementConditionalEvent

/-! Actual conditional-independence footnote609–610 as original-space
conditional-event factorization. State spaces and the conditioning sigma
algebra are arbitrary; no regular conditional law or countability is assumed.
Null-measurable preimages are derived from the original AE-measurable input. -/
open MeasureTheory ProbabilityTheory Set Filter
noncomputable section
namespace ProSto.Conditioning

def SourceConditionalIndependentOfSigma {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace E] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (C : MeasurableSpace Ω) (hC : C ≤ mΩ)
    (X : Ω → E) (hX : AEMeasurable[mΩ] X P) : Prop :=
  ∀ (U : Set E) (hU : MeasurableSet U) (D : Set Ω) (hD : MeasurableSet[C] D),
    sourceConditionalEventProbability (mΩ:=mΩ) P B hB (X ⁻¹' U ∩ D)
      ((hX.nullMeasurableSet_preimage hU).inter (hC D hD).nullMeasurableSet) =ᵐ[P]
      fun ω => sourceConditionalEventProbability (mΩ:=mΩ) P B hB (X ⁻¹' U)
        (hX.nullMeasurableSet_preimage hU) ω *
        sourceConditionalEventProbability (mΩ:=mΩ) P B hB D (hC D hD).nullMeasurableSet ω

 theorem sourceConditionalIndependentOfSigma_of_indep_join
    {Ω E : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (B C : MeasurableSpace Ω)
    (hB : B ≤ mΩ) (hC : C ≤ mΩ) (X : Ω → E) (hX : AEMeasurable[mΩ] X P)
    (hIndep : Indep C (MeasurableSpace.comap X inferInstance ⊔ B) P) :
    SourceConditionalIndependentOfSigma (mΩ:=mΩ) P B hB C hC X hX := by
  letI : MeasurableSpace Ω := mΩ
  intro U hU D hD
  let A := X ⁻¹' U
  have ha : NullMeasurableSet A P := hX.nullMeasurableSet_preimage hU
  have had : NullMeasurableSet (A ∩ D) P := ha.inter (hC D hD).nullMeasurableSet
  let I := A.indicator (fun _ => (1:ℝ))
  have hi : Integrable I P := sourceEventIndicator_integrable P A ha
  have hmBase : Measurable[MeasurableSpace.comap X inferInstance] X := Measurable.of_comap_le le_rfl
  have hmI : Measurable[MeasurableSpace.comap X inferInstance] I := measurable_const.indicator (hmBase hU)
  have hindI : Indep C (MeasurableSpace.comap I inferInstance ⊔ B) P :=
    indep_of_indep_of_le_right hIndep (sup_le (hmI.comap_le.trans le_sup_left) le_sup_right)
  have hp := sourceSignedCandidate_enlargement_conditional_event P B C hB hC I hi hindI D hD
  have hEq : D.indicator I=(A ∩ D).indicator (fun _ => (1:ℝ)) := by
    funext ω
    by_cases hωA : ω ∈ A <;> by_cases hωD : ω ∈ D <;> simp [I,Set.indicator,hωA,hωD]
  have he := sourceSignedCandidate_congr_ae P B hB (D.indicator I) ((A ∩ D).indicator (fun _ => (1:ℝ)))
    (hi.indicator (hC D hD)) (sourceEventIndicator_integrable P (A ∩ D) had)
      (Eventually.of_forall (congrFun hEq))
  have hleft : sourceConditionalEventProbability P B hB (A ∩ D) had =ᵐ[P]
      fun ω => P.real D*sourceConditionalEventProbability P B hB A ha ω := he.symm.trans hp
  have hright := sourceConditionalEventProbability_independent_sigma P B C hB hC
    (indep_of_indep_of_le_right hIndep le_sup_right) D hD
  filter_upwards [hleft,hright] with ω hl hr
  rw [hl,hr,mul_comm]

 theorem sourceConditionalIndependentOfSigma_event_factorization
    {Ω E : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (B C : MeasurableSpace Ω)
    (hB : B ≤ mΩ) (hC : C ≤ mΩ) (X : Ω → E) (hX : AEMeasurable[mΩ] X P)
    (hIndep : Indep C (MeasurableSpace.comap X inferInstance ⊔ B) P)
    (A D : Set Ω) (hA : MeasurableSet[MeasurableSpace.comap X inferInstance] A)
    (hD : MeasurableSet[C] D) :
    letI : MeasurableSpace Ω := mΩ
    ∃ hANull : NullMeasurableSet A P,
      sourceConditionalEventProbability P B hB (A ∩ D) (hANull.inter (hC D hD).nullMeasurableSet) =ᵐ[P]
        fun ω => sourceConditionalEventProbability P B hB A hANull ω *
          sourceConditionalEventProbability P B hB D (hC D hD).nullMeasurableSet ω := by
  letI : MeasurableSpace Ω := mΩ
  rcases hA with ⟨U,hU,rfl⟩
  exact ⟨hX.nullMeasurableSet_preimage hU,
    sourceConditionalIndependentOfSigma_of_indep_join P B C hB hC X hX hIndep U hU D hD⟩

end ProSto.Conditioning
