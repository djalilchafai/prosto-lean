import ProSto.Conditioning.SourceConvexSignedExtendedUnconditional

/-! Labelled signed-extended-expectation convention companion for the
ambiguous convex archive. No unique source reading or archive closure is
asserted. Original L1 inputs and arbitrary finite convex functions suffice. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
noncomputable section
namespace ProSto.Conditioning

theorem sourceSignedExtendedConditional_measurable
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (Y : Ω → ℝ) (hy : AEMeasurable Y P)
    (hn : Integrable (fun ω => max (-Y ω) 0) P) :
    letI : MeasurableSpace Ω := mΩ
    Measurable[B] (sourceSignedExtendedConditionalExpectation (mΩ:=mΩ) P B hB Y hy hn) := by
  letI : MeasurableSpace Ω := mΩ
  have hU : AEMeasurable (fun ω => ENNReal.ofReal (max (Y ω) 0)) P :=
    ENNReal.measurable_ofReal.comp_aemeasurable (hy.max aemeasurable_const)
  have hp := sourcePositiveCandidate_measurable P B hB (hU.mk _) hU.measurable_mk
  exact hp.coe_ereal_ennreal.sub
    (measurable_coe_real_ereal.comp (sourceSignedCandidate_properties P B hB _ hn).1)

theorem sourceSignedExtendedConditional_ne_bot
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (Y : Ω → ℝ) (hy : AEMeasurable Y P)
    (hn : Integrable (fun ω => max (-Y ω) 0) P) (ω : Ω) :
    letI : MeasurableSpace Ω := mΩ
    sourceSignedExtendedConditionalExpectation P B hB Y hy hn ω≠⊥ := by
  letI : MeasurableSpace Ω := mΩ
  simp [sourceSignedExtendedConditionalExpectation,sub_eq_add_neg,EReal.add_eq_bot_iff]

theorem sourceSignedExtendedConditional_congr_ae
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (Y Z : Ω → ℝ)
    (hy : AEMeasurable Y P) (hz : AEMeasurable Z P)
    (hn : Integrable (fun ω => max (-Y ω) 0) P)
    (hm : Integrable (fun ω => max (-Z ω) 0) P) (he : Y =ᵐ[P] Z) :
    letI : MeasurableSpace Ω := mΩ
    sourceSignedExtendedConditionalExpectation P B hB Y hy hn =ᵐ[P]
      sourceSignedExtendedConditionalExpectation P B hB Z hz hm := by
  letI : MeasurableSpace Ω := mΩ
  have hp := sourcePositiveAECandidate_congr_ae P B hB _ _
    (ENNReal.measurable_ofReal.comp_aemeasurable (hy.max (aemeasurable_const (b:= (0:ℝ)))))
    (ENNReal.measurable_ofReal.comp_aemeasurable (hz.max (aemeasurable_const (b:= (0:ℝ)))))
    (he.mono fun ω h => congrArg (fun y : ℝ => ENNReal.ofReal (max y 0)) h)
  have hneg := sourceSignedCandidate_congr_ae P B hB _ _ hn hm
    (he.mono fun ω h => congrArg (fun y : ℝ => max (-y) 0) h)
  filter_upwards [hp,hneg] with ω hp hn
  exact congrArg₂ (fun (u : ℝ≥0∞) (v : ℝ) => u.toEReal-(v : EReal)) hp hn

theorem sourceSignedExtendedConditional_of_integrable
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (Y : Ω → ℝ) (hi : Integrable Y P) :
    letI : MeasurableSpace Ω := mΩ
    sourceSignedExtendedConditionalExpectation P B hB Y hi.aemeasurable hi.neg.pos_part =ᵐ[P]
      fun ω => (sourceSignedConditionalCandidate P B hB Y hi ω : EReal) := by
  letI : MeasurableSpace Ω := mΩ
  have hp := sourceConvexNormalization_integrable_positive P B hB (fun ω => max (Y ω) 0)
    hi.pos_part (Eventually.of_forall fun _ => le_max_right _ _)
  obtain ⟨hnp,hnn,he⟩ := sourceConvexNormalization_signed_parts P B hB Y hi
  filter_upwards [hp,hnp,he] with ω hp hnp he
  unfold sourceSignedExtendedConditionalExpectation
  rw [hp]
  change (ENNReal.ofReal (sourceSignedConditionalCandidate P B hB (fun ω => max (Y ω) 0) hi.pos_part ω) : EReal)-_=_
  change 0 ≤ sourceSignedConditionalCandidate P B hB (fun ω => max (Y ω) 0) hi.pos_part ω at hnp
  rw [EReal.coe_ennreal_ofReal,max_eq_left hnp,←EReal.coe_sub,he]

/-- Both literal signed extended differences, with all auxiliary domains
and original-P conditional versions derived from primitive original L1. -/
theorem sourceConvexArchive_signed_extended_L1_companion
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X : Ω → ℝ) (hi : Integrable X P)
    (φ : ℝ → ℝ) (hφ : ConvexOn ℝ univ φ) :
    letI : MeasurableSpace Ω := mΩ
    let hn := sourceConvexExtended_negative_part_integrable P X hi φ hφ
    let hy := sourceConvexSignedExtended_image_aemeasurable P X hi φ hφ
    let C := sourceSignedExtendedConditionalExpectation P B hB (fun ω => φ (X ω)) hy hn
    AEMeasurable (fun ω => φ (X ω)) P ∧
      Integrable (fun ω => max (-φ (X ω)) 0) P ∧
      Measurable[B] C ∧ (∀ ω,C ω≠⊥) ∧
      Integrable (sourceSignedConditionalCandidate P B hB (fun ω => max (-φ (X ω)) 0) hn) P ∧
      (0 ≤ᵐ[P] sourceSignedConditionalCandidate P B hB (fun ω => max (-φ (X ω)) 0) hn) ∧
      (sourceConvexArchiveExtendedDispersion P X φ hφ).toEReal=
        sourceSignedExtendedExpectation P (fun ω => φ (X ω))-(φ (∫ ω,X ω ∂P) : EReal) ∧
      ((fun ω => (sourceConvexArchiveExtendedConditionalGap P B hB X hi φ hφ ω).toEReal) =ᵐ[P]
        fun ω => C ω-(φ (sourceSignedConditionalCandidate P B hB X hi ω) : EReal)) := by
  letI : MeasurableSpace Ω := mΩ
  dsimp only
  refine ⟨sourceConvexSignedExtended_image_aemeasurable P X hi φ hφ,
    sourceConvexExtended_negative_part_integrable P X hi φ hφ,
    sourceSignedExtendedConditional_measurable P B hB _ _ _,
    sourceSignedExtendedConditional_ne_bot P B hB _ _ _,
    (sourceSignedCandidate_properties P B hB _ _).2.1,
    sourceSignedCandidate_nonneg P B hB _ _ (Eventually.of_forall fun _ => le_max_right _ _),
    sourceConvexSignedExtended_dispersion P X hi φ hφ,
    sourceConvexSignedExtended_conditional_gap P B hB X hi φ hφ⟩

theorem sourceConvexArchive_signed_extended_L2_companion
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X : Ω → ℝ) (hi : MemLp X 2 P)
    (φ : ℝ → ℝ) (hφ : ConvexOn ℝ univ φ) :
    letI : MeasurableSpace Ω := mΩ
    (sourceConvexArchiveExtendedDispersion P X φ hφ).toEReal=
      sourceSignedExtendedExpectation P (fun ω => φ (X ω))-(φ (∫ ω,X ω ∂P) : EReal) ∧
    ((fun ω => (sourceConvexArchiveExtendedConditionalGap P B hB X (hi.integrable (by norm_num)) φ hφ ω).toEReal) =ᵐ[P]
      fun ω => sourceSignedExtendedConditionalExpectation P B hB (fun ω => φ (X ω))
        (sourceConvexSignedExtended_image_aemeasurable P X (hi.integrable (by norm_num)) φ hφ)
        (sourceConvexExtended_negative_part_integrable P X (hi.integrable (by norm_num)) φ hφ) ω-
        (φ (sourceSignedConditionalCandidate P B hB X (hi.integrable (by norm_num)) ω) : EReal)) :=
  by
  letI : MeasurableSpace Ω := mΩ
  exact ⟨sourceConvexSignedExtended_dispersion P X (hi.integrable (by norm_num)) φ hφ,
    sourceConvexSignedExtended_conditional_gap P B hB X (hi.integrable (by norm_num)) φ hφ⟩

end ProSto.Conditioning
