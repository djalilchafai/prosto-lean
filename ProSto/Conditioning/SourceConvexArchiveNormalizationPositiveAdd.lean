import ProSto.Conditioning.SourceConvexArchiveExtendedSourceCompanion

/-! Actual extended-positive conditional addition and finite positive
embedding, on original-P AE input classes. These prerequisites do not
assume a normalization identity or any convex moment. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
noncomputable section
namespace ProSto.Conditioning

theorem sourceConvexNormalization_positive_add
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (U V : Ω → ℝ≥0∞)
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    sourcePositiveConditionalAECandidate (mΩ:=mΩ) P B hB (fun ω => U ω+V ω) (hU.add hV) =ᵐ[P]
      fun ω => sourcePositiveConditionalAECandidate (mΩ:=mΩ) P B hB U hU ω+
        sourcePositiveConditionalAECandidate (mΩ:=mΩ) P B hB V hV ω := by
  letI : MeasurableSpace Ω := mΩ
  have he : (fun ω => U ω+V ω) =ᵐ[P] fun ω => hU.mk U ω+hV.mk V ω := by
    filter_upwards [hU.ae_eq_mk,hV.ae_eq_mk] with ω hu hv
    rw [hu,hv]
  have hc := sourcePositiveAECandidate_eq_raw P B hB _ _ (hU.add hV)
    (hU.measurable_mk.add hV.measurable_mk) he
  exact hc.trans (sourcePositiveCandidate_add P B hB _ _ hU.measurable_mk hV.measurable_mk)

theorem sourceConvexNormalization_integrable_positive
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (u : Ω → ℝ) (hi : Integrable u P)
    (hp : 0 ≤ᵐ[P] u) :
    sourcePositiveConditionalAECandidate (mΩ:=mΩ) P B hB (fun ω => ENNReal.ofReal (u ω))
      (ENNReal.measurable_ofReal.comp_aemeasurable hi.aemeasurable) =ᵐ[P]
      fun ω => ENNReal.ofReal (sourceSignedConditionalCandidate P B hB u hi ω) := by
  letI : MeasurableSpace Ω := mΩ
  exact (sourcePositiveAECandidate_eq_raw P B hB _ _
    (ENNReal.measurable_ofReal.comp_aemeasurable hi.aemeasurable)
    (sourceIntegrableOfReal_measurable P u hi) (sourceIntegrableOfReal_ae_eq P u hi).symm).trans
      (sourcePositiveOfIntegrable_ae_eq_ofReal_signed P B hB u hi hp)

theorem sourceConvexNormalization_finite_sub_congr
    (A D : ℝ≥0∞) (r s c d : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hadd : A+ENNReal.ofReal c=D+ENNReal.ofReal d) (hcenter : r+c=s+d) :
    A-ENNReal.ofReal r=D-ENNReal.ofReal s := by
  calc
    _ = (A+ENNReal.ofReal c)-(ENNReal.ofReal r+ENNReal.ofReal c) :=
      (ENNReal.add_sub_add_eq_sub_right ENNReal.ofReal_ne_top).symm
    _ = (D+ENNReal.ofReal d)-(ENNReal.ofReal s+ENNReal.ofReal d) := by
      rw [hadd,←ENNReal.ofReal_add hr hc,hcenter,ENNReal.ofReal_add hs hd]
    _ = _ := ENNReal.add_sub_add_eq_sub_right ENNReal.ofReal_ne_top

end ProSto.Conditioning
