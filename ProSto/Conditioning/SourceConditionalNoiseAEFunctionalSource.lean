import ProSto.Conditioning.SourceConditionalNoiseAEVersions
import ProSto.Conditioning.SourceConditionalNoiseFunctionalSourceTheorem

/-! The archived functional-monotone-class route extended to independent-noise averaging for original-P AE-measurable X and original-P
B-AE-measurable Y. Actual versions and independence are derived. The parameter
average uses original X and P, and only original f(X,Y) needs a signed moment. -/
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
noncomputable section
namespace ProSto.Conditioning

 theorem sourceConditionalNoise_functional_original_ae_positive_source
    {Ω E F : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace F]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : MeasurableSpace Ω) (hB : B ≤ mΩ)
    (X : Ω → E) (Y : Ω → F) (hX : AEMeasurable[mΩ] X P) (hY : SourceNoiseOriginalPMeasurable (mΩ:=mΩ) P B Y)
    (hIndep : Indep (MeasurableSpace.comap X inferInstance) B P)
    (f : E × F → ℝ≥0∞) (hf : Measurable f) :
    letI : MeasurableSpace Ω := mΩ
    SourceNoiseOriginalPMeasurable (mΩ:=mΩ) P B (fun ω => sourceConditionalNoisePositiveAverage P X f (Y ω)) ∧
    (sourcePositiveConditionalAECandidate P B hB (fun ω => f (X ω,Y ω))
      (sourceNoiseAE_observation_aemeasurable P B hB X Y hX hY f hf) =ᵐ[P]
      fun ω => sourceConditionalNoisePositiveAverage P X f (Y ω)) := by
  letI : MeasurableSpace Ω := mΩ
  let X0 := hX.mk X
  let Y0 := SourceNoiseOriginalPMeasurable.mk (mΩ:=mΩ) Y hY
  have hm : Measurable (fun ω => f (X0 ω,Y0 ω)) :=
    hf.comp (hX.measurable_mk.prodMk (((SourceNoiseOriginalPMeasurable.measurable_mk (mΩ:=mΩ) hY)).mono hB le_rfl))
  have he : (fun ω => f (X ω,Y ω)) =ᵐ[P] fun ω => f (X0 ω,Y0 ω) := by
    filter_upwards [hX.ae_eq_mk,(SourceNoiseOriginalPMeasurable.ae_eq_mk (mΩ:=mΩ) hY)] with ω hx hy
    exact congrArg f (Prod.ext hx hy)
  have hind := sourceNoiseAE_independence_congr P B X X0 hX.ae_eq_mk hIndep
  have hr := sourceNoiseFunctional_positive_source P B hB X0 Y0 hX.measurable_mk
    (SourceNoiseOriginalPMeasurable.measurable_mk (mΩ:=mΩ) hY) hind f hf
  have hc := sourcePositiveAECandidate_eq_raw P B hB _ _
    (sourceNoiseAE_observation_aemeasurable P B hB X Y hX hY f hf) hm he
  have havg : (fun ω => sourceConditionalNoisePositiveAverage P X0 f (Y0 ω)) =ᵐ[P]
      fun ω => sourceConditionalNoisePositiveAverage P X f (Y ω) := by
    filter_upwards [(SourceNoiseOriginalPMeasurable.ae_eq_mk (mΩ:=mΩ) hY)] with ω hy
    rw [hy]
    exact (sourceNoiseAE_positiveAverage_congr P X X0 hX.ae_eq_mk f (Y0 ω)).symm
  exact ⟨sourceNoiseAE_measurable_comp P B Y hY _ (sourceNoiseAE_positiveAverage_measurable P X hX f hf),
    hc.trans (hr.trans havg)⟩

 theorem sourceConditionalNoise_functional_original_ae_signed_source
    {Ω E F : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace F]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : MeasurableSpace Ω) (hB : B ≤ mΩ)
    (X : Ω → E) (Y : Ω → F) (hX : AEMeasurable[mΩ] X P) (hY : SourceNoiseOriginalPMeasurable (mΩ:=mΩ) P B Y)
    (hIndep : Indep (MeasurableSpace.comap X inferInstance) B P)
    (f : E × F → ℝ) (hf : Measurable f) (hi : Integrable (fun ω => f (X ω,Y ω)) P) :
    letI : MeasurableSpace Ω := mΩ
    SourceNoiseOriginalPMeasurable (mΩ:=mΩ) P B (fun ω => sourceConditionalNoiseSignedAverage P X f (Y ω)) ∧
      Integrable (fun ω => sourceConditionalNoiseSignedAverage P X f (Y ω)) P ∧
      (∀ᵐ ω ∂P, Integrable (fun v => f (X v,Y ω)) P) ∧
      (sourceSignedConditionalCandidate P B hB (fun ω => f (X ω,Y ω)) hi =ᵐ[P]
        fun ω => sourceConditionalNoiseSignedAverage P X f (Y ω)) := by
  letI : MeasurableSpace Ω := mΩ
  let X0 := hX.mk X
  let Y0 := SourceNoiseOriginalPMeasurable.mk (mΩ:=mΩ) Y hY
  have he : (fun ω => f (X ω,Y ω)) =ᵐ[P] fun ω => f (X0 ω,Y0 ω) := by
    filter_upwards [hX.ae_eq_mk,(SourceNoiseOriginalPMeasurable.ae_eq_mk (mΩ:=mΩ) hY)] with ω hx hy
    exact congrArg f (Prod.ext hx hy)
  have hi0 : Integrable (fun ω => f (X0 ω,Y0 ω)) P := hi.congr he
  have hind := sourceNoiseAE_independence_congr P B X X0 hX.ae_eq_mk hIndep
  have hr := sourceConditionalNoise_functional_full_source P B hB X0 Y0 hX.measurable_mk
    (SourceNoiseOriginalPMeasurable.measurable_mk (mΩ:=mΩ) hY) hind f hf hi0
  have hc := sourceSignedCandidate_congr_ae P B hB _ _ hi hi0 he
  have havg : (fun ω => sourceConditionalNoiseSignedAverage P X0 f (Y0 ω)) =ᵐ[P]
      fun ω => sourceConditionalNoiseSignedAverage P X f (Y ω) := by
    filter_upwards [(SourceNoiseOriginalPMeasurable.ae_eq_mk (mΩ:=mΩ) hY)] with ω hy
    rw [hy]
    exact (sourceNoiseAE_signedAverage_congr P X X0 hX.ae_eq_mk f (Y0 ω)).symm
  refine ⟨sourceNoiseAE_measurable_comp P B Y hY _ (sourceNoiseAE_signedAverage_measurable P X hX f hf),
    hr.2.1.congr havg,?_,hc.trans (hr.2.2.2.trans havg)⟩
  filter_upwards [(SourceNoiseOriginalPMeasurable.ae_eq_mk (mΩ:=mΩ) hY),hr.2.2.1] with ω hy hh
  apply hh.congr
  filter_upwards [hX.ae_eq_mk] with v hx
  exact congrArg f (Prod.ext hx.symm hy.symm)

end ProSto.Conditioning
