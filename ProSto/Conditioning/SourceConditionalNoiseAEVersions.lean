import ProSto.Conditioning.SourceConditionalNoiseSourceTheorem
import ProSto.Conditioning.SourceConditionalMultiplierPositiveVersions
import ProSto.Conditioning.SourceSignedConditionalBasicProperties

/-! Original-P AE input classes for independent-noise averaging. Raw versions,
independence transport and parameter-average invariance are derived; the
conditioning measure is the original P, not its trim or completion. -/
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
noncomputable section
namespace ProSto.Conditioning

-- For arbitrary measurable codomains, record the sub-sigma version class
-- explicitly on ORIGINAL P. This is the input measurability property itself;
-- no chosen version, independence law or conditional identity is supplied.
def SourceNoiseOriginalPMeasurable {Ω F : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace F] (P : Measure Ω) (B : MeasurableSpace Ω) (Y : Ω → F) : Prop :=
  ∃ Y0 : Ω → F, Measurable[B] Y0 ∧ Y =ᵐ[P] Y0

noncomputable def SourceNoiseOriginalPMeasurable.mk {Ω F : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace F] {P : Measure Ω} {B : MeasurableSpace Ω}
    (Y : Ω → F) (hY : SourceNoiseOriginalPMeasurable (mΩ:=mΩ) P B Y) : Ω → F := Classical.choose hY

 theorem SourceNoiseOriginalPMeasurable.measurable_mk {Ω F : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace F] {P : Measure Ω} {B : MeasurableSpace Ω} {Y : Ω → F}
    (hY : SourceNoiseOriginalPMeasurable (mΩ:=mΩ) P B Y) : Measurable[B] (SourceNoiseOriginalPMeasurable.mk (mΩ:=mΩ) Y hY) :=
  (Classical.choose_spec hY).1

 theorem SourceNoiseOriginalPMeasurable.ae_eq_mk {Ω F : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace F] {P : Measure Ω} {B : MeasurableSpace Ω} {Y : Ω → F}
    (hY : SourceNoiseOriginalPMeasurable (mΩ:=mΩ) P B Y) : Y =ᵐ[P] SourceNoiseOriginalPMeasurable.mk (mΩ:=mΩ) Y hY :=
  (Classical.choose_spec hY).2

 theorem sourceNoiseAE_measurable_comp {Ω F G : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace F] [MeasurableSpace G] (P : Measure Ω) (B : MeasurableSpace Ω)
    (Y : Ω → F) (hY : SourceNoiseOriginalPMeasurable (mΩ:=mΩ) P B Y) (g : F → G) (hg : Measurable g) :
    SourceNoiseOriginalPMeasurable (mΩ:=mΩ) P B (fun ω => g (Y ω)) :=
  ⟨fun ω => g (SourceNoiseOriginalPMeasurable.mk (mΩ:=mΩ) Y hY ω),hg.comp (SourceNoiseOriginalPMeasurable.measurable_mk (mΩ:=mΩ) hY),((SourceNoiseOriginalPMeasurable.ae_eq_mk (mΩ:=mΩ) hY)).mono fun _ h => congrArg g h⟩

 theorem sourceNoiseAE_of_measurable {Ω F : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace F] (P : Measure Ω) (B : MeasurableSpace Ω) (Y : Ω → F)
    (hY : Measurable[B] Y) : SourceNoiseOriginalPMeasurable (mΩ:=mΩ) P B Y := ⟨Y,hY,EventuallyEq.rfl⟩

 theorem sourceNoiseAE_class_congr {Ω F : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace F] (P : Measure Ω) (B : MeasurableSpace Ω) (Y Z : Ω → F)
    (hY : SourceNoiseOriginalPMeasurable (mΩ:=mΩ) P B Y) (he : Y =ᵐ[P] Z) :
    SourceNoiseOriginalPMeasurable (mΩ:=mΩ) P B Z :=
  ⟨SourceNoiseOriginalPMeasurable.mk (mΩ:=mΩ) Y hY,
    SourceNoiseOriginalPMeasurable.measurable_mk (mΩ:=mΩ) hY,
    he.symm.trans (SourceNoiseOriginalPMeasurable.ae_eq_mk (mΩ:=mΩ) hY)⟩

 theorem sourceNoiseAE_class_real_iff {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (B : MeasurableSpace Ω) (Y : Ω → ℝ) :
    SourceNoiseOriginalPMeasurable (mΩ:=mΩ) P B Y ↔ AEStronglyMeasurable[B] Y P := by
  letI : MeasurableSpace Ω := mΩ
  constructor
  · rintro ⟨Y0,hY0,he⟩
    exact hY0.stronglyMeasurable.aestronglyMeasurable.congr he.symm
  · intro hY
    exact ⟨hY.mk Y,hY.stronglyMeasurable_mk.measurable,hY.ae_eq_mk⟩

 theorem sourceNoiseAE_class_ennreal_iff {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (B : MeasurableSpace Ω) (Y : Ω → ℝ≥0∞) :
    SourceNoiseOriginalPMeasurable (mΩ:=mΩ) P B Y ↔ AEStronglyMeasurable[B] Y P := by
  letI : MeasurableSpace Ω := mΩ
  constructor
  · rintro ⟨Y0,hY0,he⟩
    exact hY0.stronglyMeasurable.aestronglyMeasurable.congr he.symm
  · intro hY
    exact ⟨hY.mk Y,hY.stronglyMeasurable_mk.measurable,hY.ae_eq_mk⟩

 theorem sourceNoiseAE_independence_congr
    {Ω E : Type*} [mΩ : MeasurableSpace Ω] [mE : MeasurableSpace E]
    (P : Measure Ω) (B : MeasurableSpace Ω) (X X' : Ω → E)
    (he : X =ᵐ[P] X') (hi : Indep (MeasurableSpace.comap X mE) B P) :
    Indep (MeasurableSpace.comap X' mE) B P := by
  have hp : @IndepFun Ω E Ω mΩ mE B X id P := by
    change Indep (MeasurableSpace.comap X mE) (MeasurableSpace.comap id B) P
    simpa only [MeasurableSpace.comap_id] using hi
  have hq := hp.congr he (EventuallyEq.rfl : id =ᵐ[P] id)
  change Indep (MeasurableSpace.comap X' mE) (MeasurableSpace.comap id B) P at hq
  simpa only [MeasurableSpace.comap_id] using hq

 theorem sourceNoiseAE_observation_aemeasurable
    {Ω E F G : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E]
    [MeasurableSpace F] [MeasurableSpace G]
    (P : Measure Ω) (B : MeasurableSpace Ω) (hB : B ≤ mΩ)
    (X : Ω → E) (Y : Ω → F) (hX : AEMeasurable[mΩ] X P)
    (hY : SourceNoiseOriginalPMeasurable (mΩ:=mΩ) P B Y) (f : E × F → G) (hf : Measurable f) :
    AEMeasurable[mΩ] (fun ω => f (X ω,Y ω)) P := by
  have hYa : AEMeasurable[mΩ] Y P :=
    ⟨SourceNoiseOriginalPMeasurable.mk (mΩ:=mΩ) Y hY,((SourceNoiseOriginalPMeasurable.measurable_mk (mΩ:=mΩ) hY)).mono hB le_rfl,(SourceNoiseOriginalPMeasurable.ae_eq_mk (mΩ:=mΩ) hY)⟩
  exact hf.comp_aemeasurable (hX.prodMk hYa)

 theorem sourceNoiseAE_signedAverage_congr
    {Ω E F : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X X' : Ω → E)
    (he : X =ᵐ[P] X') (f : E × F → ℝ) (y : F) :
    sourceConditionalNoiseSignedAverage P X f y=sourceConditionalNoiseSignedAverage P X' f y :=
  integral_congr_ae (he.mono fun ω h => congrArg (fun x => f (x,y)) h)

 theorem sourceNoiseAE_positiveAverage_congr
    {Ω E F : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X X' : Ω → E)
    (he : X =ᵐ[P] X') (f : E × F → ℝ≥0∞) (y : F) :
    sourceConditionalNoisePositiveAverage P X f y=sourceConditionalNoisePositiveAverage P X' f y :=
  lintegral_congr_ae (he.mono fun ω h => congrArg (fun x => f (x,y)) h)

 theorem sourceNoiseAE_signedAverage_measurable
    {Ω E F : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace F]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → E) (hX : AEMeasurable[mΩ] X P)
    (f : E × F → ℝ) (hf : Measurable f) :
    Measurable (sourceConditionalNoiseSignedAverage P X f) := by
  have he : sourceConditionalNoiseSignedAverage P X f=
      sourceConditionalNoiseSignedAverage P (hX.mk X) f :=
    funext (sourceNoiseAE_signedAverage_congr P X (hX.mk X) hX.ae_eq_mk f)
  rw [he]
  exact sourceConditionalNoiseSignedAverage_measurable P (hX.mk X) hX.measurable_mk f hf

 theorem sourceNoiseAE_positiveAverage_measurable
    {Ω E F : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace F]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → E) (hX : AEMeasurable[mΩ] X P)
    (f : E × F → ℝ≥0∞) (hf : Measurable f) :
    Measurable (sourceConditionalNoisePositiveAverage P X f) := by
  have he : sourceConditionalNoisePositiveAverage P X f=
      sourceConditionalNoisePositiveAverage P (hX.mk X) f :=
    funext (sourceNoiseAE_positiveAverage_congr P X (hX.mk X) hX.ae_eq_mk f)
  rw [he]
  exact sourceConditionalNoisePositiveAverage_measurable P (hX.mk X) hX.measurable_mk f hf

end ProSto.Conditioning
