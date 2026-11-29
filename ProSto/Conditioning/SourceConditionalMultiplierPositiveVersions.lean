import ProSto.Conditioning.SourceConditionalMultiplierPositivePullout

/-! Positive multiplier statements on the full original AE-measurable input
class, without completing either sigma-algebra or imposing raw measurability.
The actual source candidate is evaluated at a derived measurable version. -/
open MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace ProSto.Conditioning

def sourcePositiveConditionalAECandidate {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : MeasurableSpace Ω) (hB : B ≤ mΩ)
    (X : Ω → ℝ≥0∞) (hX : AEMeasurable X P) : Ω → ℝ≥0∞ :=
  sourcePositiveConditionalCandidate P B hB (hX.mk X) hX.measurable_mk

 theorem sourcePositiveAECandidate_eq_raw
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X W : Ω → ℝ≥0∞)
    (hX : AEMeasurable X P) (hW : Measurable[mΩ] W) (he : X =ᵐ[P] W) :
    sourcePositiveConditionalAECandidate (mΩ:=mΩ) P B hB X hX =ᵐ[P]
      sourcePositiveConditionalCandidate P B hB W hW := by
  letI : MeasurableSpace Ω := mΩ
  exact sourcePositiveCandidate_congr_ae P B hB _ _ hX.measurable_mk hW
    (hX.ae_eq_mk.symm.trans he)

 theorem sourcePositiveAECandidate_congr_ae
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X W : Ω → ℝ≥0∞)
    (hX : AEMeasurable X P) (hW : AEMeasurable W P) (he : X =ᵐ[P] W) :
    sourcePositiveConditionalAECandidate (mΩ:=mΩ) P B hB X hX =ᵐ[P]
      sourcePositiveConditionalAECandidate (mΩ:=mΩ) P B hB W hW := by
  letI : MeasurableSpace Ω := mΩ
  exact sourcePositiveCandidate_congr_ae P B hB _ _ hX.measurable_mk hW.measurable_mk
    (hX.ae_eq_mk.symm.trans (he.trans hW.ae_eq_mk))

 theorem sourcePositiveAECandidate_multiplier_approximation
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X Z : Ω → ℝ≥0∞)
    (hX : AEMeasurable X P) (hZ : Measurable[B] Z) :
    (∫⁻ ω, X ω*Z ω ∂P) =
      ∫⁻ ω, sourcePositiveConditionalAECandidate (mΩ:=mΩ) P B hB X hX ω*Z ω ∂P := by
  letI : MeasurableSpace Ω := mΩ
  calc
    _ = ∫⁻ ω, hX.mk X ω*Z ω ∂P := lintegral_congr_ae
      (hX.ae_eq_mk.mono fun ω h => congrArg (fun x : ℝ≥0∞ => x*Z ω) h)
    _ = _ := sourcePositiveCandidate_multiplier_approximation P B hB _ hX.measurable_mk Z hZ

 theorem sourcePositiveAECandidate_multiplier_pullout
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X Z : Ω → ℝ≥0∞)
    (hX : AEMeasurable X P) (hZ : Measurable[B] Z) :
    sourcePositiveConditionalAECandidate (mΩ:=mΩ) P B hB (fun ω => X ω*Z ω)
      (hX.mul (hZ.mono hB le_rfl).aemeasurable) =ᵐ[P]
      fun ω => Z ω*sourcePositiveConditionalAECandidate (mΩ:=mΩ) P B hB X hX ω := by
  letI : MeasurableSpace Ω := mΩ
  have he : (fun ω => X ω*Z ω) =ᵐ[P] fun ω => hX.mk X ω*Z ω :=
    hX.ae_eq_mk.mono fun ω h => congrArg (fun x : ℝ≥0∞ => x*Z ω) h
  exact (sourcePositiveAECandidate_eq_raw P B hB _ _
    (hX.mul (hZ.mono hB le_rfl).aemeasurable)
    (hX.measurable_mk.mul (hZ.mono hB le_rfl)) he).trans
    (sourcePositiveCandidate_multiplier_pullout P B hB _ hX.measurable_mk Z hZ)

 theorem sourceMultiplier_aemeasurable_of_trim
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (Z : Ω → ℝ≥0∞)
    (hZ : AEMeasurable Z (P.trim hB)) : AEMeasurable Z P := by
  letI : MeasurableSpace Ω := mΩ
  have he : Z =ᵐ[P] hZ.mk Z := ae_eq_of_ae_eq_trim hZ.ae_eq_mk
  exact (hZ.measurable_mk.mono hB le_rfl).aemeasurable.congr he.symm

 theorem sourcePositiveAECandidate_multiplier_pullout_ae
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X Z : Ω → ℝ≥0∞)
    (hX : AEMeasurable X P) (hZ : AEMeasurable Z (P.trim hB)) :
    sourcePositiveConditionalAECandidate (mΩ:=mΩ) P B hB (fun ω => X ω*Z ω)
      (hX.mul (sourceMultiplier_aemeasurable_of_trim (mΩ:=mΩ) P B hB Z hZ)) =ᵐ[P]
      fun ω => Z ω*sourcePositiveConditionalAECandidate (mΩ:=mΩ) P B hB X hX ω := by
  letI : MeasurableSpace Ω := mΩ
  let W := hZ.mk Z
  have hmW : Measurable[B] W := hZ.measurable_mk
  have he : Z =ᵐ[P] W := ae_eq_of_ae_eq_trim hZ.ae_eq_mk
  have heX : (fun ω => X ω*Z ω) =ᵐ[P] fun ω => X ω*W ω :=
    he.mono fun ω h => congrArg (fun z : ℝ≥0∞ => X ω*z) h
  have hc := sourcePositiveAECandidate_congr_ae P B hB _ _
    (hX.mul (sourceMultiplier_aemeasurable_of_trim (mΩ:=mΩ) P B hB Z hZ))
    (hX.mul (hmW.mono hB le_rfl).aemeasurable) heX
  filter_upwards [he,hc,sourcePositiveAECandidate_multiplier_pullout P B hB X W hX hmW]
    with ω hz hc hh
  change sourcePositiveConditionalAECandidate P B hB (fun ω => X ω*Z ω)
    (hX.mul (sourceMultiplier_aemeasurable_of_trim (mΩ:=mΩ) P B hB Z hZ)) ω =
      sourcePositiveConditionalAECandidate P B hB (fun ω => X ω*W ω)
        (hX.mul (hmW.mono hB le_rfl).aemeasurable) ω at hc
  rw [hc,hh,hz]

end ProSto.Conditioning
