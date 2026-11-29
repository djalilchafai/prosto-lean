import ProSto.Conditioning.SourceConditionalEssentialSupremumProperties
import ProSto.Conditioning.SourcePositiveConditionalBasicProperties

/-! The conditional (1,infinity) inequality with the constructed fiber
essential supremum. No conditional bound, kernel or factorization is an input. -/
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
noncomputable section
namespace ProSto.Conditioning

 theorem sourcePositiveCandidate_holder_one_top
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (U V : Ω → ℝ≥0∞)
    (hU : Measurable[mΩ] U) (hV : Measurable[mΩ] V) :
    sourcePositiveConditionalCandidate P B hB (fun ω => U ω * V ω) (hU.mul hV) ≤ᵐ[P]
      fun ω => sourcePositiveConditionalCandidate P B hB U hU ω *
        sourceConditionalEssentialSupremum (mΩ := mΩ) P B hB V hV ω := by
  letI : MeasurableSpace Ω := mΩ
  letI : MeasurableSpace (ULift.{0} Ω) := MeasurableSpace.comap ULift.down B
  let N := sourceConditionalEssentialSupremum (mΩ := mΩ) P B hB V hV
  obtain ⟨hN,hVN,hmin⟩ := sourceConditionalEssentialSupremum_properties P B hB V hV
  have hup := sourceSubtribuLift_measurable B hB
  have hDown : @Measurable (ULift.{0} Ω) Ω (MeasurableSpace.comap ULift.down B) B ULift.down :=
    measurable_iff_comap_le.mpr le_rfl
  have hn : Measurable (fun y : ULift.{0} Ω => N y.down) := hN.comp hDown
  let W : Ω → ℝ≥0∞ × ℝ≥0∞ := fun ω => (U ω,V ω)
  obtain ⟨K,hK,hj,hu,hpos,hbounded,hmean⟩ :=
    conditionalLaw_source_theorem P W (ULift.up : Ω → ULift.{0} Ω) (hU.prodMk hV) hup
  letI : IsMarkovKernel K := hK
  have hpair : Measurable (fun ω => (ULift.up ω,W ω)) := hup.prodMk (hU.prodMk hV)
  have hev : MeasurableSet {z : ULift.{0} Ω × (ℝ≥0∞ × ℝ≥0∞) | z.2.2 ≤ N z.1.down} :=
    measurableSet_le (measurable_snd.comp measurable_snd) (hn.comp measurable_fst)
  have hevAE : ∀ᵐ z ∂(P.map (fun ω => (ULift.up ω,W ω))), z.2.2 ≤ N z.1.down :=
    (ae_map_iff hpair.aemeasurable hev).mpr hVN
  rw [hj] at hevAE
  have hfib := Measure.ae_ae_of_ae_compProd hevAE
  have hfibOrig := ae_of_ae_map hup.aemeasurable hfib
  have ht := hpos (fun z : ℝ≥0∞ × ℝ≥0∞ => z.1*z.2) (measurable_fst.mul measurable_snd)
  have hx := hpos (fun z : ℝ≥0∞ × ℝ≥0∞ => z.1) measurable_fst
  rw [sourceSubtribuLift_comap] at ht hx
  filter_upwards [ht,hx,hfibOrig,
    sourcePositiveCandidate_ae_eq_condLExp P B hB (fun ω => U ω*V ω) (hU.mul hV),
    sourcePositiveCandidate_ae_eq_condLExp P B hB U hU] with ω ht hx hfib he hex
  rw [he,hex]
  change P⁻[(fun ω => U ω*V ω) | B] ω ≤ _
  change P⁻[(fun ω => U ω*V ω) | B] ω = _ at ht
  change P⁻[U | B] ω = _ at hx
  rw [ht,hx]
  change (∫⁻ z, z.1*z.2 ∂K (ULift.up ω)) ≤ (∫⁻ z, z.1 ∂K (ULift.up ω))*N ω
  calc
    _ ≤ ∫⁻ z, z.1*N ω ∂K (ULift.up ω) := lintegral_mono_ae
      (hfib.mono fun z hz => mul_le_mul_right hz z.1)
    _ = _ := lintegral_mul_const _ measurable_fst

end ProSto.Conditioning
