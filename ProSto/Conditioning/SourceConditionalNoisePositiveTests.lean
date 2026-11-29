import ProSto.Conditioning.SourceConditionalNoiseAverage

/-! Literal Tonelli proof588–595 for all positive multipliers, including
infinite values. The joint law is derived from primitive independence. -/
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
noncomputable section
namespace ProSto.Conditioning

 theorem sourceConditionalNoise_positive_multiplier_identity
    {Ω E F : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace F]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : MeasurableSpace Ω) (hB : B ≤ mΩ)
    (X : Ω → E) (Y : Ω → F) (Z : Ω → ℝ≥0∞)
    (hX : Measurable[mΩ] X) (hY : Measurable[B] Y) (hZ : Measurable[B] Z)
    (hIndep : Indep (MeasurableSpace.comap X inferInstance) B P)
    (f : E × F → ℝ≥0∞) (hf : Measurable f) :
    letI : MeasurableSpace Ω := mΩ
    (∫⁻ ω, f (X ω,Y ω)*Z ω ∂P) =
      ∫⁻ ω, sourceConditionalNoisePositiveAverage P X f (Y ω)*Z ω ∂P := by
  letI : MeasurableSpace Ω := mΩ
  have hmYZ : Measurable (fun ω => (Y ω,Z ω)) :=
    (hY.mono hB le_rfl).prodMk (hZ.mono hB le_rfl)
  have hmXYZ : Measurable (fun ω => (X ω,(Y ω,Z ω))) := hX.prodMk hmYZ
  let H : E × (F × ℝ≥0∞) → ℝ≥0∞ := fun p => f (p.1,p.2.1)*p.2.2
  have hH : Measurable H :=
    (hf.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
      (measurable_snd.comp measurable_snd)
  haveI : IsProbabilityMeasure (P.map X) := inferInstance
  haveI : IsProbabilityMeasure (P.map (fun ω => (Y ω,Z ω))) :=
    inferInstance
  let G : F × ℝ≥0∞ → ℝ≥0∞ := fun yz => (∫⁻ x, f (x,yz.1) ∂P.map X)*yz.2
  have hG : Measurable G :=
    (hf.lintegral_prod_left'.comp measurable_fst).mul measurable_snd
  calc
    _ = ∫⁻ p, H p ∂P.map (fun ω => (X ω,(Y ω,Z ω))) := (lintegral_map hH hmXYZ).symm
    _ = ∫⁻ p, H p ∂(P.map X).prod (P.map (fun ω => (Y ω,Z ω))) := by
      rw [sourceConditionalNoise_triple_law P B hB X Y Z hX hY hZ hIndep]
    _ = ∫⁻ yz, ∫⁻ x, H (x,yz) ∂P.map X ∂P.map (fun ω => (Y ω,Z ω)) :=
      lintegral_prod_symm' H hH
    _ = ∫⁻ yz, G yz ∂P.map (fun ω => (Y ω,Z ω)) := by
      apply lintegral_congr_ae
      filter_upwards with yz
      have hsec : Measurable (fun x : E => f (x,yz.1)) :=
        hf.comp (measurable_id.prodMk measurable_const)
      exact lintegral_mul_const yz.2 hsec
    _ = ∫⁻ ω, G (Y ω,Z ω) ∂P := lintegral_map hG hmYZ
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards with ω
      exact congrArg (fun a : ℝ≥0∞ => a*Z ω)
        (sourceConditionalNoisePositiveAverage_map P X hX f hf (Y ω)).symm

end ProSto.Conditioning
