import ProSto.Conditioning.SourceConditionalNoiseAverage

/-! Signed original-input domain in source571–575: integrability of f(X,Y)
derives product-law integrability, almost-everywhere section integrability,
and integrability of the actual parameter average evaluated at Y. -/
open MeasureTheory ProbabilityTheory Filter
noncomputable section
namespace ProSto.Conditioning

 theorem sourceConditionalNoise_signed_product_integrable
    {Ω E F : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace F]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : MeasurableSpace Ω) (hB : B ≤ mΩ)
    (X : Ω → E) (Y : Ω → F) (hX : Measurable[mΩ] X) (hY : Measurable[B] Y)
    (hIndep : Indep (MeasurableSpace.comap X inferInstance) B P)
    (f : E × F → ℝ) (hf : Measurable f) (hi : Integrable (fun ω => f (X ω,Y ω)) P) :
    letI : MeasurableSpace Ω := mΩ
    Integrable f ((P.map X).prod (P.map Y)) := by
  letI : MeasurableSpace Ω := mΩ
  rw [←sourceConditionalNoise_pair_law P B hB X Y hX hY hIndep]
  exact (integrable_map_measure hf.aestronglyMeasurable
    (hX.prodMk (hY.mono hB le_rfl)).aemeasurable).mpr hi

 theorem sourceConditionalNoise_signed_average_integrable
    {Ω E F : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace F]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : MeasurableSpace Ω) (hB : B ≤ mΩ)
    (X : Ω → E) (Y : Ω → F) (hX : Measurable[mΩ] X) (hY : Measurable[B] Y)
    (hIndep : Indep (MeasurableSpace.comap X inferInstance) B P)
    (f : E × F → ℝ) (hf : Measurable f) (hi : Integrable (fun ω => f (X ω,Y ω)) P) :
    letI : MeasurableSpace Ω := mΩ
    Integrable (fun ω => sourceConditionalNoiseSignedAverage P X f (Y ω)) P := by
  letI : MeasurableSpace Ω := mΩ
  have hp := sourceConditionalNoise_signed_product_integrable P B hB X Y hX hY hIndep f hf hi
  have hg : Integrable (fun y => ∫ x, f (x,y) ∂P.map X) (P.map Y) := hp.integral_prod_right
  have hc := hg.comp_aemeasurable (hY.mono hB le_rfl).aemeasurable
  exact hc.congr (Eventually.of_forall fun ω =>
    (sourceConditionalNoiseSignedAverage_map P X hX f hf (Y ω)).symm)

 theorem sourceConditionalNoise_signed_sections_integrable
    {Ω E F : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace F]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : MeasurableSpace Ω) (hB : B ≤ mΩ)
    (X : Ω → E) (Y : Ω → F) (hX : Measurable[mΩ] X) (hY : Measurable[B] Y)
    (hIndep : Indep (MeasurableSpace.comap X inferInstance) B P)
    (f : E × F → ℝ) (hf : Measurable f) (hi : Integrable (fun ω => f (X ω,Y ω)) P) :
    letI : MeasurableSpace Ω := mΩ
    ∀ᵐ ω ∂P, Integrable (fun v => f (X v,Y ω)) P := by
  letI : MeasurableSpace Ω := mΩ
  have hp := sourceConditionalNoise_signed_product_integrable P B hB X Y hX hY hIndep f hf hi
  filter_upwards [ae_of_ae_map (hY.mono hB le_rfl).aemeasurable hp.prod_left_ae] with ω hω
  exact (integrable_map_measure
    (hf.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable hX.aemeasurable).mp hω

end ProSto.Conditioning
