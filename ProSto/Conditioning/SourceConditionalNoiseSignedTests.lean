import ProSto.Conditioning.SourceConditionalNoiseSignedDomains

/-! Signed Fubini chain588–595, with only an AE bound on the original
B-measurable test multiplier. Product integrability is derived from the
original f(X,Y) integrability and that essential bound. -/
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
noncomputable section
namespace ProSto.Conditioning

 theorem sourceConditionalNoise_signed_multiplier_identity
    {Ω E F : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace F]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : MeasurableSpace Ω) (hB : B ≤ mΩ)
    (X : Ω → E) (Y : Ω → F) (Z : Ω → ℝ)
    (hX : Measurable[mΩ] X) (hY : Measurable[B] Y) (hZ : Measurable[B] Z)
    (hIndep : Indep (MeasurableSpace.comap X inferInstance) B P)
    (f : E × F → ℝ) (hf : Measurable f) (hi : Integrable (fun ω => f (X ω,Y ω)) P)
    (C : ℝ) (hb : ∀ᵐ ω ∂P, ‖Z ω‖ ≤ C) :
    letI : MeasurableSpace Ω := mΩ
    Integrable (fun ω => f (X ω,Y ω)*Z ω) P ∧
      Integrable (fun ω => sourceConditionalNoiseSignedAverage P X f (Y ω)*Z ω) P ∧
      (∫ ω, f (X ω,Y ω)*Z ω ∂P) =
        ∫ ω, sourceConditionalNoiseSignedAverage P X f (Y ω)*Z ω ∂P := by
  letI : MeasurableSpace Ω := mΩ
  have hz : MemLp Z ∞ P := MemLp.of_bound (hZ.mono hB le_rfl).aestronglyMeasurable C hb
  have hiW := hi.mul_of_top_left hz
  have hiG := (sourceConditionalNoise_signed_average_integrable P B hB X Y hX hY hIndep f hf hi).mul_of_top_left hz
  refine ⟨hiW,hiG,?_⟩
  have hmYZ : Measurable (fun ω => (Y ω,Z ω)) :=
    (hY.mono hB le_rfl).prodMk (hZ.mono hB le_rfl)
  have hmXYZ : Measurable (fun ω => (X ω,(Y ω,Z ω))) := hX.prodMk hmYZ
  let H : E × (F × ℝ) → ℝ := fun p => f (p.1,p.2.1)*p.2.2
  have hH : Measurable H :=
    (hf.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
      (measurable_snd.comp measurable_snd)
  have hIH : Integrable H ((P.map X).prod (P.map (fun ω => (Y ω,Z ω)))) := by
    rw [←sourceConditionalNoise_triple_law P B hB X Y Z hX hY hZ hIndep]
    exact (integrable_map_measure hH.aestronglyMeasurable hmXYZ.aemeasurable).mpr hiW
  let G : F × ℝ → ℝ := fun yz => (∫ x, f (x,yz.1) ∂P.map X)*yz.2
  have hG : Measurable G :=
    (hf.stronglyMeasurable.integral_prod_left'.measurable.comp measurable_fst).mul measurable_snd
  calc
    _ = ∫ p, H p ∂P.map (fun ω => (X ω,(Y ω,Z ω))) :=
      (integral_map hmXYZ.aemeasurable hH.aestronglyMeasurable).symm
    _ = ∫ p, H p ∂(P.map X).prod (P.map (fun ω => (Y ω,Z ω))) := by
      rw [sourceConditionalNoise_triple_law P B hB X Y Z hX hY hZ hIndep]
    _ = ∫ yz, ∫ x, H (x,yz) ∂P.map X ∂P.map (fun ω => (Y ω,Z ω)) := integral_prod_symm H hIH
    _ = ∫ yz, G yz ∂P.map (fun ω => (Y ω,Z ω)) := by
      apply integral_congr_ae
      filter_upwards with yz
      exact integral_mul_const yz.2 (fun x => f (x,yz.1))
    _ = ∫ ω, G (Y ω,Z ω) ∂P := integral_map hmYZ.aemeasurable hG.aestronglyMeasurable
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with ω
      exact congrArg (fun a : ℝ => a*Z ω)
        (sourceConditionalNoiseSignedAverage_map P X hX f hf (Y ω)).symm

end ProSto.Conditioning
