import Mathlib.Probability.Independence.Basic

/-! The actual joint-law factorization in the printed independent-noise
proof588–595, derived from independence of sigma(X) and B. State spaces
are arbitrary measurable spaces; the conditioning algebra is unrestricted. -/
open MeasureTheory ProbabilityTheory
noncomputable section
namespace ProSto.Conditioning

 theorem sourceConditionalNoise_independent_pair
    {Ω E F G : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E]
    [MeasurableSpace F] [MeasurableSpace G] (P : Measure Ω)
    (B : MeasurableSpace Ω) (X : Ω → E) (Y : Ω → F) (Z : Ω → G)
    (hY : Measurable[B] Y) (hZ : Measurable[B] Z)
    (hIndep : Indep (MeasurableSpace.comap X inferInstance) B P) :
    IndepFun X (fun ω => (Y ω,Z ω)) P := by
  letI : MeasurableSpace Ω := mΩ
  have hm : Measurable[B] (fun ω => (Y ω,Z ω)) := by
    letI : MeasurableSpace Ω := B
    exact hY.prodMk hZ
  exact indep_of_indep_of_le_right hIndep hm.comap_le

 theorem sourceConditionalNoise_triple_law
    {Ω E F G : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E]
    [MeasurableSpace F] [MeasurableSpace G] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X : Ω → E) (Y : Ω → F) (Z : Ω → G)
    (hX : Measurable[mΩ] X) (hY : Measurable[B] Y) (hZ : Measurable[B] Z)
    (hIndep : Indep (MeasurableSpace.comap X inferInstance) B P) :
    letI : MeasurableSpace Ω := mΩ
    P.map (fun ω => (X ω,(Y ω,Z ω))) = (P.map X).prod (P.map (fun ω => (Y ω,Z ω))) := by
  letI : MeasurableSpace Ω := mΩ
  exact (sourceConditionalNoise_independent_pair P B X Y Z hY hZ hIndep).map_prod_eq_prod_map_map
    hX.aemeasurable (((hY.mono hB le_rfl).prodMk (hZ.mono hB le_rfl)).aemeasurable)

 theorem sourceConditionalNoise_pair_law
    {Ω E F : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace F]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : MeasurableSpace Ω) (hB : B ≤ mΩ)
    (X : Ω → E) (Y : Ω → F) (hX : Measurable[mΩ] X) (hY : Measurable[B] Y)
    (hIndep : Indep (MeasurableSpace.comap X inferInstance) B P) :
    letI : MeasurableSpace Ω := mΩ
    P.map (fun ω => (X ω,Y ω)) = (P.map X).prod (P.map Y) := by
  letI : MeasurableSpace Ω := mΩ
  have hi : IndepFun X Y P := indep_of_indep_of_le_right hIndep hY.comap_le
  exact hi.map_prod_eq_prod_map_map hX.aemeasurable (hY.mono hB le_rfl).aemeasurable

end ProSto.Conditioning
