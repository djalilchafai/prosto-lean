import ProSto.Conditioning.SourceConditionalGeneralHolderRealNorm
import ProSto.Conditioning.SourceConditionalGeneralHolderPositive

/-! General-r Holder on the actual original real AE input class. This
extended-valued inequality requires no finite moments; Lp/product/moment
finiteness is separately derived from genuine Lp membership. -/
open MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace ProSto.Conditioning

 theorem sourceGeneralHolder_product_aestronglyMeasurable
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) (X Y : Ω → ℝ)
    (hX : AEStronglyMeasurable X P) (hY : AEStronglyMeasurable Y P) :
    AEStronglyMeasurable (fun ω => X ω*Y ω) P := hX.mul hY

 theorem sourceConditionalLpNorm_holder
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X Y : Ω → ℝ)
    (hX : AEStronglyMeasurable[mΩ] X P) (hY : AEStronglyMeasurable[mΩ] Y P)
    (p q r : ℝ≥0∞) (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (heq : 1/r=1/p+1/q) :
    sourceConditionalLpNorm (mΩ:=mΩ) P B hB (fun ω => X ω*Y ω)
      (sourceGeneralHolder_product_aestronglyMeasurable (mΩ:=mΩ) P X Y hX hY) r ≤ᵐ[P]
      fun ω => sourceConditionalLpNorm (mΩ:=mΩ) P B hB X hX p ω *
        sourceConditionalLpNorm (mΩ:=mΩ) P B hB Y hY q ω := by
  letI : MeasurableSpace Ω := mΩ
  let U := sourceEssentialNormInput P X hX
  let V := sourceEssentialNormInput P Y hY
  have hmU := sourceEssentialNormInput_measurable P X hX
  have hmV := sourceEssentialNormInput_measurable P Y hY
  have hXY := sourceGeneralHolder_product_aestronglyMeasurable P X Y hX hY
  have hmXY := sourceEssentialNormInput_measurable P (fun ω => X ω*Y ω) hXY
  have he : sourceEssentialNormInput P (fun ω => X ω*Y ω) hXY =ᵐ[P]
      fun ω => U ω*V ω := by
    filter_upwards [sourceEssentialNormInput_ae_eq P X hX,sourceEssentialNormInput_ae_eq P Y hY,
      sourceEssentialNormInput_ae_eq P (fun ω => X ω*Y ω) hXY] with ω hx hy hxy
    change U ω = _ at hx
    change V ω = _ at hy
    rw [hxy,hx,hy,enorm_mul]
  have heN := sourcePositiveConditionalLpNorm_congr_ae P B hB _ _ hmXY (hmU.mul hmV) r he
  have hpN := sourcePositiveConditionalLpNorm_holder P B hB U V hmU hmV p q r hp hq hr heq
  filter_upwards [heN,hpN] with ω heN hpN
  change sourcePositiveConditionalLpNorm P B hB _ hmXY r ω ≤ _
  rw [heN]
  exact hpN

end ProSto.Conditioning
