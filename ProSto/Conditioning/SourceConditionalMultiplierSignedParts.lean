import ProSto.Conditioning.SourceConditionalMultiplierNonnegativeReal
import ProSto.Conditioning.SourceConditionalMultiplierPartsIntegrability
import ProSto.Conditioning.SourceSignedConditionalNormBounds

/-! First signed-parts step of the printed extraction proof: arbitrary
integrable X and nonnegative measurable Z, with only XZ integrable. -/
open MeasureTheory Filter
noncomputable section
namespace ProSto.Conditioning

 theorem sourceSignedCandidate_positive_multiplier_pullout
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X Z : Ω → ℝ)
    (hmX : Measurable[mΩ] X) (hZ : Measurable[B] Z)
    (hX : Integrable X P) (hXZ : Integrable (fun ω => X ω*Z ω) P)
    (hZp : 0 ≤ᵐ[P] Z) :
    sourceSignedConditionalCandidate P B hB (fun ω => X ω*Z ω) hXZ =ᵐ[P]
      fun ω => Z ω*sourceSignedConditionalCandidate P B hB X hX ω := by
  letI : MeasurableSpace Ω := mΩ
  let Xp := fun ω => max (X ω) 0
  let Xn := fun ω => max (-X ω) 0
  have hp : Integrable Xp P := hX.pos_part
  have hn : Integrable Xn P := hX.neg.pos_part
  have hmp : Measurable Xp := hmX.max measurable_const
  have hmn : Measurable Xn := hmX.neg.max measurable_const
  have hmZ := hZ.mono hB le_rfl
  have hpZ : Integrable (fun ω => Xp ω*Z ω) P :=
    sourceMultiplier_posPart_product_integrable P X Z hmX hmZ hXZ
  have hnZ : Integrable (fun ω => Xn ω*Z ω) P :=
    sourceMultiplier_negPart_product_integrable P X Z hmX hmZ hXZ
  have hx : X =ᵐ[P] fun ω => Xp ω-Xn ω := Eventually.of_forall fun ω =>
    (max_zero_sub_max_neg_zero_eq_self (X ω)).symm
  have hxZ : (fun ω => X ω*Z ω) =ᵐ[P] fun ω => Xp ω*Z ω-Xn ω*Z ω := by
    filter_upwards [hx] with ω hx
    rw [← sub_mul,←hx]
  have hxCE := (sourceSignedCandidate_congr_ae P B hB X _ hX (hp.sub hn) hx).trans
    (sourceSignedCandidate_sub P B hB Xp Xn hp hn)
  have hxZCE := (sourceSignedCandidate_congr_ae P B hB _ _ hXZ (hpZ.sub hnZ) hxZ).trans
    (sourceSignedCandidate_sub P B hB _ _ hpZ hnZ)
  have hep := sourceSignedCandidate_nonnegative_multiplier_pullout P B hB Xp Z hmp hZ hp hpZ
    (Eventually.of_forall fun ω => le_max_right _ _) hZp
  have hen := sourceSignedCandidate_nonnegative_multiplier_pullout P B hB Xn Z hmn hZ hn hnZ
    (Eventually.of_forall fun ω => le_max_right _ _) hZp
  filter_upwards [hxCE,hxZCE,hep,hen] with ω hx hxZ hep hen
  rw [hxZ,hep,hen,hx,mul_sub]

end ProSto.Conditioning
