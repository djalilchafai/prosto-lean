import ProSto.Conditioning.SourceConditionalMultiplierSignedParts

/-! Second signed-parts step Z=Z+ - Z- gives the full unbounded measurable
pullout. Original X only needs L1 (not raw measurability); XZ is the sole
additional integrability assumption. The output's integrability is derived. -/
open MeasureTheory Filter
noncomputable section
namespace ProSto.Conditioning

 theorem sourceSignedCandidate_multiplier_pullout_measurable
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X Z : Ω → ℝ)
    (hmX : Measurable[mΩ] X) (hZ : Measurable[B] Z)
    (hX : Integrable X P) (hXZ : Integrable (fun ω => X ω*Z ω) P) :
    sourceSignedConditionalCandidate P B hB (fun ω => X ω*Z ω) hXZ =ᵐ[P]
      fun ω => Z ω*sourceSignedConditionalCandidate P B hB X hX ω := by
  letI : MeasurableSpace Ω := mΩ
  let Zp := fun ω => max (Z ω) 0
  let Zn := fun ω => max (-Z ω) 0
  have hmp : Measurable[B] Zp := by letI : MeasurableSpace Ω := B; exact hZ.max measurable_const
  have hmn : Measurable[B] Zn := by letI : MeasurableSpace Ω := B; exact hZ.neg.max measurable_const
  have hmZ := hZ.mono hB le_rfl
  have hpZ : Integrable (fun ω => X ω*Zp ω) P :=
    sourceMultiplier_product_posPart_integrable P X Z hmX hmZ hXZ
  have hnZ : Integrable (fun ω => X ω*Zn ω) P :=
    sourceMultiplier_product_negPart_integrable P X Z hmX hmZ hXZ
  have hprod : (fun ω => X ω*Z ω) =ᵐ[P] fun ω => X ω*Zp ω-X ω*Zn ω := by
    filter_upwards with ω
    rw [←mul_sub]
    congr 1
    exact (max_zero_sub_max_neg_zero_eq_self (Z ω)).symm
  have hprodCE := (sourceSignedCandidate_congr_ae P B hB _ _ hXZ (hpZ.sub hnZ) hprod).trans
    (sourceSignedCandidate_sub P B hB _ _ hpZ hnZ)
  have hep := sourceSignedCandidate_positive_multiplier_pullout P B hB X Zp hmX hmp hX hpZ
    (Eventually.of_forall fun ω => le_max_right _ _)
  have hen := sourceSignedCandidate_positive_multiplier_pullout P B hB X Zn hmX hmn hX hnZ
    (Eventually.of_forall fun ω => le_max_right _ _)
  filter_upwards [hprodCE,hep,hen] with ω hce hp hn
  rw [hce,hp,hn,←sub_mul]
  congr 1
  exact max_zero_sub_max_neg_zero_eq_self (Z ω)

 theorem sourceSignedCandidate_multiplier_pullout
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X Z : Ω → ℝ)
    (hZ : Measurable[B] Z) (hX : Integrable X P)
    (hXZ : Integrable (fun ω => X ω*Z ω) P) :
    sourceSignedConditionalCandidate P B hB (fun ω => X ω*Z ω) hXZ =ᵐ[P]
      fun ω => Z ω*sourceSignedConditionalCandidate P B hB X hX ω := by
  letI : MeasurableSpace Ω := mΩ
  let f := hX.aestronglyMeasurable.mk X
  have hmf : Measurable f := hX.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have he : X =ᵐ[P] f := hX.aestronglyMeasurable.ae_eq_mk
  have heZ : (fun ω => X ω*Z ω) =ᵐ[P] fun ω => f ω*Z ω :=
    he.mono fun ω h => congrArg (fun x : ℝ => x*Z ω) h
  have hf : Integrable f P := hX.congr he
  have hfZ : Integrable (fun ω => f ω*Z ω) P := hXZ.congr heZ
  have hxCE := sourceSignedCandidate_congr_ae P B hB X f hX hf he
  have hprodCE := sourceSignedCandidate_congr_ae P B hB _ _ hXZ hfZ heZ
  filter_upwards [hxCE,hprodCE,sourceSignedCandidate_multiplier_pullout_measurable P B hB
    f Z hmf hZ hf hfZ] with ω hx hp hh
  rw [hp,hh,hx]

 theorem sourceSignedCandidate_multiplier_product_integrable
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X Z : Ω → ℝ)
    (hZ : Measurable[B] Z) (hX : Integrable X P)
    (hXZ : Integrable (fun ω => X ω*Z ω) P) :
    Integrable (fun ω => Z ω*sourceSignedConditionalCandidate P B hB X hX ω) P := by
  letI : MeasurableSpace Ω := mΩ
  exact (sourceSignedCandidate_properties P B hB _ hXZ).2.1.congr
    (sourceSignedCandidate_multiplier_pullout P B hB X Z hZ hX hXZ)

end ProSto.Conditioning
