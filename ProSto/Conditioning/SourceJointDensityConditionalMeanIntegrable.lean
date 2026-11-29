import ProSto.Conditioning.SourceJointDensityConditionalMeanValue

/-! Source occurrence `ch-conditionnement.tex:claim-734-134`, lines 734–773.
This component proves integrability of the measurable conditional-mean ratio
under the second-coordinate marginal law. -/

open MeasureTheory
open scoped ENNReal

namespace ProSto.Conditioning

private theorem sourceJointDensityConditionalRow_absMoment
    (f : ℝ × ℝ → ℝ≥0∞) (hf : Measurable f) (y : ℝ)
    (hyPos : 0 < sourceJointDensitySecondMarginal f y)
    (hyFinite : sourceJointDensitySecondMarginal f y < ∞) :
    ∫⁻ x, ENNReal.ofReal |x| ∂sourceJointDensityConditionalRow f y =
      sourceJointDensityFirstAbsMoment f y /
        sourceJointDensitySecondMarginal f y := by
  let m := sourceJointDensitySecondMarginal f y
  let q : ℝ → ℝ≥0∞ := fun x => f (x, y) / m
  have hqMeas : Measurable q := by
    dsimp [q]
    exact (hf.comp (measurable_id.prodMk measurable_const)).div_const _
  rw [show sourceJointDensityConditionalRow f y = volume.withDensity q by rfl]
  rw [lintegral_withDensity_eq_lintegral_mul volume hqMeas (by fun_prop)]
  simp_rw [q, div_eq_mul_inv]
  calc
    (∫⁻ x, (f (x, y) * m⁻¹) * ENNReal.ofReal |x| ∂volume) =
        ∫⁻ x, (ENNReal.ofReal |x| * f (x, y)) * m⁻¹ ∂volume := by
      apply lintegral_congr
      intro x
      ac_rfl
    _ = (∫⁻ x, ENNReal.ofReal |x| * f (x, y) ∂volume) * m⁻¹ :=
      lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 (ne_of_gt hyPos))
    _ = sourceJointDensityFirstAbsMoment f y / m := by
      simp [sourceJointDensityFirstAbsMoment, div_eq_mul_inv]

/-- The measurable continuous conditional-mean density ratio is integrable
under the law of the conditioning coordinate whenever the first coordinate
is integrable under the joint law. -/
theorem sourceJointDensityConditionalMeanValue_integrable
    (f : ℝ × ℝ → ℝ≥0∞) (hf : Measurable f)
    [IsProbabilityMeasure ((volume.prod volume).withDensity f)]
    (hFirst : Integrable (fun z : ℝ × ℝ => z.1)
      ((volume.prod volume).withDensity f)) :
    Integrable (sourceJointDensityConditionalMeanValue f)
      (volume.withDensity (sourceJointDensitySecondMarginal f)) := by
  let m := sourceJointDensitySecondMarginal f
  let M := sourceJointDensityFirstAbsMoment f
  have hm : Measurable m := sourceJointDensitySecondMarginal_measurable f hf
  have hM : Measurable M := sourceJointDensityFirstAbsMoment_measurable f hf
  have hglobal : ∫⁻ z, ENNReal.ofReal |z.1| * f z ∂volume.prod volume < ∞ := by
    have hfinite := hFirst.hasFiniteIntegral
    rw [hasFiniteIntegral_iff_enorm] at hfinite
    rw [lintegral_withDensity_eq_lintegral_mul (volume.prod volume) hf
      (by fun_prop)] at hfinite
    simpa [Real.enorm_eq_ofReal_abs, mul_comm] using hfinite
  have hsections : ∫⁻ y, M y ∂volume =
      ∫⁻ z, ENNReal.ofReal |z.1| * f z ∂volume.prod volume := by
    rw [lintegral_prod_symm (fun z : ℝ × ℝ =>
      ENNReal.ofReal |z.1| * f z) (by fun_prop)]
    rfl
  have hMfinite : ∫⁻ y, M y ∂volume < ∞ := by
    rw [hsections]
    exact hglobal
  have hbound : ∫⁻ y,
      ‖sourceJointDensityConditionalMeanValue f y‖ₑ
        ∂volume.withDensity m < ∞ := by
    calc
      _ ≤ ∫⁻ y, M y / m y ∂volume.withDensity m := by
        apply lintegral_mono_ae
        filter_upwards
          [sourceJointDensityConditionalMeanValue_eq_conditionalRowMean_ae
              f hf hFirst,
            sourceJointDensitySecondMarginal_pos_and_lt_top_ae_under_marginal f hf]
          with y hyMean hyM
        rw [hyMean]
        calc
          ‖∫ x, x ∂sourceJointDensityConditionalRow f y‖ₑ ≤
              ∫⁻ x, ‖(x : ℝ)‖ₑ ∂sourceJointDensityConditionalRow f y :=
            enorm_integral_le_lintegral_enorm _
          _ = M y / m y := by
            simpa [M, Real.enorm_eq_ofReal_abs] using
              sourceJointDensityConditionalRow_absMoment f hf y hyM.1 hyM.2
      _ ≤ ∫⁻ y, M y ∂volume := by
        calc
          ∫⁻ y, M y / m y ∂volume.withDensity m =
              ∫⁻ y, m y * (M y / m y) ∂volume := by
            exact lintegral_withDensity_eq_lintegral_mul volume hm
              (hM.div hm)
          _ ≤ ∫⁻ y, M y ∂volume :=
            lintegral_mono fun y => ENNReal.mul_div_le
      _ < ∞ := hMfinite
  refine ⟨(sourceJointDensityConditionalMeanValue_measurable f hf).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  exact hbound

end ProSto.Conditioning
