import ProSto.Conditioning.SourceJointDensityConditionalRowMean
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Function.L1Space.HasFiniteIntegral

/-! Source occurrence `ch-conditionnement.tex:claim-734-134`, lines 734–773.
Joint integrability of the first coordinate implies integrability under the
normalized conditional row for almost every conditioning value. -/

open MeasureTheory
open scoped ENNReal

namespace ProSto.Conditioning

/-- The unnormalized absolute first-moment section of a joint density. -/
noncomputable def sourceJointDensityFirstAbsMoment
    (f : ℝ × ℝ → ℝ≥0∞) (y : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal |x| * f (x, y) ∂volume

/-- The section moment is measurable by Tonelli. -/
theorem sourceJointDensityFirstAbsMoment_measurable
    (f : ℝ × ℝ → ℝ≥0∞) (hf : Measurable f) :
    Measurable (sourceJointDensityFirstAbsMoment f) := by
  apply (show Measurable (fun z : ℝ × ℝ => ENNReal.ofReal |z.1| * f z)
    from by fun_prop).lintegral_prod_left'

/-- If the joint law has a measurable density and its first coordinate is
integrable, then the conditional row law has a finite first absolute moment
for almost every value under the second-coordinate marginal. -/
theorem sourceJointDensityConditionalRow_integrable_ae
    (f : ℝ × ℝ → ℝ≥0∞) (hf : Measurable f)
    [IsProbabilityMeasure ((volume.prod volume).withDensity f)]
    (hFirst : Integrable (fun z : ℝ × ℝ => z.1)
      ((volume.prod volume).withDensity f)) :
    ∀ᵐ y ∂volume.withDensity (sourceJointDensitySecondMarginal f),
      Integrable (fun x : ℝ => x) (sourceJointDensityConditionalRow f y) := by
  let M := sourceJointDensityFirstAbsMoment f
  have hMMeas : Measurable M := sourceJointDensityFirstAbsMoment_measurable f hf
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
  have hMfinite : ∀ᵐ y ∂volume, M y < ∞ := by
    apply ae_lt_top hMMeas
    rw [hsections]
    exact ne_of_lt hglobal
  have hMfiniteMarginal : ∀ᵐ y ∂volume.withDensity
      (sourceJointDensitySecondMarginal f), M y < ∞ := by
    rw [ae_withDensity_iff (sourceJointDensitySecondMarginal_measurable f hf)]
    filter_upwards [hMfinite] with y hy _
    exact hy
  filter_upwards
    [sourceJointDensitySecondMarginal_pos_and_lt_top_ae_under_marginal f hf,
      hMfiniteMarginal] with y hyM hMy
  let m := sourceJointDensitySecondMarginal f y
  let q : ℝ → ℝ≥0∞ := fun x => f (x, y) / m
  have hqMeas : Measurable q := by
    dsimp [q, m]
    exact (hf.comp (measurable_id.prodMk measurable_const)).div_const _
  have hqFinite : ∀ᵐ x ∂volume, q x < ∞ := by
    have htotal : ∫⁻ x, q x ∂volume = 1 := by
      have hprob := sourceJointDensityConditionalRow_isProbabilityMeasure
        f hf y hyM.1 hyM.2
      simpa [q, m, sourceJointDensityConditionalRow] using hprob.measure_univ
    exact ae_lt_top hqMeas (by rw [htotal]; exact ENNReal.one_ne_top)
  have hrowMoment : ∫⁻ x, ENNReal.ofReal |x| ∂volume.withDensity q =
      M y * m⁻¹ := by
    rw [lintegral_withDensity_eq_lintegral_mul volume hqMeas (by fun_prop)]
    simp_rw [q, div_eq_mul_inv]
    calc
      (∫⁻ x, (f (x, y) * m⁻¹) * ENNReal.ofReal |x| ∂volume) =
          ∫⁻ x, (ENNReal.ofReal |x| * f (x, y)) * m⁻¹ ∂volume := by
        apply lintegral_congr
        intro x
        ac_rfl
      _ = (∫⁻ x, ENNReal.ofReal |x| * f (x, y) ∂volume) * m⁻¹ :=
        lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 (ne_of_gt hyM.1))
      _ = M y * m⁻¹ := by rfl
  have hrowMomentFinite :
      ∫⁻ x, ENNReal.ofReal |x| ∂volume.withDensity q < ∞ := by
    rw [hrowMoment]
    exact ENNReal.mul_lt_top hMy (lt_top_iff_ne_top.mpr
      (ENNReal.inv_ne_top.mpr (ne_of_gt hyM.1)))
  have hrow : Integrable (fun x : ℝ => x) (volume.withDensity q) := by
    refine ⟨measurable_id.aestronglyMeasurable, ?_⟩
    simpa [hasFiniteIntegral_iff_enorm, Real.enorm_eq_ofReal_abs]
      using hrowMomentFinite
  simpa [q, m, sourceJointDensityConditionalRow] using hrow

end ProSto.Conditioning
