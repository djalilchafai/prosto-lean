import ProSto.Conditioning.SourceJointDensityConditionalRows
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Source occurrence `ch-conditionnement.tex:claim-734-134`, lines 734–773.
The mean of a normalized density row is its first-moment row integral divided
by the marginal density. -/

open MeasureTheory
open scoped ENNReal

namespace ProSto.Conditioning

/-- On a positive finite row, the conditional mean under the normalized row
law is the ratio of the first-moment density integral to the marginal density.
The integrability premise is rowwise; deriving it almost surely from
integrability under the joint law is a remaining step in the full source
claim. -/
theorem sourceJointDensityConditionalRow_mean
    (f : ℝ × ℝ → ℝ≥0∞) (hf : Measurable f) (y : ℝ)
    (hyPos : 0 < sourceJointDensitySecondMarginal f y)
    (hyFinite : sourceJointDensitySecondMarginal f y < ∞)
    (hRowX : Integrable (fun x : ℝ => x)
      (sourceJointDensityConditionalRow f y)) :
    ∫ x, x ∂sourceJointDensityConditionalRow f y =
      (sourceJointDensitySecondMarginal f y).toReal⁻¹ *
        ∫ x, (f (x, y)).toReal * x ∂volume := by
  let q : ℝ → ℝ≥0∞ :=
    fun x => f (x, y) / sourceJointDensitySecondMarginal f y
  have hqMeas : Measurable q := by
    dsimp [q]
    exact (hf.comp (measurable_id.prodMk measurable_const)).div_const _
  have hqInt : Integrable (fun x : ℝ => x)
      (volume.withDensity q) := by
    simpa [q, sourceJointDensityConditionalRow] using hRowX
  have hqFinite : ∀ᵐ x ∂volume, q x < ∞ := by
    have htotal : ∫⁻ x, q x ∂volume = 1 := by
      have hprob := sourceJointDensityConditionalRow_isProbabilityMeasure
        f hf y hyPos hyFinite
      simpa [q, sourceJointDensityConditionalRow] using hprob.measure_univ
    exact ae_lt_top hqMeas (by rw [htotal]; exact ENNReal.one_ne_top)
  rw [show sourceJointDensityConditionalRow f y = volume.withDensity q by
    rfl]
  rw [integral_withDensity_eq_integral_toReal_smul hqMeas hqFinite]
  have hIntegrand : (fun x : ℝ => (q x).toReal • x) =ᵐ[volume]
      (fun x : ℝ => (sourceJointDensitySecondMarginal f y).toReal⁻¹ *
        ((f (x, y)).toReal * x)) := by
    filter_upwards [] with x
    simp only [q, ENNReal.toReal_div, smul_eq_mul]
    ring
  rw [integral_congr_ae hIntegrand, integral_const_mul]

end ProSto.Conditioning
