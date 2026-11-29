import ProSto.Conditioning.SourceJointDensityConditionalRows

/-! The normalized row measure reproduces the source density ratio on every
measurable event, a pointwise conditional-probability formula for each positive
finite marginal density value. -/

open MeasureTheory
open scoped ENNReal

namespace ProSto.Conditioning

theorem sourceJointDensityConditionalRow_apply
    (f : ℝ × ℝ → ℝ≥0∞) (y : ℝ)
    (hyPos : 0 < sourceJointDensitySecondMarginal f y)
    (C : Set ℝ) (hC : MeasurableSet C) :
    sourceJointDensityConditionalRow f y C =
      (∫⁻ x in C, f (x, y) ∂volume) /
        sourceJointDensitySecondMarginal f y := by
  rw [sourceJointDensityConditionalRow, withDensity_apply _ hC]
  change (∫⁻ x, f (x, y) / sourceJointDensitySecondMarginal f y
      ∂volume.restrict C) = _
  simp_rw [div_eq_mul_inv]
  rw [lintegral_mul_const' _ _
    (ENNReal.inv_ne_top.2 (ne_of_gt hyPos))]

end ProSto.Conditioning
