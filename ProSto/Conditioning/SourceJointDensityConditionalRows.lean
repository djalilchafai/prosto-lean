import ProSto.Conditioning.SourceJointDensityMarginalTransfer

/-! Source occurrence `ch-conditionnement.tex:claim-734-134`, lines 734–773.
On every row whose marginal density is positive and finite, normalizing the
joint density gives a genuine probability measure. -/

open MeasureTheory
open scoped ENNReal

namespace ProSto.Conditioning

/-- The normalized density on the first-coordinate fiber over `y`. -/
noncomputable def sourceJointDensityConditionalRow
    (f : ℝ × ℝ → ℝ≥0∞) (y : ℝ) : Measure ℝ :=
  volume.withDensity (fun x => f (x, y) / sourceJointDensitySecondMarginal f y)

/-- A positive finite marginal row normalizes to a probability measure. -/
theorem sourceJointDensityConditionalRow_isProbabilityMeasure
    (f : ℝ × ℝ → ℝ≥0∞) (hf : Measurable f) (y : ℝ)
    (hyPos : 0 < sourceJointDensitySecondMarginal f y)
    (hyFinite : sourceJointDensitySecondMarginal f y < ∞) :
    IsProbabilityMeasure (sourceJointDensityConditionalRow f y) := by
  refine ⟨?_⟩
  rw [sourceJointDensityConditionalRow, withDensity_apply _ MeasurableSet.univ,
    setLIntegral_univ]
  have hrow : Measurable (fun x : ℝ => f (x, y)) :=
    hf.comp (measurable_id.prodMk measurable_const)
  simp_rw [div_eq_mul_inv]
  rw [lintegral_mul_const' _ _
    (ENNReal.inv_ne_top.2 (ne_of_gt hyPos))]
  dsimp [sourceJointDensitySecondMarginal]
  exact ENNReal.mul_inv_cancel (ne_of_gt hyPos) (ne_of_lt hyFinite)

end ProSto.Conditioning
