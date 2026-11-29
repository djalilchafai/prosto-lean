import ProSto.Conditioning.SourceJointDensityMarginal

/-! Source occurrence `ch-conditionnement.tex:claim-734-134`, lines 734–773.
The marginal density's Lebesgue-a.e. finiteness transfers to its own marginal
law because that law is absolutely continuous with respect to Lebesgue measure.
This makes the denominator finite and positive on almost every conditioning
value. -/

open MeasureTheory
open scoped ENNReal

namespace ProSto.Conditioning

/-- The marginal density is finite almost everywhere under its marginal
probability law, in addition to being finite Lebesgue-almost everywhere. -/
theorem sourceJointDensitySecondMarginal_lt_top_ae_under_marginal
    (f : ℝ × ℝ → ℝ≥0∞) (hf : Measurable f)
    [IsProbabilityMeasure ((volume.prod volume).withDensity f)] :
    ∀ᵐ y ∂volume.withDensity (sourceJointDensitySecondMarginal f),
      sourceJointDensitySecondMarginal f y < ∞ := by
  rw [ae_withDensity_iff (sourceJointDensitySecondMarginal_measurable f hf)]
  filter_upwards [sourceJointDensitySecondMarginal_lt_top_ae f hf] with y hy _
  exact hy

/-- The denominator in the continuous conditional-density ratio is positive
and finite almost everywhere under the law of the conditioning coordinate. -/
theorem sourceJointDensitySecondMarginal_pos_and_lt_top_ae_under_marginal
    (f : ℝ × ℝ → ℝ≥0∞) (hf : Measurable f)
    [IsProbabilityMeasure ((volume.prod volume).withDensity f)] :
    ∀ᵐ y ∂volume.withDensity (sourceJointDensitySecondMarginal f),
      0 < sourceJointDensitySecondMarginal f y ∧
        sourceJointDensitySecondMarginal f y < ∞ := by
  filter_upwards
    [sourceJointDensity_marginal_pos_ae f hf,
      sourceJointDensitySecondMarginal_lt_top_ae_under_marginal f hf]
    with y hyPos hyFinite
  exact ⟨hyPos, hyFinite⟩

end ProSto.Conditioning
