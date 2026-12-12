import ProSto.Conditioning.SourceJointDensityConditionalRowIntegrability
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Integral.Prod

/-! Source occurrence `ch-conditionnement.tex:claim-734-134`, lines 734–773.
The continuous conditional-mean ratio is a measurable function of the
conditioning value, and agrees almost everywhere under the marginal law with
the mean of the normalized density row. -/

open MeasureTheory
open scoped ENNReal

namespace ProSto.Conditioning

/-- The signed first-moment section of the joint density. -/
noncomputable def sourceJointDensityFirstMoment
    (f : ℝ × ℝ → ℝ≥0∞) (y : ℝ) : ℝ :=
  ∫ x, (f (x, y)).toReal * x ∂volume

/-- Rowwise conditional mean, with zero assigned where the marginal density
is zero or infinite. Those values have zero marginal-law mass. -/
noncomputable def sourceJointDensityConditionalMeanValue
    (f : ℝ × ℝ → ℝ≥0∞) (y : ℝ) : ℝ :=
  if 0 < sourceJointDensitySecondMarginal f y ∧
      sourceJointDensitySecondMarginal f y < ∞ then
    sourceJointDensityFirstMoment f y /
      (sourceJointDensitySecondMarginal f y).toReal
  else 0

/-- The first-moment section is measurable as the signed row integral of a
measurable function. -/
theorem sourceJointDensityFirstMoment_measurable
    (f : ℝ × ℝ → ℝ≥0∞) (hf : Measurable f) :
    Measurable (sourceJointDensityFirstMoment f) := by
  have hIntegrand : Measurable
      (fun z : ℝ × ℝ => (f z).toReal * z.1) :=
    (ENNReal.measurable_toReal.comp hf).mul measurable_fst
  exact hIntegrand.stronglyMeasurable.integral_prod_left'.measurable

/-- The source conditional-mean ratio is measurable as a function of the
conditioning value. -/
theorem sourceJointDensityConditionalMeanValue_measurable
    (f : ℝ × ℝ → ℝ≥0∞) (hf : Measurable f) :
    Measurable (sourceJointDensityConditionalMeanValue f) := by
  let m := sourceJointDensitySecondMarginal f
  have hm : Measurable m := sourceJointDensitySecondMarginal_measurable f hf
  have hn : Measurable (sourceJointDensityFirstMoment f) :=
    sourceJointDensityFirstMoment_measurable f hf
  have hpos : MeasurableSet {y : ℝ | 0 < m y} :=
    measurableSet_lt measurable_const hm
  have hfinite : MeasurableSet {y : ℝ | m y < ∞} :=
    measurableSet_lt hm measurable_const
  have hden : Measurable (fun y => (m y).toReal) :=
    ENNReal.measurable_toReal.comp hm
  change Measurable (fun y => if 0 < m y ∧ m y < ∞ then
    sourceJointDensityFirstMoment f y / (m y).toReal else 0)
  exact Measurable.ite (MeasurableSet.inter hpos hfinite)
    (hn.div hden) measurable_const

/-- Under the conditioning marginal, the source ratio equals the mean of the
normalized conditional row almost everywhere. This is the density-ratio
formula itself; event tests are handled in the subsequent source theorem. -/
theorem sourceJointDensityConditionalMeanValue_eq_conditionalRowMean_ae
    (f : ℝ × ℝ → ℝ≥0∞) (hf : Measurable f)
    [IsProbabilityMeasure ((volume.prod volume).withDensity f)] :
    Integrable (fun z : ℝ × ℝ => z.1)
      ((volume.prod volume).withDensity f) →
    ∀ᵐ y ∂volume.withDensity (sourceJointDensitySecondMarginal f),
      sourceJointDensityConditionalMeanValue f y =
        ∫ x, x ∂sourceJointDensityConditionalRow f y := by
  intro hFirst
  filter_upwards
    [sourceJointDensitySecondMarginal_pos_and_lt_top_ae_under_marginal f hf,
      sourceJointDensityConditionalRow_integrable_ae f hf hFirst]
    with y hyM hRow
  have hrowMean := sourceJointDensityConditionalRow_mean f hf y hyM.1 hyM.2 hRow
  simp only [sourceJointDensityConditionalMeanValue, ite_eq_left hyM]
  rw [sourceJointDensityFirstMoment]
  rw [hrowMean]
  rw [div_eq_mul_inv]
  ring

end ProSto.Conditioning
