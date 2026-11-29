import ProSto.Conditioning.SourceJointDensityConditionalMeanIntegrable

/-! Source occurrence `ch-conditionnement.tex:claim-734-134`, lines 734–773.
Transfer integrability of the density-ratio version of the conditional mean
from the canonical second marginal to an arbitrary random pair with that
joint law. -/

open MeasureTheory
open scoped ENNReal

namespace ProSto.Conditioning

/-- If `(X,Y)` has joint density `f` and `X` is integrable, then the
continuous density-ratio conditional mean evaluated at `Y` is integrable. -/
theorem sourceJointDensityConditionalMeanValue_comp_snd_integrable
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : Ω → ℝ) (hX : Measurable X) (hY : Measurable Y)
    (f : ℝ × ℝ → ℝ≥0∞) (hf : Measurable f)
    [IsProbabilityMeasure ((volume.prod volume).withDensity f)]
    (hJoint : P.map (fun ω => (X ω, Y ω)) =
      (volume.prod volume).withDensity f)
    (hXInt : Integrable X P) :
    Integrable (fun ω => sourceJointDensityConditionalMeanValue f (Y ω)) P := by
  let pair : Ω → ℝ × ℝ := fun ω => (X ω, Y ω)
  have hPairMeas : Measurable pair := hX.prodMk hY
  have hFirst : Integrable (fun z : ℝ × ℝ => z.1)
      ((volume.prod volume).withDensity f) := by
    have hMap := (integrable_map_measure
      measurable_fst.aestronglyMeasurable hPairMeas.aemeasurable).2 hXInt
    simpa [pair, hJoint] using hMap
  have hRatioInt := sourceJointDensityConditionalMeanValue_integrable f hf hFirst
  have hMarginalMap : Integrable (sourceJointDensityConditionalMeanValue f)
      (((volume.prod volume).withDensity f).map Prod.snd) := by
    rw [sourceJointDensity_map_snd_eq_withDensity_marginal f hf]
    exact hRatioInt
  have hRatioJoint : Integrable
      (fun z : ℝ × ℝ => sourceJointDensityConditionalMeanValue f z.2)
      ((volume.prod volume).withDensity f) := by
    exact (integrable_map_measure
      (sourceJointDensityConditionalMeanValue_measurable f hf).aestronglyMeasurable
      measurable_snd.aemeasurable).1 hMarginalMap
  have hRatioPair : Integrable
      (fun z : ℝ × ℝ => sourceJointDensityConditionalMeanValue f z.2)
      (P.map pair) := by
    rw [hJoint]
    exact hRatioJoint
  have hG : Measurable
      (fun z : ℝ × ℝ => sourceJointDensityConditionalMeanValue f z.2) :=
    (sourceJointDensityConditionalMeanValue_measurable f hf).comp measurable_snd
  convert (integrable_map_measure
    hG.aestronglyMeasurable hPairMeas.aemeasurable).1 hRatioPair using 1
  funext ω
  rfl

end ProSto.Conditioning
