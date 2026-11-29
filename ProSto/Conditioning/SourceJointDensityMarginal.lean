import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Source occurrence `ch-conditionnement.tex:claim-734-134`, lines 734–773.
For a joint Lebesgue density, the marginal law of the second coordinate has
density given by integrating the joint density over the first coordinate.
This is the Tonelli step underlying the conditional-mean ratio. -/

open MeasureTheory
open scoped ENNReal

namespace ProSto.Conditioning

/-- The marginal density in the second coordinate, defined by the row
integral of a nonnegative joint density. -/
noncomputable def sourceJointDensitySecondMarginal
    (f : ℝ × ℝ → ℝ≥0∞) (y : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, f (x, y) ∂volume

/-- The second-coordinate marginal of an absolutely continuous joint law is
absolutely continuous with the row-integral density. -/
theorem sourceJointDensity_map_snd_eq_withDensity_marginal
    (f : ℝ × ℝ → ℝ≥0∞) (hf : Measurable f) :
    ((volume.prod volume).withDensity f).map Prod.snd =
      volume.withDensity (sourceJointDensitySecondMarginal f) := by
  ext s hs
  rw [Measure.map_apply measurable_snd hs,
    withDensity_apply _ (measurable_snd hs),
    withDensity_apply _ hs]
  have hset : (Prod.snd : ℝ × ℝ → ℝ) ⁻¹' s =
      (Set.univ : Set ℝ) ×ˢ s := by
    ext z
    rcases z with ⟨x, y⟩
    simp
  rw [hset]
  rw [MeasureTheory.setLIntegral_prod_symm f (hf.aemeasurable.restrict)]
  simp [sourceJointDensitySecondMarginal]

/-- The marginal density is measurable by Tonelli's theorem. -/
theorem sourceJointDensitySecondMarginal_measurable
    (f : ℝ × ℝ → ℝ≥0∞) (hf : Measurable f) :
    Measurable (sourceJointDensitySecondMarginal f) :=
  hf.lintegral_prod_left'

/-- If the joint density defines a probability law, then its row-integral
marginal density also defines a probability law. -/
theorem sourceJointDensity_marginal_isProbabilityMeasure
    (f : ℝ × ℝ → ℝ≥0∞) (hf : Measurable f)
    [IsProbabilityMeasure ((volume.prod volume).withDensity f)] :
    IsProbabilityMeasure
      (volume.withDensity (sourceJointDensitySecondMarginal f)) := by
  rw [← sourceJointDensity_map_snd_eq_withDensity_marginal f hf]
  infer_instance

/-- The marginal density is strictly positive almost everywhere under the
marginal law itself. Values on its zero set are immaterial for conditional
ratios. -/
theorem sourceJointDensity_marginal_pos_ae
    (f : ℝ × ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∀ᵐ y ∂volume.withDensity (sourceJointDensitySecondMarginal f),
      0 < sourceJointDensitySecondMarginal f y := by
  rw [ae_withDensity_iff (sourceJointDensitySecondMarginal_measurable f hf)]
  filter_upwards [] with y hy
  rcases lt_or_eq_of_le (bot_le : (0 : ℝ≥0∞) ≤
      sourceJointDensitySecondMarginal f y) with hpos | hzero
  · exact hpos
  · exact (hy hzero.symm).elim

/-- When the joint density has total mass one, its row-integral marginal
density is finite Lebesgue-almost everywhere. -/
theorem sourceJointDensitySecondMarginal_lt_top_ae
    (f : ℝ × ℝ → ℝ≥0∞) (hf : Measurable f)
    [IsProbabilityMeasure ((volume.prod volume).withDensity f)] :
    ∀ᵐ y ∂volume,
      sourceJointDensitySecondMarginal f y < ∞ := by
  have hmarginal : IsProbabilityMeasure
      (volume.withDensity (sourceJointDensitySecondMarginal f)) :=
    sourceJointDensity_marginal_isProbabilityMeasure f hf
  have htotal : ∫⁻ y, sourceJointDensitySecondMarginal f y ∂volume = 1 := by
    rw [← setLIntegral_univ,
      ← withDensity_apply (sourceJointDensitySecondMarginal f)
        MeasurableSet.univ]
    exact measure_univ
  exact ae_lt_top (sourceJointDensitySecondMarginal_measurable f hf)
    (by rw [htotal]; exact ENNReal.one_ne_top)

end ProSto.Conditioning
