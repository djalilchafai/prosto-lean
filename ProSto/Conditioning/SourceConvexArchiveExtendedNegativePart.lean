import ProSto.Conditioning.SourceConvexArchiveExtendedObjects

/-! A finite convex function of an L1 input has integrable negative part,
even when its positive expectation is infinite. The affine lower support
is derived; there is no hidden convex-moment or sign premise. -/
open MeasureTheory ProbabilityTheory Set Filter
noncomputable section
namespace ProSto.Conditioning

theorem sourceConvexExtended_negative_part_integrable
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ) (hi : Integrable X P) (φ : ℝ → ℝ) (hφ : ConvexOn ℝ univ φ) :
    Integrable (fun ω => max (-φ (X ω)) 0) P := by
  have hc : Continuous φ := continuousOn_univ.mp (hφ.continuousOn isOpen_univ)
  have hg : Continuous (fun t => max (-φ t) 0) := hc.neg.max continuous_const
  have ha : Integrable (fun ω => (sourceConvexExtendedSupport φ hφ).1*X ω+
      (sourceConvexExtendedSupport φ hφ).2) P :=
    (hi.const_mul _).add (integrable_const _)
  apply ha.norm.mono' (hg.comp_aestronglyMeasurable hi.aestronglyMeasurable)
  filter_upwards [] with ω
  rw [Real.norm_of_nonneg (le_max_right _ _),Real.norm_eq_abs]
  apply max_le
  · have hl := sourceConvexExtended_support_le φ hφ (X ω)
    have hn := neg_abs_le ((sourceConvexExtendedSupport φ hφ).1*X ω+
      (sourceConvexExtendedSupport φ hφ).2)
    linarith
  · exact abs_nonneg _

end ProSto.Conditioning
