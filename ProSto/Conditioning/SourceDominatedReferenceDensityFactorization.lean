import ProSto.Conditioning.SourceDominatedReferenceConditionalDensity

/-! Source occurrence `ch-conditionnement.tex:claim-869-140`, line 869.
For a joint law with density relative to a product reference measure, its
conditional row density times the marginal density recovers the joint density
for almost every conditioning value under the marginal law. -/

open MeasureTheory
open scoped ENNReal

namespace ProSto.Conditioning

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- The source density factorizes as conditional-row density times the
second-coordinate marginal density, for almost every conditioning value under
the marginal law. -/
theorem sourceDominatedReference_jointDensity_eq_conditional_mul_marginal
    (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν]
    (f : α × β → ℝ≥0∞) (hf : Measurable f)
    [IsProbabilityMeasure ((μ.prod ν).withDensity f)] :
    ∀ᵐ y ∂ν.withDensity (sourceDominatedReferenceSecondMarginal μ f),
      ∀ x, f (x, y) =
        sourceDominatedReferenceConditionalRowDensity μ f x y *
          sourceDominatedReferenceSecondMarginal μ f y := by
  let q := sourceDominatedReferenceSecondMarginal μ f
  have hqMeas : Measurable q := by
    dsimp [q]
    exact sourceDominatedReferenceSecondMarginal_measurable μ f hf
  have hpos : ∀ᵐ y ∂ν.withDensity q, 0 < q y := by
    simpa [q] using sourceDominatedReferenceMarginal_pos_ae μ ν f hf
  have hfiniteν : ∀ᵐ y ∂ν, q y < ∞ := by
    simpa [q] using sourceDominatedReferenceSecondMarginal_lt_top_ae μ ν f hf
  have hfinite : ∀ᵐ y ∂ν.withDensity q, q y < ∞ :=
    (withDensity_absolutelyContinuous ν q).ae_le hfiniteν
  filter_upwards [hpos, hfinite] with y hyPos hyFinite
  intro x
  have hq0 : q y ≠ 0 := ne_of_gt hyPos
  have hqTop : q y ≠ ∞ := ne_of_lt hyFinite
  simp [q, sourceDominatedReferenceConditionalRowDensity, hyPos, hyFinite,
    ENNReal.div_mul_cancel hq0 hqTop]

end ProSto.Conditioning
