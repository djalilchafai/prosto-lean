import ProSto.Conditioning.SourceDominatedReferenceIndependence
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

/-! Source occurrence `ch-conditionnement.tex:claim-869-141`, line 869.
This file bridges the conditional-kernel independence criterion to the
conditional-density statement in the source text. -/

open MeasureTheory
open scoped ENNReal ProbabilityTheory

namespace ProSto.Conditioning

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- The first-coordinate marginal density relative to its reference measure. -/
noncomputable def sourceDominatedReferenceFirstMarginal
    (ν : Measure β) (f : α × β → ℝ≥0∞) (x : α) : ℝ≥0∞ :=
  ∫⁻ y, f (x, y) ∂ν

/-- Tonelli identifies the first marginal of a product-density law with the
measure defined by its first-coordinate marginal density. -/
theorem sourceDominatedReference_map_fst_eq_withDensity_marginal
    (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν]
    (f : α × β → ℝ≥0∞) (hf : Measurable f) :
    ((μ.prod ν).withDensity f).map Prod.fst =
      μ.withDensity (sourceDominatedReferenceFirstMarginal ν f) := by
  ext s hs
  rw [Measure.map_apply measurable_fst hs, withDensity_apply _ hs]
  have hset : (Prod.fst : α × β → α) ⁻¹' s = s ×ˢ (Set.univ : Set β) := by
    ext z
    rcases z with ⟨x, y⟩
    simp
  rw [hset, withDensity_apply _ (hs.prod MeasurableSet.univ)]
  rw [setLIntegral_prod f (hf.aemeasurable.restrict)]
  simp [sourceDominatedReferenceFirstMarginal]

/-- For a positive finite fiber, equality of the conditional law and the
first marginal law is equivalent to equality almost everywhere of their
densities with respect to the first reference measure. -/
theorem sourceDominatedReference_conditionalKernel_eq_marginal_iff_density_ae
    (f : ℝ × ℝ → ℝ≥0∞) (hf : Measurable f) (y : ℝ)
    (hyPos : 0 < sourceDominatedReferenceSecondMarginal volume f y)
    (hyFinite : sourceDominatedReferenceSecondMarginal volume f y < ∞) :
    sourceDominatedReferenceMarkovKernel f hf y =
        Measure.map Prod.fst ((volume.prod volume).withDensity f) ↔
      ∀ᵐ x ∂volume,
        sourceDominatedReferenceConditionalRowDensity volume f x y =
          sourceDominatedReferenceFirstMarginal volume f x := by
  rw [sourceDominatedReferenceMarkovKernel_eq_conditionalRow f hf y hyPos hyFinite,
    sourceDominatedReference_map_fst_eq_withDensity_marginal volume volume f hf]
  change volume.withDensity
      (fun x => sourceDominatedReferenceConditionalRowDensity volume f x y) =
        volume.withDensity (sourceDominatedReferenceFirstMarginal volume f) ↔ _
  simp only [sourceDominatedReferenceConditionalRowDensity]
  rw [withDensity_eq_iff_of_sigmaFinite
    (sourceDominatedReferenceConditionalRow_density_measurable volume f hf y).aemeasurable
    (by
      have hq : Measurable (sourceDominatedReferenceFirstMarginal volume f) := by
        exact hf.lintegral_prod_right'
      exact hq.aemeasurable)]
  rfl

/-- Independence holds exactly when the conditional density of the first
coordinate equals its marginal density for marginal-almost every second
coordinate and reference-almost every first coordinate. -/
theorem sourceDominatedReference_independence_iff_conditionalDensity_eq_marginal_ae
    (f : ℝ × ℝ → ℝ≥0∞) (hf : Measurable f)
    [IsProbabilityMeasure ((volume.prod volume).withDensity f)] :
    Measure.map Prod.swap ((volume.prod volume).withDensity f) =
        (volume.withDensity (sourceDominatedReferenceSecondMarginal volume f)).prod
          (Measure.map Prod.fst ((volume.prod volume).withDensity f)) ↔
      ∀ᵐ y ∂volume.withDensity (sourceDominatedReferenceSecondMarginal volume f),
        ∀ᵐ x ∂volume,
          sourceDominatedReferenceConditionalRowDensity volume f x y =
            sourceDominatedReferenceFirstMarginal volume f x := by
  rw [sourceDominatedReference_independence_iff_kernel_eq_marginal_ae f hf]
  let q := sourceDominatedReferenceSecondMarginal volume f
  have hGood : ∀ᵐ y ∂volume.withDensity q,
      0 < q y ∧ q y < ∞ := by
    have hpos := sourceDominatedReferenceMarginal_pos_ae volume volume f hf
    have hfiniteν := sourceDominatedReferenceSecondMarginal_lt_top_ae
      volume volume f hf
    have hfinite : ∀ᵐ y ∂volume.withDensity q, q y < ∞ :=
      (withDensity_absolutelyContinuous volume q).ae_le hfiniteν
    filter_upwards [hpos, hfinite] with y hyPos hyFinite
    exact ⟨by simpa [q] using hyPos, hyFinite⟩
  constructor
  · intro hKernel
    filter_upwards [hKernel, hGood] with y hKernel hy
    have hyPos : 0 < sourceDominatedReferenceSecondMarginal volume f y := by
      simpa [q] using hy.1
    have hyFinite : sourceDominatedReferenceSecondMarginal volume f y < ∞ := by
      simpa [q] using hy.2
    exact (sourceDominatedReference_conditionalKernel_eq_marginal_iff_density_ae
      f hf y hyPos hyFinite).mp hKernel
  · intro hDensity
    filter_upwards [hDensity, hGood] with y hDensity hy
    have hyPos : 0 < sourceDominatedReferenceSecondMarginal volume f y := by
      simpa [q] using hy.1
    have hyFinite : sourceDominatedReferenceSecondMarginal volume f y < ∞ := by
      simpa [q] using hy.2
    exact (sourceDominatedReference_conditionalKernel_eq_marginal_iff_density_ae
      f hf y hyPos hyFinite).mpr hDensity

end ProSto.Conditioning
