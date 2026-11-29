import ProSto.Conditioning.SourceDominatedReferenceConditionalDensity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The conditional-density test formula for arbitrary product reference
spaces. This makes the bounded-test calculation available when the two
coordinates are finite-dimensional real vector spaces, not only when both
coordinates are `ℝ`.
-/

open MeasureTheory
open scoped ENNReal

set_option linter.style.haveILetI false

namespace ProSto.Conditioning

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- Numerator of a bounded conditional test under the normalized density row. -/
noncomputable def sourceDominatedReferenceGenericTestNumerator
    (μ : Measure α) (f : α × β → ℝ≥0∞) (φ : α → ℝ) (y : β) : ℝ :=
  ∫ x, (f (x, y)).toReal * φ x ∂μ

/-- The conditional test-function ratio on positive finite denominator rows,
totalized to zero on exceptional rows. -/
noncomputable def sourceDominatedReferenceGenericTestRatio
    (μ : Measure α) (f : α × β → ℝ≥0∞) (φ : α → ℝ) (y : β) : ℝ :=
  if _h : 0 < sourceDominatedReferenceSecondMarginal μ f y ∧
      sourceDominatedReferenceSecondMarginal μ f y < ∞ then
    sourceDominatedReferenceGenericTestNumerator μ f φ y /
      (sourceDominatedReferenceSecondMarginal μ f y).toReal
  else 0

/-- The positive extended test integral under a normalized density row,
multiplied by its marginal density, recovers the unnormalized row integral.
Unlike the real-valued ratio lemma below, this allows infinite test values. -/
theorem sourceDominatedReferenceGeneric_lintegral_eq_unnormalized
    (μ : Measure α) [SFinite μ] (f : α × β → ℝ≥0∞) (hf : Measurable f)
    (φ : α → ℝ≥0∞) (hφ : Measurable φ) (y : β)
    (hyPos : 0 < sourceDominatedReferenceSecondMarginal μ f y)
    (hyFinite : sourceDominatedReferenceSecondMarginal μ f y < ∞) :
    sourceDominatedReferenceSecondMarginal μ f y *
        (∫⁻ x, φ x ∂sourceDominatedReferenceConditionalRow μ f y) =
      ∫⁻ x, φ x * f (x, y) ∂μ := by
  let m := sourceDominatedReferenceSecondMarginal μ f y
  let g : α → ℝ≥0∞ := fun x => f (x, y) / m
  have hg : Measurable g := by
    dsimp [g, m]
    exact (hf.comp (measurable_id.prodMk measurable_const)).div_const _
  have hrow : sourceDominatedReferenceConditionalRow μ f y = μ.withDensity g := by
    rw [sourceDominatedReferenceConditionalRow]
    congr 1
    funext x
    simp [g, m, sourceDominatedReferenceConditionalRowDensity, hyPos, hyFinite]
  rw [hrow, lintegral_withDensity_eq_lintegral_mul μ hg hφ]
  change m * (∫⁻ x, g x * φ x ∂μ) = _
  calc
    m * (∫⁻ x, g x * φ x ∂μ) =
        (∫⁻ x, g x * φ x ∂μ) * m := by ac_rfl
    _ = ∫⁻ x, (g x * φ x) * m ∂μ :=
      (lintegral_mul_const' _ _ (ne_of_lt hyFinite)).symm
    _ = ∫⁻ x, φ x * f (x, y) ∂μ := by
      apply lintegral_congr
      intro x
      dsimp [g, m]
      rw [div_eq_mul_inv]
      have hm : sourceDominatedReferenceSecondMarginal μ f y *
          (sourceDominatedReferenceSecondMarginal μ f y)⁻¹ = 1 :=
        ENNReal.mul_inv_cancel (ne_of_gt hyPos) (ne_of_lt hyFinite)
      calc
        (f (x, y) * (sourceDominatedReferenceSecondMarginal μ f y)⁻¹ * φ x) *
            sourceDominatedReferenceSecondMarginal μ f y =
          (f (x, y) * φ x) *
            ((sourceDominatedReferenceSecondMarginal μ f y)⁻¹ *
              sourceDominatedReferenceSecondMarginal μ f y) := by ac_rfl
        _ = φ x * f (x, y) := by
          rw [show (sourceDominatedReferenceSecondMarginal μ f y)⁻¹ *
              sourceDominatedReferenceSecondMarginal μ f y = 1 by
                rw [mul_comm]
                exact hm]
          simp [mul_comm]

/-- The unnormalized positive-test identity holds on almost every fiber under
the actual marginal probability law of a product-density model. -/
theorem sourceDominatedReferenceGeneric_lintegral_eq_unnormalized_ae
    (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν]
    (f : α × β → ℝ≥0∞) (hf : Measurable f)
    [IsProbabilityMeasure ((μ.prod ν).withDensity f)]
    (φ : α → ℝ≥0∞) (hφ : Measurable φ) :
    ∀ᵐ y ∂ν.withDensity (sourceDominatedReferenceSecondMarginal μ f),
      sourceDominatedReferenceSecondMarginal μ f y *
          (∫⁻ x, φ x ∂sourceDominatedReferenceConditionalRow μ f y) =
        ∫⁻ x, φ x * f (x, y) ∂μ := by
  let q := sourceDominatedReferenceSecondMarginal μ f
  have hPos := sourceDominatedReferenceMarginal_pos_ae μ ν f hf
  have hFiniteRef := sourceDominatedReferenceSecondMarginal_lt_top_ae μ ν f hf
  have hFinite : ∀ᵐ y ∂ν.withDensity q, q y < ∞ := by
    rw [ae_withDensity_iff (sourceDominatedReferenceSecondMarginal_measurable μ f hf)]
    filter_upwards [hFiniteRef] with y hy _
    exact hy
  filter_upwards [hPos, hFinite] with y hyPos hyFinite
  exact sourceDominatedReferenceGeneric_lintegral_eq_unnormalized
    μ f hf φ hφ y hyPos hyFinite

/-- Integration against any positive finite normalized density row is the
source's numerator-over-marginal formula. -/
theorem sourceDominatedReferenceGeneric_row_integral_eq_ratio
    (μ : Measure α) [SFinite μ] (f : α × β → ℝ≥0∞) (hf : Measurable f)
    (φ : α → ℝ) (_hφ : Measurable φ) (y : β)
    (hyPos : 0 < sourceDominatedReferenceSecondMarginal μ f y)
    (hyFinite : sourceDominatedReferenceSecondMarginal μ f y < ∞)
    (hRow : Integrable φ (sourceDominatedReferenceConditionalRow μ f y)) :
    ∫ x, φ x ∂sourceDominatedReferenceConditionalRow μ f y =
      sourceDominatedReferenceGenericTestRatio μ f φ y := by
  let q : α → ℝ≥0∞ := fun x =>
    f (x, y) / sourceDominatedReferenceSecondMarginal μ f y
  have hGood : 0 < sourceDominatedReferenceSecondMarginal μ f y ∧
      sourceDominatedReferenceSecondMarginal μ f y < ∞ := ⟨hyPos, hyFinite⟩
  have hqMeas : Measurable q := by
    dsimp [q]
    exact (hf.comp (measurable_id.prodMk measurable_const)).div_const _
  have hMeasure : sourceDominatedReferenceConditionalRow μ f y = μ.withDensity q := by
    unfold sourceDominatedReferenceConditionalRow
    congr 1
    funext x
    simp [q, sourceDominatedReferenceConditionalRowDensity, hGood]
  have hqInt : Integrable φ (μ.withDensity q) := by
    rw [← hMeasure]
    exact hRow
  have hqFinite : ∀ᵐ x ∂μ, q x < ∞ := by
    have htotal : ∫⁻ x, q x ∂μ = 1 := by
      have hprob := sourceDominatedReferenceConditionalRow_isProbabilityMeasure
        μ f hf y hyPos hyFinite
      rw [← setLIntegral_univ,
        ← withDensity_apply q MeasurableSet.univ, ← hMeasure]
      exact hprob.measure_univ
    exact ae_lt_top hqMeas (by rw [htotal]; exact ENNReal.one_ne_top)
  rw [hMeasure]
  rw [integral_withDensity_eq_integral_toReal_smul hqMeas hqFinite]
  have hIntegrand : (fun x => (q x).toReal • φ x) =ᵐ[μ]
      (fun x => (sourceDominatedReferenceSecondMarginal μ f y).toReal⁻¹ *
        ((f (x, y)).toReal * φ x)) := by
    filter_upwards [] with x
    simp only [q, ENNReal.toReal_div, smul_eq_mul]
    ring
  rw [integral_congr_ae hIntegrand, integral_const_mul]
  simp [sourceDominatedReferenceGenericTestRatio,
    sourceDominatedReferenceGenericTestNumerator, hGood]
  rw [div_eq_mul_inv]
  ac_rfl

/-- For a probability density on a product reference space, the row integral
formula holds almost everywhere under the actual second marginal law for
every bounded measurable real test. -/
theorem sourceDominatedReferenceGeneric_row_integral_eq_ratio_ae
    (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν]
    (f : α × β → ℝ≥0∞) (hf : Measurable f)
    [IsProbabilityMeasure ((μ.prod ν).withDensity f)]
    (φ : α → ℝ) (hφ : Measurable φ)
    (hBound : ∃ C : ℝ, ∀ x, ‖φ x‖ ≤ C) :
    ∀ᵐ y ∂ν.withDensity (sourceDominatedReferenceSecondMarginal μ f),
      ∫ x, φ x ∂sourceDominatedReferenceConditionalRow μ f y =
        sourceDominatedReferenceGenericTestRatio μ f φ y := by
  let q := sourceDominatedReferenceSecondMarginal μ f
  have hPos := sourceDominatedReferenceMarginal_pos_ae μ ν f hf
  have hFiniteRef := sourceDominatedReferenceSecondMarginal_lt_top_ae μ ν f hf
  have hFinite : ∀ᵐ y ∂ν.withDensity q, q y < ∞ := by
    rw [ae_withDensity_iff (sourceDominatedReferenceSecondMarginal_measurable μ f hf)]
    filter_upwards [hFiniteRef] with y hy _
    exact hy
  filter_upwards [hPos, hFinite] with y hyPos hyFinite
  obtain ⟨C, hC⟩ := hBound
  have hα : Nonempty α := by
    by_contra hEmpty
    have hUniv : (Set.univ : Set (α × β)) = ∅ := by
      ext p
      exact (hEmpty ⟨p.1⟩).elim
    have hZero : ((μ.prod ν).withDensity f) Set.univ = 0 := by
      rw [hUniv, measure_empty]
    have hOne : ((μ.prod ν).withDensity f) Set.univ = 1 := measure_univ
    rw [hZero] at hOne
    norm_num at hOne
  letI : Nonempty α := hα
  have hC0 : 0 ≤ C := by
    have h0 := norm_nonneg (φ (Classical.choice hα))
    exact le_trans h0 (hC _)
  have hRowProb := sourceDominatedReferenceConditionalRow_isProbabilityMeasure
    μ f hf y hyPos hyFinite
  letI : IsProbabilityMeasure (sourceDominatedReferenceConditionalRow μ f y) := hRowProb
  have hRow : Integrable φ (sourceDominatedReferenceConditionalRow μ f y) :=
    Integrable.of_bound hφ.stronglyMeasurable.aestronglyMeasurable C
      (Filter.Eventually.of_forall hC)
  exact sourceDominatedReferenceGeneric_row_integral_eq_ratio
    μ f hf φ hφ y hyPos hyFinite hRow

end ProSto.Conditioning
