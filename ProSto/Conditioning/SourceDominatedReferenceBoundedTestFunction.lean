import ProSto.Conditioning.SourceDominatedReferenceConditionalDensity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod

/-! Source occurrences `ch-conditionnement.tex:claim-835-138/139`, lines
835–867. This component identifies the bounded observable's row expectation
with the normalized density ratio on every positive finite row, and hence
almost everywhere under the marginal law. -/

open MeasureTheory
open scoped ENNReal

namespace ProSto.Conditioning

/-- The signed row numerator for a bounded real test function. -/
noncomputable def sourceDominatedReferenceTestNumerator
    (μ : Measure ℝ) (f : ℝ × ℝ → ℝ≥0∞) (φ : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ x, (f (x, y)).toReal * φ x ∂μ

/-- The normalized density-ratio version of the conditional test-function
expectation, totalized by zero on rows with zero or infinite marginal mass. -/
noncomputable def sourceDominatedReferenceTestRatio
    (μ : Measure ℝ) (f : ℝ × ℝ → ℝ≥0∞) (φ : ℝ → ℝ) (y : ℝ) : ℝ :=
  if _h : 0 < sourceDominatedReferenceSecondMarginal μ f y ∧
      sourceDominatedReferenceSecondMarginal μ f y < ∞ then
    sourceDominatedReferenceTestNumerator μ f φ y /
      (sourceDominatedReferenceSecondMarginal μ f y).toReal
  else 0

/-- The bounded test-function numerator is measurable in the conditioning
coordinate. -/
theorem sourceDominatedReferenceTestNumerator_measurable
    (μ : Measure ℝ) [SFinite μ] (f : ℝ × ℝ → ℝ≥0∞) (hf : Measurable f)
    (φ : ℝ → ℝ) (hφ : Measurable φ) :
    Measurable (sourceDominatedReferenceTestNumerator μ f φ) := by
  have hIntegrand : Measurable
      (fun z : ℝ × ℝ => (f z).toReal * φ z.1) :=
    (ENNReal.measurable_toReal.comp hf).mul (hφ.comp measurable_fst)
  exact hIntegrand.stronglyMeasurable.integral_prod_left'.measurable

/-- The totalized density-ratio version is measurable in the conditioning
coordinate. -/
theorem sourceDominatedReferenceTestRatio_measurable
    (f : ℝ × ℝ → ℝ≥0∞) (hf : Measurable f)
    (φ : ℝ → ℝ) (hφ : Measurable φ) :
    Measurable (sourceDominatedReferenceTestRatio MeasureTheory.volume f φ) := by
  let q := sourceDominatedReferenceSecondMarginal MeasureTheory.volume f
  have hq : Measurable q :=
    sourceDominatedReferenceSecondMarginal_measurable MeasureTheory.volume f hf
  have hn : Measurable
      (sourceDominatedReferenceTestNumerator MeasureTheory.volume f φ) :=
    sourceDominatedReferenceTestNumerator_measurable MeasureTheory.volume f hf φ hφ
  have hGood : MeasurableSet {y : ℝ | 0 < q y ∧ q y < ∞} := by
    exact (measurableSet_lt measurable_const hq).inter
      (measurableSet_lt hq measurable_const)
  have hden : Measurable (fun y : ℝ => (q y).toReal) :=
    ENNReal.measurable_toReal.comp hq
  change Measurable (fun y => if 0 < q y ∧ q y < ∞ then
    sourceDominatedReferenceTestNumerator MeasureTheory.volume f φ y /
      (q y).toReal else 0)
  exact (hn.div hden).ite hGood measurable_const

/-- On each positive finite row, integration against the normalized row
measure equals the source density-ratio formula, provided the row observable
is integrable. -/
theorem sourceDominatedReference_row_integral_eq_ratio
    (μ : Measure ℝ) (f : ℝ × ℝ → ℝ≥0∞) (hf : Measurable f)
    (φ : ℝ → ℝ) (_hφ : Measurable φ) (y : ℝ)
    (hyPos : 0 < sourceDominatedReferenceSecondMarginal μ f y)
    (hyFinite : sourceDominatedReferenceSecondMarginal μ f y < ∞)
    (hRow : Integrable φ (sourceDominatedReferenceConditionalRow μ f y)) :
    ∫ x, φ x ∂sourceDominatedReferenceConditionalRow μ f y =
      sourceDominatedReferenceTestRatio μ f φ y := by
  let q : ℝ → ℝ≥0∞ := fun x =>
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
  have hIntegrand : (fun x : ℝ => (q x).toReal • φ x) =ᵐ[μ]
      (fun x => (sourceDominatedReferenceSecondMarginal μ f y).toReal⁻¹ *
        ((f (x, y)).toReal * φ x)) := by
    filter_upwards [] with x
    simp only [q, ENNReal.toReal_div, smul_eq_mul]
    ring
  rw [integral_congr_ae hIntegrand, integral_const_mul]
  by_cases h : 0 < sourceDominatedReferenceSecondMarginal μ f y ∧
      sourceDominatedReferenceSecondMarginal μ f y < ∞
  · simp [sourceDominatedReferenceTestRatio, sourceDominatedReferenceTestNumerator, h]
    rw [div_eq_mul_inv]
    ac_rfl
  · exact (h hGood).elim

/-- The row integral formula holds almost everywhere under the marginal law;
the exceptional zero/infinite denominator rows have marginal probability zero. -/
theorem sourceDominatedReference_row_integral_eq_ratio_ae
    (f : ℝ × ℝ → ℝ≥0∞) (hf : Measurable f)
    [IsProbabilityMeasure ((MeasureTheory.volume.prod MeasureTheory.volume).withDensity f)]
    (φ : ℝ → ℝ) (hφ : Measurable φ)
    (hBound : ∃ C : ℝ, ∀ x, ‖φ x‖ ≤ C) :
    ∀ᵐ y ∂MeasureTheory.volume.withDensity
        (sourceDominatedReferenceSecondMarginal MeasureTheory.volume f),
      ∫ x, φ x ∂sourceDominatedReferenceConditionalRow MeasureTheory.volume f y =
        sourceDominatedReferenceTestRatio MeasureTheory.volume f φ y := by
  let q := sourceDominatedReferenceSecondMarginal MeasureTheory.volume f
  have hPos := sourceDominatedReferenceMarginal_pos_ae
    MeasureTheory.volume MeasureTheory.volume f hf
  have hFiniteRef := sourceDominatedReferenceSecondMarginal_lt_top_ae
    MeasureTheory.volume MeasureTheory.volume f hf
  have hFinite : ∀ᵐ y ∂MeasureTheory.volume.withDensity q, q y < ∞ := by
    rw [ae_withDensity_iff (sourceDominatedReferenceSecondMarginal_measurable
      MeasureTheory.volume f hf)]
    filter_upwards [hFiniteRef] with y hy _
    exact hy
  filter_upwards [hPos, hFinite] with y hyPos hyFinite
  obtain ⟨C, hC⟩ := hBound
  have hC0 : 0 ≤ C := by
    have := norm_nonneg (φ 0)
    exact le_trans this (hC 0)
  have hprob := sourceDominatedReferenceConditionalRow_isProbabilityMeasure
    MeasureTheory.volume f hf y hyPos hyFinite
  have hRow : Integrable φ
      (sourceDominatedReferenceConditionalRow MeasureTheory.volume f y) := by
    apply Integrable.of_bound hφ.stronglyMeasurable.aestronglyMeasurable C
    filter_upwards [] with x
    exact hC x
  exact sourceDominatedReference_row_integral_eq_ratio
    MeasureTheory.volume f hf φ hφ y hyPos hyFinite hRow

end ProSto.Conditioning
