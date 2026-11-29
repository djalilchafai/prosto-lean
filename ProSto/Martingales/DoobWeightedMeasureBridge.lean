import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# The weighted measure in Doob's queue argument

Source: `ch-martingales.tex`, proof of `doobmaxineq` (ii), lines 1560–1578.
The course uses the first-hit estimate with the indicator of `{Y ≥ r}` and
then regards `X` as a density. This file isolates the measure-theoretic
conversion: the real first-hit estimate implies the corresponding
`ENNReal` tail bound for `μ.withDensity (ENNReal.ofReal ∘ X)`, and integration
against that weighted measure is the same as integration of the product
density under `μ`. It does not prove the first-hit estimate or perform the
subsequent Layercake integration.
-/

open MeasureTheory

namespace ProSto.Martingales

/-- Convert the real threshold estimate from the course to an `ENNReal` tail
estimate for the measure with density `X`. -/
theorem doob_real_tail_bound_to_weighted_measure
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X Y : Ω → ℝ) (hX : Integrable X μ)
    (hXnonneg : 0 ≤ᵐ[μ] X)
    (hYmeas : Measurable Y)
    (hTailReal : ∀ r : ℝ, 0 < r →
      r * μ.real {ω | r ≤ Y ω} ≤
        ∫ ω, X ω * Set.indicator {ω | r ≤ Y ω} (fun _ => (1 : ℝ)) ω ∂μ)
    (r : ℝ) (hr : 0 < r) :
    ENNReal.ofReal r * μ {ω | r ≤ Y ω} ≤
      (μ.withDensity (fun ω => ENNReal.ofReal (X ω))) {ω | r ≤ Y ω} := by
  let s : Set Ω := {ω | r ≤ Y ω}
  have hs : MeasurableSet s := hYmeas measurableSet_Ici
  have hfi : Integrable (fun ω => X ω * Set.indicator s (fun _ => (1 : ℝ)) ω) μ := by
    have hInd : Integrable (Set.indicator s X) μ := hX.indicator hs
    apply hInd.congr
    filter_upwards with ω
    by_cases hω : ω ∈ s <;> simp [Set.indicator, hω]
  have hfnn : 0 ≤ᵐ[μ] fun ω => X ω * Set.indicator s (fun _ => (1 : ℝ)) ω := by
    filter_upwards [hXnonneg] with ω hω
    by_cases hsω : ω ∈ s
    · simpa [Set.indicator, hsω] using hω
    · simp [Set.indicator, hsω]
  have hIntegral :
      ENNReal.ofReal (∫ ω, X ω * Set.indicator s (fun _ => (1 : ℝ)) ω ∂μ) =
        ∫⁻ ω in s, ENNReal.ofReal (X ω) ∂μ := by
    rw [ofReal_integral_eq_lintegral_ofReal hfi hfnn]
    rw [← lintegral_indicator hs]
    apply lintegral_congr_ae
    filter_upwards with ω
    by_cases hω : ω ∈ s <;> simp [Set.indicator, hω]
  have hMeasure : ENNReal.ofReal (μ.real s) = μ s := by
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ s)]
  have hWeighted :
      (μ.withDensity (fun ω => ENNReal.ofReal (X ω))) s =
        ∫⁻ ω in s, ENNReal.ofReal (X ω) ∂μ := withDensity_apply _ hs
  calc
    ENNReal.ofReal r * μ s = ENNReal.ofReal (r * μ.real s) := by
      rw [← hMeasure, ← ENNReal.ofReal_mul hr.le]
    _ ≤ ENNReal.ofReal
        (∫ ω, X ω * Set.indicator s (fun _ => (1 : ℝ)) ω ∂μ) :=
      ENNReal.ofReal_le_ofReal (hTailReal r hr)
    _ = ∫⁻ ω in s, ENNReal.ofReal (X ω) ∂μ := hIntegral
    _ = (μ.withDensity (fun ω => ENNReal.ofReal (X ω))) s := hWeighted.symm

/-- Convert a moment under the measure with density `X` to the corresponding
`ENNReal` integral of the product under `μ`. The identity is valid without
assuming either side finite. -/
theorem doob_weighted_moment_eq_lintegral_product
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) (X Y : Ω → ℝ) (p : ℝ)
    (hX : Integrable X μ) (hXnonneg : 0 ≤ᵐ[μ] X) :
    ∫⁻ ω, ENNReal.ofReal (Y ω ^ p) ∂(μ.withDensity (fun ω => ENNReal.ofReal (X ω))) =
      ∫⁻ ω, ENNReal.ofReal (X ω * Y ω ^ p) ∂μ := by
  have hDensity : AEMeasurable (fun ω => ENNReal.ofReal (X ω)) μ :=
    hX.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hDensityFinite : ∀ᵐ ω ∂μ, ENNReal.ofReal (X ω) < ⊤ := by
    filter_upwards with ω
    exact ENNReal.ofReal_lt_top
  rw [lintegral_withDensity_eq_lintegral_mul_non_measurable₀ (μ := μ)
    hDensity hDensityFinite (fun ω => ENNReal.ofReal (Y ω ^ p))]
  apply lintegral_congr_ae
  filter_upwards [hXnonneg] with ω hXω
  by_cases hYpow : 0 ≤ Y ω ^ p
  · change ENNReal.ofReal (X ω) * ENNReal.ofReal (Y ω ^ p) =
      ENNReal.ofReal (X ω * Y ω ^ p)
    rw [← ENNReal.ofReal_mul hXω]
  · have hYpow' : Y ω ^ p < 0 := lt_of_not_ge hYpow
    have hProduct : X ω * Y ω ^ p ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hXω hYpow'.le
    simp [ENNReal.ofReal_eq_zero.mpr hProduct, ENNReal.ofReal_eq_zero.mpr hYpow'.le]

end ProSto.Martingales
