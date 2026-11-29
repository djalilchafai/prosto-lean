import Mathlib.Probability.Distributions.Exponential
import Mathlib.Probability.HasLaw
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Finite expectation of exponential sums

Source: the first implication in the proof of `exp-loi-0-1`,
`ch-poisson.tex`, lines 296–304. The course indexes its sequence by `n ≥ 1`;
Lean uses `ℕ`, so its index zero denotes the course's first term `E₁`.

Mathlib supplies the exponential density and the Gamma integral, but has no
dedicated theorem for the first moment of `expMeasure`. The auxiliary
calculation below derives that standard moment from those Mathlib APIs; it is
supporting library work, not a reconstruction of an extra proof step from the
course.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ProSto.Poisson

/-- Mathlib's Gamma density and Gamma integral give the usual exponential
mean `1/r`. This auxiliary calculation supplies the expectation identity
used by the course's monotone convergence argument. -/
theorem integral_id_expMeasure {r : ℝ} (hr : 0 < r) :
    ∫ x : ℝ, x ∂expMeasure r = 1 / r := by
  rw [expMeasure, gammaMeasure]
  have hpdf_meas : Measurable (gammaPDF 1 r) := by
    change Measurable (fun x => ENNReal.ofReal (gammaPDFReal 1 r x))
    exact ENNReal.measurable_ofReal.comp (measurable_gammaPDFReal 1 r)
  have hpdf_lt_top : ∀ᵐ x ∂volume, gammaPDF 1 r x < ∞ := by
    filter_upwards with x
    simp [gammaPDF]
  rw [integral_withDensity_eq_integral_toReal_smul hpdf_meas hpdf_lt_top]
  have hpdf (x : ℝ) : (gammaPDF 1 r x).toReal =
      if 0 ≤ x then r * Real.exp (-(r * x)) else 0 := by
    by_cases hx : 0 ≤ x
    · rw [gammaPDF_of_nonneg hx]
      rw [ENNReal.toReal_ofReal (by positivity)]
      simp [hx, Real.Gamma_one]
    · have hx' : x < 0 := lt_of_not_ge hx
      rw [gammaPDF_of_neg hx']
      simp [hx]
  calc
    (∫ x, (gammaPDF 1 r x).toReal • x ∂volume) =
        ∫ x, Set.indicator (Ici 0) (fun x : ℝ => r * Real.exp (-(r * x)) * x) x ∂volume := by
      apply integral_congr_ae
      filter_upwards with x
      rw [hpdf x]
      by_cases hx : 0 ≤ x <;> simp [hx, smul_eq_mul]
    _ = ∫ x in Ici 0, r * Real.exp (-(r * x)) * x ∂volume :=
      integral_indicator measurableSet_Ici
    _ = ∫ x in Ioi 0, r * Real.exp (-(r * x)) * x ∂volume := by
      rw [integral_Ici_eq_integral_Ioi]
    _ = ∫ x in Ioi 0, r * (x * Real.exp (-(r * x))) ∂volume := by
      congr 1
      funext x
      ring
    _ = r * ∫ x in Ioi 0, x * Real.exp (-(r * x)) ∂volume := integral_const_mul _ _
    _ = r * ((1 / r : ℝ) ^ (2 : ℝ) * Real.Gamma 2) := by
      congr 1
      have hgamma := Real.integral_rpow_mul_exp_neg_mul_Ioi
        (a := 2) (r := r) (by norm_num) hr
      simpa only [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one] using hgamma
    _ = 1 / r := by
      have hGamma2 : Real.Gamma 2 = 1 := by
        norm_num [Real.Gamma_nat_eq_factorial]
      rw [hGamma2]
      have hpow : (1 / r : ℝ) ^ (2 : ℝ) = (1 / r) ^ 2 := by
        norm_num
      rw [hpow]
      field_simp

/-- The identity variable is integrable under an exponential law; the
explicit finite mean above rules out the undefined-integral case. -/
theorem integrable_id_expMeasure {r : ℝ} (hr : 0 < r) :
    Integrable (fun x : ℝ => x) (expMeasure r) := by
  by_contra hnot
  have hzero := integral_undef hnot
  rw [integral_id_expMeasure hr] at hzero
  have hpos : 0 < 1 / r := by positivity
  linarith

private theorem expMeasure_nonnegative_ae (r : ℝ) :
    ∀ᵐ x ∂expMeasure r, 0 ≤ x := by
  have hneg : expMeasure r (Iio 0) = 0 := by
    rw [expMeasure, gammaMeasure, withDensity_apply _ measurableSet_Iio]
    simpa [exponentialPDF, gammaPDF, gammaPDFReal, exponentialPDFReal] using
      ProbabilityTheory.lintegral_exponentialPDF_of_nonpos
        (x := 0) (r := r) le_rfl
  rw [ae_iff]
  simpa [Set.Iio, not_le] using hneg

/-- A real-valued variable with exponential law is nonnegative almost surely;
thus its `ENNReal.ofReal` is the extended nonnegative term used in the sum. -/
theorem exponential_law_nonnegative_ae
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (E : Ω → ℝ) (r : ℝ) (hE : HasLaw E (expMeasure r) μ) :
    0 ≤ᵐ[μ] E := by
  have hnegative : μ {ω | E ω < 0} = 0 := by
    have hpreimage : {ω | E ω < 0} = E ⁻¹' Iio 0 := by
      ext ω
      simp [Set.mem_Iio]
    calc
      μ {ω | E ω < 0} = μ (E ⁻¹' Iio 0) := by rw [hpreimage]
      _ = (Measure.map E μ) (Iio 0) := by
        rw [← Measure.map_apply_of_aemeasurable hE.aemeasurable measurableSet_Iio]
      _ = expMeasure r (Iio 0) := by rw [hE.map_eq]
      _ = 0 := by
        simpa [Set.Iio, not_le] using (ae_iff.mp (expMeasure_nonnegative_ae r))
  exact (ae_iff).2 (by simpa [Set.mem_Iio, not_le] using hnegative)

/-- The text's sum of nonnegative real variables is represented as an
`ENNReal` tsum. Almost surely every term is nonnegative by the exponential
laws, so replacing each real term by `ENNReal.ofReal` preserves the extended
sum. The clipped right-hand side makes that interpretation explicit even on
the null set where an individual representative is negative. -/
theorem exponential_extended_sum_eq_clipped_ae
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (E : ℕ → Ω → ℝ) (rate : ℕ → ℝ)
    (hLaw : ∀ n, HasLaw (E n) (expMeasure (rate n)) μ) :
    (fun ω => ∑' n, ENNReal.ofReal (E n ω)) =ᵐ[μ]
      (fun ω => ∑' n, ENNReal.ofReal (max (E n ω) 0)) := by
  have hNonneg (n : ℕ) : ∀ᵐ ω ∂μ, 0 ≤ E n ω :=
    exponential_law_nonnegative_ae μ (E n) (rate n) (hLaw n)
  have hAllNonneg : ∀ᵐ ω ∂μ, ∀ n, 0 ≤ E n ω := by
    rw [ae_all_iff]
    exact fun n => hNonneg n
  filter_upwards [hAllNonneg] with ω hω
  congr 1
  funext n
  rw [max_eq_left (hω n)]

/-- If each `Eₙ` has exponential law with positive rate and the rate
reciprocals have finite sum, then their extended nonnegative sum is finite
almost surely. No independence assumption is used, matching the first
implication of `exp-loi-0-1`. The preceding AE identity makes explicit why
the `ENNReal` tsum is the text's extended sum of nonnegative real variables. -/
theorem exponential_sum_finite_ae_of_summable_mean
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E : ℕ → Ω → ℝ) (rate : ℕ → ℝ)
    (hrate : ∀ n, 0 < rate n)
    (hLaw : ∀ n, HasLaw (E n) (expMeasure (rate n)) μ)
    (hRates : Summable (fun n => 1 / rate n)) :
    μ {ω | (∑' n, ENNReal.ofReal (E n ω)) = ∞} = 0 := by
  let T : Ω → ℝ≥0∞ := fun ω => ∑' n, ENNReal.ofReal (E n ω)
  have hTermMeasurable (n : ℕ) : AEMeasurable (fun ω => ENNReal.ofReal (E n ω)) μ :=
    ENNReal.measurable_ofReal.comp_aemeasurable (hLaw n).aemeasurable
  have hTermIntegral (n : ℕ) :
      ∫⁻ ω, ENNReal.ofReal (E n ω) ∂μ = ENNReal.ofReal (1 / rate n) := by
    calc
      ∫⁻ ω, ENNReal.ofReal (E n ω) ∂μ =
          ∫⁻ x, ENNReal.ofReal x ∂expMeasure (rate n) :=
        (hLaw n).lintegral_comp (by fun_prop)
      _ = ENNReal.ofReal (∫ x, x ∂expMeasure (rate n)) := by
        symm
        exact ofReal_integral_eq_lintegral_ofReal
          (integrable_id_expMeasure (hrate n))
          (expMeasure_nonnegative_ae (rate n))
      _ = ENNReal.ofReal (1 / rate n) := by
        rw [integral_id_expMeasure (hrate n)]
  have hTMeasurable : AEMeasurable T μ := AEMeasurable.tsum hTermMeasurable
  have hTIntegral : ∫⁻ ω, T ω ∂μ = ∑' n, ENNReal.ofReal (1 / rate n) := by
    change ∫⁻ ω, (∑' n, ENNReal.ofReal (E n ω)) ∂μ = _
    rw [lintegral_tsum hTermMeasurable]
    simp_rw [hTermIntegral]
  have hRatesENN : (∑' n, ENNReal.ofReal (1 / rate n)) =
      ENNReal.ofReal (∑' n, 1 / rate n) := by
    exact (ENNReal.ofReal_tsum_of_nonneg
      (fun n => le_of_lt (one_div_pos.mpr (hrate n))) hRates).symm
  have hTIntegral_ne_top : (∫⁻ ω, T ω ∂μ) ≠ ∞ := by
    rw [hTIntegral, hRatesENN]
    exact ENNReal.ofReal_ne_top
  have hInfiniteSet : μ {ω | T ω = ∞} = 0 :=
    measure_eq_top_of_lintegral_ne_top hTMeasurable hTIntegral_ne_top
  simpa [T] using hInfiniteSet

end ProSto.Poisson
