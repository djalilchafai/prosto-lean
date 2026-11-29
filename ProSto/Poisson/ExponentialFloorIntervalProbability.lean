import Mathlib.Probability.Distributions.Exponential
import ProSto.Poisson.ExponentialIntervalIntegral

/-!
# The exponential floor/fraction event is an interval event

Source: `ch-poisson.tex`, proof of Lemma `geoexp`, item (ii), lines 233–240.
The text identifies `{⌊Y⌋ = n, Y - ⌊Y⌋ ≤ u}` with `{Y ∈ [n,n+u]}`, then
recognizes the probability as the exponential density integral on that
interval. This module formalizes that event identification and the pushforward
probability under an exponential law, ending at Mathlib's `ENNReal` density
integral and converting it to the real interval integral displayed in the
text. It also composes the preceding fundamental-theorem calculation. It
deliberately does not prove independence or the marginal laws.
-/

open MeasureTheory
open ProbabilityTheory
open Set
open scoped ENNReal

namespace ProSto.Poisson

set_option linter.style.haveILetI false in
private theorem expMeasure_Icc_eq_intervalIntegral
    (rate : ℝ) (hrate : 0 < rate) (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
    expMeasure rate (Icc a b) =
      ENNReal.ofReal (∫ x in a..b, rate * Real.exp (-rate * x)) := by
  let f : ℝ → ℝ := fun x => rate * Real.exp (-rate * x)
  have h_density : expMeasure rate (Icc a b) = ∫⁻ x in Icc a b, exponentialPDF rate x ∂volume := by
    rw [expMeasure, ProbabilityTheory.gammaMeasure, withDensity_apply _ measurableSet_Icc]
    simp [ProbabilityTheory.exponentialPDF, ProbabilityTheory.gammaPDF,
      ProbabilityTheory.gammaPDFReal, ProbabilityTheory.exponentialPDFReal]
  have h_pdf :
      (∫⁻ x in Icc a b, exponentialPDF rate x ∂volume) =
        ∫⁻ x in Icc a b, ENNReal.ofReal (f x) ∂volume := by
    apply setLIntegral_congr_fun measurableSet_Icc
    intro x hx
    rw [ProbabilityTheory.exponentialPDF_of_nonneg (ha.trans hx.1)]
    simp [f]
  have h_nonneg : 0 ≤ᵐ[volume.restrict (Icc a b)] f := by
    filter_upwards [] with x
    exact mul_nonneg hrate.le (Real.exp_nonneg _)
  have h_meas : AEStronglyMeasurable f (volume.restrict (Icc a b)) := by
    dsimp [f]
    fun_prop
  have h_real_integral :
      (∫ x in Icc a b, f x ∂volume) =
        ENNReal.toReal (∫⁻ x in Icc a b, ENNReal.ofReal (f x) ∂volume) := by
    simpa using integral_eq_lintegral_of_nonneg_ae h_nonneg h_meas
  haveI : IsProbabilityMeasure (expMeasure rate) := ProbabilityTheory.isProbabilityMeasure_expMeasure hrate
  have hlin_ne_top : (∫⁻ x in Icc a b, exponentialPDF rate x ∂volume) ≠ ⊤ := by
    rw [← h_density]
    exact measure_ne_top (expMeasure rate) (Icc a b)
  have h_set_integral :
      (∫ x in Icc a b, f x ∂volume) =
        ENNReal.toReal (∫⁻ x in Icc a b, exponentialPDF rate x ∂volume) := by
    rw [h_real_integral, h_pdf]
  have h_set_integral' :
      ENNReal.ofReal (∫ x in Icc a b, f x ∂volume) =
        ∫⁻ x in Icc a b, exponentialPDF rate x ∂volume := by
    rw [h_set_integral, ENNReal.ofReal_toReal hlin_ne_top]
  calc
    expMeasure rate (Icc a b) = ∫⁻ x in Icc a b, exponentialPDF rate x ∂volume := h_density
    _ = ENNReal.ofReal (∫ x in Icc a b, f x ∂volume) := h_set_integral'.symm
    _ = ENNReal.ofReal (∫ x in a..b, f x ∂volume) := by
      congr 1
      rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hab]
    _ = ENNReal.ofReal (∫ x in a..b, rate * Real.exp (-rate * x)) := by rfl

/-- For a nonnegative real number, the integer-part/fraction event in
`ch-poisson.tex:236–237` is exactly membership in the closed interval
`[n,n+u]`, when `0 ≤ u < 1`. -/
theorem floor_fraction_event_iff_interval
    (y u : ℝ) (n : ℕ) (hy : 0 ≤ y) (_hu : 0 ≤ u) (hu_one : u < 1) :
    (Nat.floor y = n ∧ y - (Nat.floor y : ℝ) ≤ u) ↔
      y ∈ Icc (n : ℝ) ((n : ℝ) + u) := by
  constructor
  · rintro ⟨hfloor, hfrac⟩
    have hfloor_bounds := (Nat.floor_eq_iff hy).mp hfloor
    rcases hfloor_bounds with ⟨hn_le, hn_lt⟩
    constructor
    · exact hn_le
    · have hupper : y ≤ (n : ℝ) + u := by
        have : y - (n : ℝ) ≤ u := by simpa [hfloor] using hfrac
        linarith
      exact hupper
  · intro hy_interval
    rcases hy_interval with ⟨hn_le, hy_upper⟩
    have hn_lt : y < (n : ℝ) + 1 := by linarith
    have hfloor : Nat.floor y = n := (Nat.floor_eq_iff hy).2 ⟨hn_le, hn_lt⟩
    refine ⟨hfloor, ?_⟩
    rw [hfloor]
    linarith

private theorem expMeasure_nonnegative_ae (rate : ℝ) :
    ∀ᵐ x ∂expMeasure rate, 0 ≤ x := by
  have hneg : expMeasure rate (Iio 0) = 0 := by
    rw [expMeasure, ProbabilityTheory.gammaMeasure, withDensity_apply _ measurableSet_Iio]
    simpa [ProbabilityTheory.exponentialPDF, ProbabilityTheory.gammaPDF,
      ProbabilityTheory.gammaPDFReal, ProbabilityTheory.exponentialPDFReal] using
      ProbabilityTheory.lintegral_exponentialPDF_of_nonpos (x := 0) (r := rate) le_rfl
  rw [ae_iff]
  simpa [Set.Iio, not_le] using hneg

/-- Under the canonical exponential law, the probability of the floor/fraction
event is the real interval integral of the exponential density on `[n,n+u]`,
cast to `ENNReal`.
`law_Y` states the distribution assumption; nonnegativity is derived almost
everywhere from the exponential law. The integral can then be
evaluated by `exp_density_interval_integral` from
`ExponentialIntervalIntegral.lean`. -/
theorem exponential_floor_fraction_probability_eq_interval_integral
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : Ω → ℝ) (hY : Measurable Y)
    (rate : ℝ) (hrate : 0 < rate)
    (law_Y : Measure.map Y μ = expMeasure rate)
    (n : ℕ) (u : ℝ) (hu : 0 ≤ u) (hu_one : u < 1) :
    μ {ω | Nat.floor (Y ω) = n ∧ Y ω - (Nat.floor (Y ω) : ℝ) ≤ u} =
      ENNReal.ofReal (∫ x in (n : ℝ)..((n : ℝ) + u), rate * Real.exp (-rate * x)) := by
  have hY_nonnegative_ae : ∀ᵐ ω ∂μ, 0 ≤ Y ω := by
    rw [ae_iff]
    have hnegY : μ {ω | Y ω < 0} = 0 := by
      have hpre : {ω | Y ω < 0} = Y ⁻¹' Iio 0 := by
        ext ω
        simp [Set.mem_Iio]
      calc
        μ {ω | Y ω < 0} = μ (Y ⁻¹' Iio 0) := by rw [hpre]
        _ = (Measure.map Y μ) (Iio 0) := by
          rw [← Measure.map_apply hY measurableSet_Iio]
        _ = expMeasure rate (Iio 0) := by rw [law_Y]
        _ = 0 := by
          simpa [Set.Iio, not_le] using (ae_iff.mp (expMeasure_nonnegative_ae rate))
    simpa [not_le] using hnegY
  have h_event_measure :
      μ {ω | Nat.floor (Y ω) = n ∧ Y ω - (Nat.floor (Y ω) : ℝ) ≤ u} =
        μ (Y ⁻¹' Icc (n : ℝ) ((n : ℝ) + u)) := by
    apply measure_congr
    filter_upwards [hY_nonnegative_ae] with ω hω
    simpa [Set.mem_preimage] using
      floor_fraction_event_iff_interval (Y ω) u n hω hu hu_one
  calc
    μ {ω | Nat.floor (Y ω) = n ∧ Y ω - (Nat.floor (Y ω) : ℝ) ≤ u} =
        μ (Y ⁻¹' Icc (n : ℝ) ((n : ℝ) + u)) := h_event_measure
    _ =
        (Measure.map Y μ) (Icc (n : ℝ) ((n : ℝ) + u)) := by
          rw [Measure.map_apply hY measurableSet_Icc]
    _ = expMeasure rate (Icc (n : ℝ) ((n : ℝ) + u)) := by rw [law_Y]
    _ = ENNReal.ofReal (∫ x in (n : ℝ)..((n : ℝ) + u), rate * Real.exp (-rate * x)) := by
          apply expMeasure_Icc_eq_intervalIntegral rate _ _ _ (Nat.cast_nonneg _) (by linarith)
          exact hrate

/-- The same event probability after evaluating the interval integral with
the separate fundamental-theorem calculation from
`ExponentialIntervalIntegral.lean`. This still does not assert independence. -/
theorem exponential_floor_fraction_probability_formula
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : Ω → ℝ) (hY : Measurable Y)
    (rate : ℝ) (hrate : 0 < rate)
    (law_Y : Measure.map Y μ = expMeasure rate)
    (n : ℕ) (u : ℝ) (hu : 0 ≤ u) (hu_one : u < 1) :
    μ {ω | Nat.floor (Y ω) = n ∧ Y ω - (Nat.floor (Y ω) : ℝ) ≤ u} =
      ENNReal.ofReal (Real.exp (-rate * n) * (1 - Real.exp (-rate * u))) := by
  rw [exponential_floor_fraction_probability_eq_interval_integral
    μ Y hY rate hrate law_Y n u hu hu_one]
  rw [exp_density_interval_integral rate hrate n u hu hu_one]

end ProSto.Poisson
