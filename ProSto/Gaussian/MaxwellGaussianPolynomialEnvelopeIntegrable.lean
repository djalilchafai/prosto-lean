import ProSto.Gaussian.MaxwellGaussianPolynomialMajorant

/-!
# Integrability of polynomial-growth Gaussian envelopes

Source: `ch-gaussiennes.tex:431–433`. This module turns the scalar envelope
`(1 + r)^n exp(-r²/2)` into an integrable spatial majorant after a measurable
translation, for every finite input measure. The derivative formula that
produces this envelope is a separate step.
-/

open MeasureTheory

namespace ProSto.Gaussian

/-- The polynomial-growth Gaussian envelope is integrable after any measurable
finite-dimensional shift against a finite measure. -/
theorem maxwell_shifted_polynomial_envelope_integrable
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {μ : Measure α} [IsFiniteMeasure μ]
    (h : α → E) (hh : Measurable h) (x : E) (n : ℕ) :
    Integrable
      (fun a => (1 + ‖x - h a‖) ^ n * Real.exp (-‖x - h a‖ ^ 2 / 2)) μ := by
  obtain ⟨C, hC⟩ := maxwell_one_add_polynomial_gaussian_bounded n
  have hCpos : 0 ≤ C := by
    have hC1 := hC 1 (by norm_num)
    have h1 : Real.exp (-(1 : ℝ) ^ 2 / 2) ≤ C := by
      calc
        Real.exp (-(1 : ℝ) ^ 2 / 2) ≤ (2 : ℝ) ^ n * Real.exp (-(1 : ℝ) ^ 2 / 2) :=
          by
            simpa using mul_le_mul_of_nonneg_right
              (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) (Real.exp_pos _).le
        _ ≤ C := by simpa only [one_add_one_eq_two] using hC1
    exact le_trans (le_of_lt (Real.exp_pos _)) h1
  have hmeas : AEStronglyMeasurable
      (fun a => (1 + ‖x - h a‖) ^ n * Real.exp (-‖x - h a‖ ^ 2 / 2)) μ := by
    have hm : Measurable
        (fun z : E => (1 + ‖x - z‖) ^ n * Real.exp (-‖x - z‖ ^ 2 / 2)) :=
      (by fun_prop : Continuous
        (fun z : E => (1 + ‖x - z‖) ^ n * Real.exp (-‖x - z‖ ^ 2 / 2))).measurable
    exact (hm.comp hh).aestronglyMeasurable
  apply (integrable_const C).mono' hmeas
  filter_upwards [] with a
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact hC ‖x - h a‖ (norm_nonneg _)

end ProSto.Gaussian
