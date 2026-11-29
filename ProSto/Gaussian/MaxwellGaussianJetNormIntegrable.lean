import ProSto.Gaussian.MaxwellGaussianIteratedJetBound
import ProSto.Gaussian.MaxwellGaussianPolynomialEnvelopeIntegrable

/-!
# Integrability of an iterated Gaussian jet from its quadratic bound

Source: `ch-gaussiennes.tex:431–433`. Combining the composition estimate with
the finite-measure polynomial envelope derives integrability of every fixed
iterated derivative norm. The only Gaussian-specific analytic input left here
is the pointwise growth estimate for derivatives of the exponent.
-/

open MeasureTheory
open Real

namespace ProSto.Gaussian

/-- If `q` is the Gaussian exponent and its iterated derivatives have the
quadratic growth bound, then the norm of each fixed iterated derivative of
`exp ∘ q` is integrable against a finite measure after a measurable shift. -/
theorem maxwell_shifted_exp_quadratic_jet_norm_integrable
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {μ : Measure α} [IsFiniteMeasure μ]
    (h : α → E) (hh : Measurable h) (x : E)
    (q : E → ℝ) (hq : ContDiff ℝ ⊤ q) (n : ℕ)
    (hqValue : ∀ z, q z = -(‖z‖ ^ 2) / 2)
    (hqBound : ∀ z i, 1 ≤ i → i ≤ n →
      ‖iteratedFDeriv ℝ i q z‖ ≤ (1 + ‖z‖) ^ i) :
    Integrable (fun a => ‖iteratedFDeriv ℝ n (Real.exp ∘ q) (x - h a)‖) μ := by
  have hEnvelope := maxwell_shifted_polynomial_envelope_integrable
    (μ := μ) h hh x n
  have hEnvelopeScaled := hEnvelope.const_mul (n.factorial : ℝ)
  have hcont : ContDiff ℝ ⊤ (Real.exp ∘ q) :=
    (contDiff_exp : ContDiff ℝ ⊤ Real.exp).comp hq
  have hmeas : AEStronglyMeasurable
      (fun a => ‖iteratedFDeriv ℝ n (Real.exp ∘ q) (x - h a)‖) μ := by
    have hJetCont : Continuous (fun z : E =>
        ‖iteratedFDeriv ℝ n (Real.exp ∘ q) z‖) :=
      (hcont.continuous_iteratedFDeriv (by simp)).norm
    have hSubMeas : Measurable (fun z : E => x - z) := by fun_prop
    have hShiftMeas : Measurable (fun a => x - h a) := hSubMeas.comp hh
    exact (hJetCont.measurable.comp hShiftMeas).aestronglyMeasurable
  apply hEnvelopeScaled.mono' hmeas
  filter_upwards [] with a
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  have hjet := maxwell_exp_quadratic_iteratedFDeriv_bound q hq n (x - h a)
    (fun i hi1 hiN => hqBound (x - h a) i hi1 hiN)
  calc
    ‖iteratedFDeriv ℝ n (Real.exp ∘ q) (x - h a)‖ ≤
        (n.factorial : ℝ) * Real.exp (q (x - h a)) *
          (1 + ‖x - h a‖) ^ n := hjet
    _ = (n.factorial : ℝ) *
        ((1 + ‖x - h a‖) ^ n * Real.exp (-‖x - h a‖ ^ 2 / 2)) := by
      rw [hqValue]
      ring

end ProSto.Gaussian
