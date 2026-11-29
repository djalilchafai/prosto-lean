import Mathlib

/-!
# Markov's inequality from its pointwise bound

Source: `ch-rappels.tex`, section “Inégalités de Markov, Cauchy–Schwarz,
Hölder, Jensen”, lines 109–114.

The source first proves pointwise that
`U(r) 1_{X ≥ r} ≤ U(X)`, then integrates and divides by `U(r)`. This file
follows those two steps. Nonnegative variables and values of `U` are represented
by `ℝ≥0` and expectations by `ℝ≥0∞`, so the inequality allows an infinite
expectation as in the course.
-/

open MeasureTheory

namespace ProSto.Basics

/-- Markov's inequality proved by integrating the pointwise indicator bound
from `ch-rappels.tex:109–114`.

The source's assumptions `X ≥ 0`, `U(X) ≥ 0`, monotonicity of `U`, `r > 0`
and `U(r) > 0` are represented by the nonnegative types and explicit
hypotheses below. -/
theorem markov_inequality_from_pointwise_bound
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → NNReal) (hX_measurable : Measurable X)
    (U : NNReal → NNReal) (hU_monotone : Monotone U)
    (r : NNReal) (_hr_positive : 0 < r) (hUr_positive : 0 < U r) :
    μ {ω : Ω | r ≤ X ω} ≤
      (∫⁻ ω, (U (X ω) : ENNReal) ∂μ) / (U r : ENNReal) := by
  let event : Set Ω := {ω | r ≤ X ω}
  have event_measurable : MeasurableSet event := by
    exact measurableSet_le measurable_const hX_measurable

  have pointwise_bound : ∀ ω,
      (U r : ENNReal) * event.indicator (fun _ => (1 : ENNReal)) ω ≤ U (X ω) := by
    intro ω
    by_cases hω : ω ∈ event
    · have hU_le : U r ≤ U (X ω) := hU_monotone hω
      simp [event, hω, ENNReal.coe_le_coe.mpr hU_le]
    · simp [event, hω]

  have integral_bound :
      (U r : ENNReal) * μ event ≤ ∫⁻ ω, (U (X ω) : ENNReal) ∂μ := by
    calc
      (U r : ENNReal) * μ event =
          ∫⁻ ω, (U r : ENNReal) * event.indicator (fun _ => (1 : ENNReal)) ω ∂μ := by
            rw [lintegral_const_mul _ (measurable_const.indicator event_measurable)]
            rw [lintegral_indicator event_measurable, setLIntegral_const]
            simp
      _ ≤ ∫⁻ ω, (U (X ω) : ENNReal) ∂μ :=
          lintegral_mono pointwise_bound

  apply (ENNReal.le_div_iff_mul_le
    (Or.inl (ENNReal.coe_ne_zero.mpr hUr_positive.ne'))
    (Or.inl ENNReal.coe_ne_top)).2
  simpa [mul_comm] using integral_bound

end ProSto.Basics
