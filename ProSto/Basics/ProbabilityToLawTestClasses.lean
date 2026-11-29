import ProSto.Basics.ProbabilityToLaw
import ProSto.Basics.CompactSupportBounded
import ProSto.Basics.CompactSupportUniformContinuity
import ProSto.Basics.PeriodicBounded
import ProSto.Basics.PeriodicUniformContinuity

/-!
# Applications to the course's test-function classes

Source: `ch-rappels.tex`, proof of convergence in probability implying
convergence in law, lines 328–345. These wrappers supply the boundedness and
uniform-continuity facts for the two classes named in the text: continuous
compactly supported tests and continuous periodic tests with positive period.
The expectation convergence is still proved through the explicit near/far
split in `ProbabilityToLawExpectationSplit`; no Portmanteau criterion is used.
-/

open MeasureTheory
open Filter
open Topology

namespace ProSto.Basics

/-- Convergence in probability implies convergence of expectations against any
continuous compactly supported real test function, by filling the explicit
boundedness and Heine-modulus hypotheses of `ProbabilityToLaw`. -/
theorem probability_implies_compactSupport_test_expectation_tendsto
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Xn : ℕ → Ω → ℝ) (X : Ω → ℝ)
    (hXn : ∀ n, Measurable (Xn n)) (hX : Measurable X)
    (hProb : ∀ δ > 0,
      Tendsto (fun n => μ.real {ω | δ ≤ |Xn n ω - X ω|}) atTop (𝓝 0))
    (f : ℝ → ℝ) (hf : Continuous f) (hSupport : HasCompactSupport f) :
    Tendsto
      (fun n => |(∫ ω, f (Xn n ω) ∂μ) - ∫ ω, f (X ω) ∂μ|)
      atTop (𝓝 0) := by
  obtain ⟨B, _hB, hBound⟩ := continuous_compactSupport_abs_bounded f hf hSupport
  apply probability_implies_test_expectation_tendsto μ Xn X hXn hX
    f hf B hBound
  · intro η hη
    exact continuous_compactSupport_uniform_modulus f hf hSupport η hη
  · exact hProb

/-- Convergence in probability implies convergence of expectations against any
continuous real test function with a positive period, by filling the explicit
boundedness and compact-period Heine-modulus hypotheses of `ProbabilityToLaw`.
-/
theorem probability_implies_periodic_test_expectation_tendsto
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Xn : ℕ → Ω → ℝ) (X : Ω → ℝ)
    (hXn : ∀ n, Measurable (Xn n)) (hX : Measurable X)
    (hProb : ∀ δ > 0,
      Tendsto (fun n => μ.real {ω | δ ≤ |Xn n ω - X ω|}) atTop (𝓝 0))
    (f : ℝ → ℝ) (hf : Continuous f) (c : ℝ) (hc : 0 < c)
    (hperiod : Function.Periodic f c) :
    Tendsto
      (fun n => |(∫ ω, f (Xn n ω) ∂μ) - ∫ ω, f (X ω) ∂μ|)
      atTop (𝓝 0) := by
  obtain ⟨B, _hB, hBound⟩ := continuous_periodic_abs_bounded f c hc hperiod hf
  apply probability_implies_test_expectation_tendsto μ Xn X hXn hX
    f hf B hBound
  · intro η hη
    exact periodic_continuous_uniform_modulus f c hc hperiod hf η hη
  · exact hProb

end ProSto.Basics
