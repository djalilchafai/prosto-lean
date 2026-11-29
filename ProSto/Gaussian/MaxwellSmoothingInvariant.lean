import ProSto.Gaussian.MaxwellSmoothingConvolutionKernel
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.MeasureTheory.Group.Convolution

/-!
# Rotational invariance of Gaussian smoothing

Source: `ch-gaussiennes.tex:435–440`. Convolution preserves invariance under
linear isometries: if both the input law and the smoothing noise are invariant,
then their convolution is invariant as well. The standard Gaussian noise
invariance is supplied by Mathlib's isometry-invariance theorem.
-/

open MeasureTheory ProbabilityTheory

namespace ProSto.Gaussian

/-- Convolution inherits invariance under a continuous linear map from both
of its factors. -/
theorem conv_map_eq_self_of_map_eq_self
    {E : Type*} [NormedAddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [MeasurableSpace E] [MeasurableAdd₂ E] [OpensMeasurableSpace E]
    [BorelSpace E]
    (μ ν : Measure E) [SFinite μ] [SFinite ν]
    (L : E →L[ℝ] E)
    (hμ : μ.map L = μ) (hν : ν.map L = ν) :
    (μ.conv ν).map L = μ.conv ν := by
  rw [Measure.map_conv_continuousLinearMap L, hμ, hν]

/-- Standard Gaussian noise is invariant under every linear isometry, so
smoothing a rotation-invariant input by it preserves that invariance. -/
theorem stdGaussian_conv_invariant_of_isometry
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [MeasurableAdd₂ E] [OpensMeasurableSpace E]
    (μ : Measure E) [SFinite μ]
    (U : E ≃ₗᵢ[ℝ] E) (hμ : μ.map U.toContinuousLinearMap = μ) :
    (μ.conv (stdGaussian E)).map U.toContinuousLinearMap =
      μ.conv (stdGaussian E) := by
  apply conv_map_eq_self_of_map_eq_self
  · exact hμ
  · exact stdGaussian_map U

end ProSto.Gaussian
