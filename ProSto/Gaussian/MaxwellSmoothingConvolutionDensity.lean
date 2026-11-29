import ProSto.Gaussian.MaxwellIsotropicGaussianDensity
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Absolute continuity of Maxwell's Gaussian regularization

Source: `ch-gaussiennes.tex:435–440`. The regularized law is the convolution
of the original law with a nondegenerate Gaussian. This module proves the
first density-level consequence: that convolution is absolutely continuous
with respect to Lebesgue measure, hence has a Radon–Nikodym density. It does
not yet identify the convolution kernel formula or prove smoothness,
strict-positivity, radiality, or product inheritance.
-/

open MeasureTheory ProbabilityTheory
open scoped MeasureTheory ENNReal

namespace ProSto.Gaussian

/-- The standard Gaussian on finite-dimensional Euclidean space is absolutely
continuous with respect to volume. The proof passes through the explicit
coordinate product density and the volume-preserving `PiLp` equivalence. -/
theorem stdGaussian_absolutelyContinuous_volume
    (n : ℕ) :
    stdGaussian (EuclideanSpace ℝ (Fin n)) ≪ volume := by
  let ν : (i : Fin n) → Measure ℝ := fun _ => gaussianReal (0 : ℝ) 1
  have hPiDensity := gaussianReal_product_has_density n (1 : NNReal) (by norm_num)
  change Measure.pi ν = volume.withDensity _ at hPiDensity
  have hPiAC : Measure.pi ν ≪ Measure.pi (fun _ : Fin n => volume) := by
    rw [hPiDensity]
    exact withDensity_absolutelyContinuous _ _
  have hMapAC := hPiAC.map (by fun_prop : Measurable (WithLp.toLp 2))
  have hPiVolume :
      (Measure.pi (fun _ : Fin n => volume)).map (WithLp.toLp 2) = volume :=
    (PiLp.volume_preserving_toLp (ι := Fin n)).map_eq
  rw [← hPiVolume, ← map_pi_eq_stdGaussian]
  exact hMapAC

/-- Convolution with standard Gaussian noise has a density with respect to
Lebesgue measure. This is the abstract existence part of the source's
regularization step; the density is represented by the Radon–Nikodym
derivative. -/
theorem maxwell_standard_gaussian_convolution_has_density
    (n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin n))) [IsFiniteMeasure μ] :
    ∃ f : (EuclideanSpace ℝ (Fin n) → ℝ≥0∞),
      Measure.conv μ (stdGaussian (EuclideanSpace ℝ (Fin n))) = volume.withDensity f := by
  let ν := stdGaussian (EuclideanSpace ℝ (Fin n))
  have hAC : Measure.conv μ ν ≪ volume :=
    Measure.conv_absolutelyContinuous (stdGaussian_absolutelyContinuous_volume n)
  exact ⟨(Measure.conv μ ν).rnDeriv volume,
    (Measure.withDensity_rnDeriv_eq _ _ hAC).symm⟩

end ProSto.Gaussian
