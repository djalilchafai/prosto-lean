import ProSto.Gaussian.VgcovFiniteDimensionalParameters
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Canonical matrix law of an affine Gaussian image

Source: `ch-gaussiennes.tex:165–167,203–204`, theorem `vgcov` (i).
The affine Gaussian image and its already derived mean/covariance parameters
are identified with the canonical multivariate Gaussian measure. The source
covariance is explicitly positive semidefinite, so singular covariances are
included without assigning parameters to an invalid covariance matrix.
-/

open MeasureTheory ProbabilityTheory

namespace ProSto.Gaussian

/-- The literal finite-dimensional affine-law formula from `vgcov` (i),
including singular covariance and rectangular affine maps. -/
theorem vgcov_affine_canonical_law
    {Ω n d : Type*} [MeasurableSpace Ω] [Fintype n] [Fintype d] [DecidableEq n] [DecidableEq d]
    {P : Measure Ω} (Z : Ω → EuclideanSpace ℝ n)
    (m : n → ℝ) (Γ : Matrix n n ℝ) (hΓ : Γ.PosSemidef)
    (hLaw : HasLaw Z (multivariateGaussian (WithLp.toLp 2 m) Γ) P)
    (A : Matrix d n ℝ) (b : EuclideanSpace ℝ d) :
    P.map (fun ω => b + matrixEuclideanMap A (Z ω)) =
      multivariateGaussian (b + matrixEuclideanMap A (WithLp.toLp 2 m))
        (A * Γ * A.transpose) := by
  classical
  have hZ : HasGaussianLaw Z P := hLaw.hasGaussianLaw
  have hMean : (∫ z, z ∂P.map Z) = WithLp.toLp 2 m := by
    rw [hLaw.map_eq]
    exact integral_id_multivariateGaussian
  have hCov (u v : EuclideanSpace ℝ n) :
      covarianceBilin (P.map Z) u v = matrixCovarianceBilinear Γ u.ofLp v.ofLp := by
    rw [hLaw.map_eq, covarianceBilin_multivariateGaussian hΓ]
    rfl
  have hParameters := vgcov_affine_finite_parameters hZ m Γ hMean hCov A b
  have hTargetCov : (A * Γ * A.transpose).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hΓ.mul_mul_conjTranspose_same A
  have hMeans :
      (∫ z, z ∂P.map (fun ω => b + matrixEuclideanMap A (Z ω))) =
      ∫ z, z ∂multivariateGaussian
        (b + matrixEuclideanMap A (WithLp.toLp 2 m)) (A * Γ * A.transpose) := by
    rw [hParameters.2.1, integral_id_multivariateGaussian]
    rfl
  have hCovs :
      covarianceBilin (P.map (fun ω => b + matrixEuclideanMap A (Z ω))) =
      covarianceBilin (multivariateGaussian
        (b + matrixEuclideanMap A (WithLp.toLp 2 m)) (A * Γ * A.transpose)) := by
    ext u v
    rw [hParameters.2.2 u v, covarianceBilin_multivariateGaussian hTargetCov]
    rfl
  exact hParameters.1.isGaussian_map.ext hMeans hCovs

end ProSto.Gaussian
