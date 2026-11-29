import ProSto.Gaussian.AffineParameters
import ProSto.Gaussian.AffineStability
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Translation and dilation in Cochran's proof

Source: `ch-gaussiennes.tex:329–332`. A multivariate Gaussian with mean `m`
and isotropic covariance `σ² I` becomes the standard Gaussian after the
source's translation and dilation `x ↦ σ⁻¹ • (x-m)`. This proves the
measure-level reduction directly from Mathlib's `multivariateGaussian` law,
using equality of Gaussian measures from their means and covariance forms.
-/

open MeasureTheory ProbabilityTheory
open scoped MatrixOrder

namespace ProSto.Gaussian

/-- The source's translation/dilation sends `N(m, σ² I)` to the standard
Gaussian. The covariance matrix is written as `σ² • 1`; the hypothesis
`σ>0` is exactly the theorem's nondegenerate scale assumption. -/
theorem multivariateGaussian_isotropic_standardize
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) (σ : ℝ) (hσ : 0 < σ) :
    (multivariateGaussian m (σ ^ 2 • (1 : Matrix ι ι ℝ))).map
      (fun x => σ⁻¹ • (x - m)) = stdGaussian (EuclideanSpace ℝ ι) := by
  let E := EuclideanSpace ℝ ι
  let S : Matrix ι ι ℝ := σ ^ 2 • (1 : Matrix ι ι ℝ)
  let μ : Measure E := multivariateGaussian m S
  let c : ℝ := σ⁻¹
  let A : E →L[ℝ] E := c • (1 : E →L[ℝ] E)
  let b : E := -(c • m)
  let f : E → E := fun x => c • (x - m)
  let g : E → E := fun x => b + A x
  have hS : S.PosSemidef := by
    rw [show S = Matrix.diagonal (fun _ : ι => σ ^ 2) by
      ext i j
      by_cases hij : i = j
      · subst j
        simp [S]
      · simp [S, hij]]
    apply Matrix.PosSemidef.diagonal
    intro i
    positivity
  have hAffine : f = g := by
    funext x
    simp [f, g, b, A, c, sub_eq_add_neg, add_comm]
  have hMeanμ : ∫ x, x ∂μ = m := by
    change ∫ x, x ∂multivariateGaussian m S = m
    exact integral_id_multivariateGaussian
  have hMean : ∫ y, y ∂μ.map f = 0 := by
    rw [hAffine, mean_affine_map A b, hMeanμ]
    simp [A, b, c]
  have hCovμ (u v : E) :
      covarianceBilin μ u v = σ ^ 2 * inner ℝ u v := by
    rw [show μ = multivariateGaussian m S by rfl,
      covarianceBilin_multivariateGaussian hS]
    rw [show S = σ ^ 2 • (1 : Matrix ι ι ℝ) by rfl,
      Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul]
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct_comm, mul_comm]
  have hCov : covarianceBilin (μ.map f) = covarianceBilin (stdGaussian E) := by
    rw [covarianceBilin_stdGaussian]
    rw [← ContinuousLinearMap.toBilinForm_inj]
    refine LinearMap.BilinForm.ext_basis (EuclideanSpace.basisFun ι ℝ).toBasis
      fun i j ↦ ?_
    let u : E := EuclideanSpace.basisFun ι ℝ i
    let v : E := EuclideanSpace.basisFun ι ℝ j
    calc
      covarianceBilin (μ.map f) u v = covarianceBilin (μ.map g) u v := by
        rw [hAffine]
      _ = covarianceBilin μ (A.adjoint u) (A.adjoint v) :=
        covariance_affine_map A b u v
      _ = σ ^ 2 * inner ℝ (A.adjoint u) (A.adjoint v) := hCovμ _ _
      _ = innerSL ℝ u v := by
        simp [A, c, ContinuousLinearMap.adjoint_one, innerSL_apply_apply,
          inner_smul_left, inner_smul_right, mul_left_comm]
        field_simp
  have hGaussian : IsGaussian (μ.map f) := by
    rw [hAffine]
    exact (affine_image_hasGaussianLaw IsGaussian.hasGaussianLaw_id A b).isGaussian_map
  have hMeanEq : (μ.map f)[id] = (stdGaussian E)[id] := by
    simpa using hMean
  have hCovEq : covarianceBilin (μ.map f) =
      covarianceBilin (stdGaussian E) := hCov
  have hResult := hGaussian.ext hMeanEq hCovEq
  simpa [μ, S, f, c] using hResult

end ProSto.Gaussian
