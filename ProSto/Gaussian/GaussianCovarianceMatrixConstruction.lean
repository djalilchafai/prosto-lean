import ProSto.Gaussian.VgcovSourceIndependence
import Mathlib.LinearAlgebra.SesquilinearForm.Star

/-! Construct the PSD covariance matrix from Gaussian linear tests, as in
ch-gaussiennes.tex:79–157. -/

open MeasureTheory ProbabilityTheory Matrix

namespace ProSto.Gaussian

noncomputable def gaussianCovarianceMatrix {n : Type*} [Fintype n] [DecidableEq n]
    (μ : Measure (EuclideanSpace ℝ n)) : Matrix n n ℝ :=
  LinearMap.toMatrix₂ (EuclideanSpace.basisFun n ℝ).toBasis
    (EuclideanSpace.basisFun n ℝ).toBasis (covarianceBilin μ).toBilinForm

theorem gaussianCovarianceMatrix_posSemidef
    {n : Type*} [Fintype n] [DecidableEq n] (μ : Measure (EuclideanSpace ℝ n)) :
    (gaussianCovarianceMatrix μ).PosSemidef := by
  exact (LinearMap.isPosSemidef_iff_posSemidef_toMatrix
    (EuclideanSpace.basisFun n ℝ).toBasis).mp
      ⟨⟨fun x y => covarianceBilin_comm x y⟩, ⟨fun x => covarianceBilin_self_nonneg x⟩⟩

theorem gaussianCovarianceMatrix_bilinear
    {n : Type*} [Fintype n] [DecidableEq n] (μ : Measure (EuclideanSpace ℝ n))
    (x y : EuclideanSpace ℝ n) :
    covarianceBilin μ x y = x.ofLp ⬝ᵥ (gaussianCovarianceMatrix μ) *ᵥ y.ofLp := by
  have h := apply_eq_dotProduct_toMatrix₂_mulVec
    (EuclideanSpace.basisFun n ℝ).toBasis (EuclideanSpace.basisFun n ℝ).toBasis
    (covarianceBilin μ).toBilinForm x y
  have hr (v : EuclideanSpace ℝ n) :
      ((EuclideanSpace.basisFun n ℝ).toBasis.repr v : n → ℝ) = v.ofLp := by
    funext i
    simp only [OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
  simpa only [gaussianCovarianceMatrix, Function.comp_def, RingHom.id_apply, hr, ContinuousLinearMap.toBilinForm_apply] using h

theorem gaussianCovarianceMatrix_entry
    {n : Type*} [Fintype n] [DecidableEq n] (μ : Measure (EuclideanSpace ℝ n))
    [IsGaussian μ] (i j : n) :
    gaussianCovarianceMatrix μ i j = covariance (fun x => x i) (fun x => x j) μ := by
  rw [gaussianCovarianceMatrix, LinearMap.toMatrix₂_apply]
  change covarianceBilin μ (EuclideanSpace.basisFun n ℝ i) (EuclideanSpace.basisFun n ℝ j) = _
  rw [covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id]
  congr 1 <;> funext x <;> simp [PiLp.inner_apply]

end ProSto.Gaussian
