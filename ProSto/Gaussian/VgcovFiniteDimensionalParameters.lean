import ProSto.Gaussian.VgcovAssembly
import ProSto.Gaussian.AffineCovarianceMatrix

/-!
# Finite-dimensional parameters in the affine Gaussian theorem

Source: `ch-gaussiennes.tex`, `vgcov` (i), statement lines 165–167 and
the functional-testing proof lines 203–204. Gaussianity is obtained by the
already formalized proof that tests every continuous linear functional.
Mean and covariance are then read from the affine parameter identities and
the matrix identity `A K Aᵀ`.

Mathlib's `HasGaussianLaw` contains Gaussianity of the law, but does not store
its mean and covariance parameters. Accordingly, this theorem takes those
parameter identities explicitly as hypotheses; packaging them as a canonical
`𝓝(m,K)` law remains outside this module.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ProSto.Gaussian

/-- The continuous linear map represented by a rectangular matrix on
Euclidean coordinate spaces. -/
noncomputable def matrixEuclideanMap {d n : Type*} [Fintype d] [Fintype n]
    (A : Matrix d n ℝ) : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ d := by
  let eIn : EuclideanSpace ℝ n ≃ₗ[ℝ] (n → ℝ) := WithLp.linearEquiv 2 ℝ (n → ℝ)
  let eOut : (d → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ d :=
    (WithLp.linearEquiv 2 ℝ (d → ℝ)).symm
  exact (eOut.toLinearMap.comp (A.mulVecLin.comp eIn.toLinearMap)).toContinuousLinearMap

@[simp] theorem matrixEuclideanMap_apply_ofLp {d n : Type*} [Fintype d] [Fintype n]
    (A : Matrix d n ℝ) (x : EuclideanSpace ℝ n) :
    (matrixEuclideanMap A x).ofLp = A.mulVec x.ofLp := by
  simp [matrixEuclideanMap, WithLp.linearEquiv_apply]

theorem matrixEuclideanMap_adjoint_apply {d n : Type*} [Fintype d] [Fintype n]
    (A : Matrix d n ℝ) (u : EuclideanSpace ℝ d) :
    (matrixEuclideanMap A).adjoint u = WithLp.toLp 2 (A.transpose.mulVec u.ofLp) := by
  apply ext_inner_left ℝ
  intro x
  rw [ContinuousLinearMap.adjoint_inner_right]
  simp only [matrixEuclideanMap_apply_ofLp, PiLp.inner_apply, RCLike.inner_apply]
  change u.ofLp ⬝ᵥ A.mulVec x.ofLp =
    A.transpose.mulVec u.ofLp ⬝ᵥ x.ofLp
  rw [dotProduct_comm (A.transpose.mulVec u.ofLp) x.ofLp]
  exact (Matrix.dotProduct_transpose_mulVec A x.ofLp u.ofLp).symm

/-- The explicit finite-coordinate content of `vgcov` (i). The assumptions
state that the original vector has mean `m` and covariance matrix `K`; the
conclusion gives its affine image's Gaussianity, mean, and covariance matrix.
The proof delegates Gaussianity to the source's all-linear-tests argument,
then applies the parameter identities and the rectangular matrix calculation.
-/
theorem vgcov_affine_finite_parameters
    {Ω : Type*} [MeasurableSpace Ω] {d n : Type*} [Fintype d] [Fintype n]
    {P : Measure Ω} {X : Ω → EuclideanSpace ℝ n}
    (hX : HasGaussianLaw X P) (m : n → ℝ) (K : Matrix n n ℝ)
    (hMean : (∫ x, x ∂(P.map X)) = WithLp.toLp 2 m)
    (hCov : ∀ u v : EuclideanSpace ℝ n,
      covarianceBilin (P.map X) u v =
        matrixCovarianceBilinear K u.ofLp v.ofLp)
    (A : Matrix d n ℝ) (b : EuclideanSpace ℝ d) :
    HasGaussianLaw (fun ω => b + matrixEuclideanMap A (X ω)) P ∧
      (∫ y, y ∂(P.map (fun ω => b + matrixEuclideanMap A (X ω)))) =
        b + WithLp.toLp 2 (A.mulVec m) ∧
      (∀ u v : EuclideanSpace ℝ d,
        covarianceBilin (P.map (fun ω => b + matrixEuclideanMap A (X ω))) u v =
          matrixCovarianceBilinear (A * K * A.transpose) u.ofLp v.ofLp) := by
  let Aclm := matrixEuclideanMap A
  refine ⟨vgcov_affine_parameters hX Aclm b |>.1, ?_, ?_⟩
  · have hMeanAffine := (vgcov_affine_parameters hX Aclm b).2.1
    rw [hMeanAffine, hMean]
    change b + matrixEuclideanMap A (WithLp.toLp 2 m) =
      b + WithLp.toLp 2 (A.mulVec m)
    congr 1
  · intro u v
    have hCovAffine := (vgcov_affine_parameters hX Aclm b).2.2 u v
    rw [hCovAffine, hCov (Aclm.adjoint u) (Aclm.adjoint v)]
    rw [matrixEuclideanMap_adjoint_apply, matrixEuclideanMap_adjoint_apply]
    exact (affineCovarianceBilinear_eq_matrix_product A K u.ofLp v.ofLp).symm

end ProSto.Gaussian
