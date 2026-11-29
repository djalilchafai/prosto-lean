import Mathlib

/-!
# Matrix form of the affine covariance identity

Source: `ch-gaussiennes.tex`, theorem `vgcov` (i), statement at line 167 and
proof at lines 203–204. `AffineParameters.lean` proves the operator identity
`Cov(A X)(u,v) = Cov(X)(Aᵀu,Aᵀv)`. This file writes that same identity in the
finite-coordinate notation of the course, where the transformed covariance
matrix is `A K Aᵀ`; no probabilistic argument is added here.
-/

namespace ProSto.Gaussian

/-- The bilinear form represented by a real square matrix. -/
def matrixCovarianceBilinear {n : Type*} [Fintype n]
    (K : Matrix n n ℝ) (u v : n → ℝ) : ℝ :=
  u ⬝ᵥ K.mulVec v

/-- Applying a linear map with matrix `A` on both sides of the covariance
bilinear form `K` gives the matrix `A K Aᵀ`, matching the source's `A K Aᵀ`
parameter in `vgcov` (i). -/
theorem affineCovarianceBilinear_eq_matrix_product
    {d n : Type*} [Fintype d] [Fintype n]
    (A : Matrix d n ℝ) (K : Matrix n n ℝ) (u v : d → ℝ) :
    matrixCovarianceBilinear (A * K * A.transpose) u v =
      matrixCovarianceBilinear K (A.transpose.mulVec u) (A.transpose.mulVec v) := by
  simp only [matrixCovarianceBilinear, ← Matrix.mulVec_mulVec]
  calc
    u ⬝ᵥ A.mulVec (K.mulVec (A.transpose.mulVec v)) =
        K.mulVec (A.transpose.mulVec v) ⬝ᵥ A.transpose.mulVec u :=
      Matrix.dotProduct_transpose_mulVec A.transpose u _
    _ = A.transpose.mulVec u ⬝ᵥ K.mulVec (A.transpose.mulVec v) :=
      dotProduct_comm _ _

end ProSto.Gaussian
