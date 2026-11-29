import ProSto.Gaussian.GaussianDensityJacobian
import Mathlib.Analysis.Matrix.PosDef

/-!
# Jacobian determinant for a positive-semidefinite Gaussian square root

Source: `ch-gaussiennes.tex`, proof of Theorem `gaudens`, nonsingular case,
lines 241–247. There the covariance matrix is written `K = A Aᵀ` with `A`
positive semidefinite, and the change-of-variables formula uses
`det(A) = sqrt(det(K))`. This file supplies the sign condition needed by the
determinant identity in `GaussianDensityJacobian.lean`: positive
semidefiniteness gives `det(A) ≥ 0` by the spectral determinant formula. The
module covers this Jacobian factor only; invertibility, the change of
variables, and the Gaussian density remain outside its scope.
-/

namespace ProSto.Gaussian

/-- For the positive-semidefinite square root used in `gaudens`, the
determinant factor is exactly the positive square root of `det(A Aᵀ)`. -/
theorem psd_det_eq_sqrt_det_mul_transpose
    {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.PosSemidef) :
    Matrix.det A = Real.sqrt (Matrix.det (A * A.transpose)) := by
  exact det_eq_sqrt_det_mul_transpose A hA.det_nonneg

end ProSto.Gaussian
