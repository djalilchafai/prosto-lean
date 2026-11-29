import Mathlib

/-!
# Determinant factor in the Gaussian density Jacobian

Source: `ch-gaussiennes.tex`, proof of Theorem `gaudens`, nonsingular case,
lines 241–247. The change-of-variables step uses
`det(A) = sqrt(det(K))` when `K = A Aᵀ` and `A` is the positive-semidefinite
square root of `K`. This module isolates just the determinant identity: it
assumes `det(A) ≥ 0`, as follows from positive semidefiniteness in the source,
and derives the square-root formula. It does not formalize the affine
change-of-variables theorem or the Gaussian density itself.
-/

namespace ProSto.Gaussian

/-- If `K = A Aᵀ` and `det A` is nonnegative, then the Jacobian determinant
in the source's Gaussian density calculation is `sqrt(det K)`. -/
theorem det_eq_sqrt_det_mul_transpose
    {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hdet : 0 ≤ Matrix.det A) :
    Matrix.det A = Real.sqrt (Matrix.det (A * A.transpose)) := by
  have hdet_mul : Matrix.det (A * A.transpose) = (Matrix.det A) ^ 2 := by
    rw [Matrix.det_mul, Matrix.det_transpose]
    ring
  rw [hdet_mul, Real.sqrt_sq_eq_abs, abs_of_nonneg hdet]

end ProSto.Gaussian
