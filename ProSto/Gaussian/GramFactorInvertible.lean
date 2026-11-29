import Mathlib

/-!
# Invertibility of a Gram factor

Source: `ch-gaussiennes.tex`, proof following the Gaussian density statement,
lines 241–247. The text uses `K = A Aᵀ` and the invertibility of `K` to infer
that `A` is invertible. This module formalizes precisely that determinant
implication for real square matrices indexed by `Fin n`. It does not formalize
the PSD assumption on `A`, the change of variables, or the subsequent Jacobian
calculation; none of those is needed for this implication.
-/

namespace ProSto.Gaussian

/-- If a finite real Gram matrix `K = A Aᵀ` is invertible, then its factor `A`
is invertible. The proof follows the determinant argument in
`ch-gaussiennes.tex:241–247`. -/
theorem isUnit_of_gram_eq_and_isUnit
    {n : ℕ} (A K : Matrix (Fin n) (Fin n) ℝ)
    (hK : K = A * A.transpose) (hK_unit : IsUnit K) : IsUnit A := by
  have hdetK : IsUnit K.det := (Matrix.isUnit_iff_isUnit_det K).mp hK_unit
  rw [hK, Matrix.det_mul, Matrix.det_transpose] at hdetK
  have hdetA : IsUnit A.det := (IsUnit.mul_iff.mp hdetK).1
  exact (Matrix.isUnit_iff_isUnit_det A).mpr hdetA

end ProSto.Gaussian
