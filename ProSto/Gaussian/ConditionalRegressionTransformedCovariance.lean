import ProSto.Gaussian.ConditionalRegressionOrthogonality
import ProSto.Gaussian.ConditionalRegressionCovariance
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Cross-covariance block after Gaussian regression

Source: `ch-gaussiennes.tex`, proof of `vecteursgaussiens-loi-cond`,
lines 754–759. The regression transform sends `(X,Y)` to
`(Y - Cᵀ K⁻¹ X, X)`. This module computes the upper-right block of the
transformed covariance matrix and connects it to the already formalized
identity `Cᵀ - CᵀK⁻¹K = 0`.
-/

open Matrix

namespace ProSto.Gaussian

/-- The block covariance cross term between the regression residual and `X`
vanishes after applying the regression transform to the source covariance
`[[K,C],[Cᵀ,L]]`. -/
theorem regressionTransformedCovariance_crossBlock_zero
    {p q : Type*} [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
    (K : Matrix p p ℝ) (C : Matrix p q ℝ) (L : Matrix q q ℝ)
    (Kinv : Matrix p p ℝ)
    (hInv : Kinv * K = (1 : Matrix p p ℝ)) :
    let B : Matrix q p ℝ := C.transpose * Kinv
    let Γ : Matrix (p ⊕ q) (p ⊕ q) ℝ := Matrix.fromBlocks K C C.transpose L
    let T : Matrix (q ⊕ p) (p ⊕ q) ℝ :=
      Matrix.fromBlocks (-B) (1 : Matrix q q ℝ) (1 : Matrix p p ℝ) 0
    (T * Γ * T.transpose).toBlocks₁₂ = 0 := by
  dsimp
  have hCross := regressionResidual_crossCovariance_zero K C Kinv hInv
  simp only [Matrix.fromBlocks_transpose]
  rw [Matrix.fromBlocks_multiply]
  rw [Matrix.fromBlocks_multiply]
  simp only [Matrix.toBlocks_fromBlocks₁₂]
  simpa [Matrix.mul_assoc, sub_eq_add_neg, add_comm] using hCross

/-- The residual block of the transformed covariance is the Schur complement
`L - CᵀK⁻¹C`. The proof uses the source's full covariance expansion; the
cross-block vanishing needed for independence is the companion theorem above. -/
theorem regressionTransformedCovariance_residualBlock
    {p q : Type*} [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
    (K : Matrix p p ℝ) (C : Matrix p q ℝ) (L : Matrix q q ℝ)
    (Kinv : Matrix p p ℝ)
    (hInv : Kinv * K = (1 : Matrix p p ℝ))
    (hInvSymm : Kinv.transpose = Kinv) :
    let B : Matrix q p ℝ := C.transpose * Kinv
    let Γ : Matrix (p ⊕ q) (p ⊕ q) ℝ := Matrix.fromBlocks K C C.transpose L
    let T : Matrix (q ⊕ p) (p ⊕ q) ℝ :=
      Matrix.fromBlocks (-B) (1 : Matrix q q ℝ) (1 : Matrix p p ℝ) 0
    (T * Γ * T.transpose).toBlocks₁₁ = L - C.transpose * Kinv * C := by
  dsimp
  let B : Matrix q p ℝ := C.transpose * Kinv
  let Γ : Matrix (p ⊕ q) (p ⊕ q) ℝ := Matrix.fromBlocks K C C.transpose L
  let T : Matrix (q ⊕ p) (p ⊕ q) ℝ :=
    Matrix.fromBlocks (-B) (1 : Matrix q q ℝ) (1 : Matrix p p ℝ) 0
  have hFirst :
      T * Γ = Matrix.fromBlocks (C.transpose - B * K) (L - B * C) K C := by
    simp [T, Γ, Matrix.fromBlocks_multiply, sub_eq_add_neg, add_comm]
  have hBlocks :
      T * Γ * T.transpose =
        Matrix.fromBlocks
          ((L - B * C) - (C.transpose - B * K) * B.transpose)
          (C.transpose - B * K) (C - K * B.transpose) K := by
    rw [hFirst, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
    simp [sub_eq_add_neg, add_assoc, add_comm]
  rw [hBlocks, Matrix.toBlocks_fromBlocks₁₁]
  have hSource := regressionResidualCovariance K C L Kinv hInv hInvSymm
  change (L - B * C) - (C.transpose - B * K) * B.transpose =
    L - C.transpose * Kinv * C
  calc
    (L - B * C) - (C.transpose - B * K) * B.transpose =
        L + C.transpose * Kinv * K * (C.transpose * Kinv).transpose
          - C.transpose * Kinv * C - C.transpose * Kinv * C := by
      have hAdd :
          (L - B * C) - (C.transpose - B * K) * B.transpose =
            L + B * K * B.transpose - B * C - C.transpose * B.transpose := by
        rw [Matrix.sub_mul]
        abel
      rw [hAdd]
      simp [B, Matrix.mul_assoc, Matrix.transpose_mul, hInvSymm]
    _ = L - C.transpose * Kinv * C := hSource

end ProSto.Gaussian
