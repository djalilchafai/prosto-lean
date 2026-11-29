import ProSto.Gaussian.ConditionalPrecisionMatrix

/-! The Schur invertibility criterion, full inverse and determinant in the
French regression density proof at lines 792–805. -/

open Matrix
namespace ProSto.Gaussian

variable {p q : Type*} [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
    (K : Matrix p p ℝ) (C : Matrix p q ℝ) (L : Matrix q q ℝ)

/-- In the positive semidefinite covariance cone the full block is invertible
exactly when both the predictor and its Schur complement are invertible. -/
theorem source_regression_schur_invertibility
    (hΓ : (fromBlocks K C C.transpose L).PosSemidef) :
    IsUnit (fromBlocks K C C.transpose L) ↔ IsUnit K ∧ IsUnit (L-C.transpose*K⁻¹*C) := by
  constructor
  · intro h
    have hdata := covariance_precision_block_data K C L hΓ h
    exact ⟨hdata.1,hdata.2.1⟩
  · rintro ⟨hK,hS⟩
    let := hK.invertible
    apply Matrix.isUnit_fromBlocks_iff_of_invertible₁₁.mpr
    simpa only [Matrix.invOf_eq_nonsing_inv] using hS

/-- All four blocks of the joint precision matrix in terms of the original
covariance and its Schur complement. -/
theorem source_regression_full_block_inverse
    (hΓ : (fromBlocks K C C.transpose L).PosSemidef) (h : IsUnit (fromBlocks K C C.transpose L)) :
    let S := L - C.transpose * K⁻¹ * C
    (fromBlocks K C C.transpose L)⁻¹ =
      fromBlocks (K⁻¹ + K⁻¹ * C * S⁻¹ * C.transpose * K⁻¹)
        (-(K⁻¹ * C * S⁻¹)) (-(S⁻¹ * C.transpose * K⁻¹)) S⁻¹ := by
  obtain ⟨hK,hS⟩ := (source_regression_schur_invertibility K C L hΓ).mp h
  let := h.invertible
  let := hK.invertible
  let : Invertible (L - C.transpose * ⅟K * C) := by
    simpa only [Matrix.invOf_eq_nonsing_inv] using hS.invertible
  simpa only [Matrix.invOf_eq_nonsing_inv] using Matrix.invOf_fromBlocks₁₁_eq K C C.transpose L

/-- Gaussian block determinant factorization around the predictor covariance. -/
theorem source_regression_block_determinant (hK : IsUnit K) :
    (fromBlocks K C C.transpose L).det = K.det * (L - C.transpose * K⁻¹ * C).det := by
  let := hK.invertible
  simpa only [Matrix.invOf_eq_nonsing_inv] using Matrix.det_fromBlocks₁₁ K C C.transpose L

end ProSto.Gaussian
