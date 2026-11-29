import ProSto.Gaussian.ConditionalGaussianSchurComplement

/-!
# The source precision block criterion

Source: `ch-gaussiennes.tex:vg-indep-cond`. A nonsingular covariance gives
nonsingular principal and Schur blocks. Diagonality passes in both directions
through the actual inverse; no diagonal/nondegenerate block hypothesis is added.
-/
noncomputable section
namespace ProSto.Gaussian
open Matrix

/-- An invertible matrix is diagonal exactly when its inverse is diagonal. -/
theorem matrix_isDiag_iff_inverse_isDiag
    {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (hA : IsUnit A) : A.IsDiag ↔ A⁻¹.IsDiag := by
  have step : ∀ B : Matrix n n ℝ, B.IsDiag → B⁻¹.IsDiag := by
    intro B hB
    rw [← hB.diagonal_diag, Matrix.inv_diagonal]
    exact Matrix.isDiag_diagonal _
  refine ⟨step A, fun h => ?_⟩
  let := hA.invertible
  have hh := step A⁻¹ h
  simpa only [Matrix.inv_inv_of_invertible] using hh

/-- Only nonsingularity of the full covariance is assumed; both smaller
invertibility assertions and the precision-block equality are derived. -/
theorem covariance_precision_block_data
    {p q : Type*} [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
    (K : Matrix p p ℝ) (C : Matrix p q ℝ) (L : Matrix q q ℝ)
    (hΓ : (Matrix.fromBlocks K C C.transpose L).PosSemidef)
    (hunit : IsUnit (Matrix.fromBlocks K C C.transpose L)) :
    IsUnit K ∧ IsUnit (L - C.transpose * K⁻¹ * C) ∧
      ((Matrix.fromBlocks K C C.transpose L)⁻¹).toBlocks₂₂ =
        (L - C.transpose * K⁻¹ * C)⁻¹ ∧
      ((L - C.transpose * K⁻¹ * C).IsDiag ↔
        ((Matrix.fromBlocks K C C.transpose L)⁻¹).toBlocks₂₂.IsDiag) := by
  have hp := hΓ.posDef_iff_isUnit.mpr hunit
  have hK : K.PosDef := by
    have hh := hp.submatrix (show Function.Injective (Sum.inl : p → p ⊕ q) from Sum.inl_injective)
    convert hh using 1
    ext i j
    rfl
  have huK := hK.isUnit
  let := huK.invertible
  have huS : IsUnit (L - C.transpose * K⁻¹ * C) := by
    simpa only [Matrix.invOf_eq_nonsing_inv] using
      (Matrix.isUnit_fromBlocks_iff_of_invertible₁₁).mp hunit
  let := huS.invertible
  let := hunit.invertible
  let : Invertible (L - C.transpose * ⅟K * C) := by
    simpa only [Matrix.invOf_eq_nonsing_inv] using huS.invertible
  have hb : ((Matrix.fromBlocks K C C.transpose L)⁻¹).toBlocks₂₂ =
      (L - C.transpose * K⁻¹ * C)⁻¹ := by
    simpa only [Matrix.invOf_eq_nonsing_inv] using covarianceBlockInverse_bottomRight K C L
  exact ⟨huK, huS, hb, hb ▸ matrix_isDiag_iff_inverse_isDiag _ huS⟩

end ProSto.Gaussian
