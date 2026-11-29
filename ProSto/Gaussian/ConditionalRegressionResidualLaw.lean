import ProSto.Gaussian.ConditionalRegressionCanonicalMean

/-!
# The regression residual has the Schur-complement Gaussian law

Source: `ch-gaussiennes.tex:766–775`. Apply the rectangular residual matrix
to the source Gaussian vector, and compute its covariance by the displayed
block cancellation. This identifies the actual residual distribution, with
no nondegeneracy assumption on the Schur complement.
-/

open MeasureTheory ProbabilityTheory

namespace ProSto.Gaussian

/-- Rectangular matrix of `(x,y) ↦ y-CᵀKinv x`. -/
def regressionResidualMatrix {p q : ℕ}
    (C : Matrix (Fin p) (Fin q) ℝ) (Kinv : Matrix (Fin p) (Fin p) ℝ) :
    Matrix (Fin q) (Fin p ⊕ Fin q) ℝ :=
  Matrix.fromCols (-(C.transpose * Kinv)) 1

/-- Its action is the literal source regression residual. -/
theorem regressionResidualMatrix_apply {Ω : Type*} {p q : ℕ}
    (C : Matrix (Fin p) (Fin q) ℝ) (Kinv : Matrix (Fin p) (Fin p) ℝ)
    (Z : Ω → EuclideanSpace ℝ (Fin p ⊕ Fin q)) (ω : Ω) :
    matrixEuclideanMap (regressionResidualMatrix C Kinv) (Z ω) =
      regressionSourceY Z ω - regressionCoefficient C Kinv (regressionSourceX Z ω) := by
  apply WithLp.ofLp_injective
  ext i
  simp [regressionResidualMatrix, matrixEuclideanMap_apply_ofLp,
    regressionSourceX, regressionSourceY, regressionCoefficient,
    EuclideanSpace.sumEquivProd, Matrix.mulVec,
    dotProduct, sub_eq_add_neg, neg_mul, Matrix.one_apply, add_comm]

/-- The residual covariance is the Schur complement by cancellation of the
source cross block; singular residual covariances are allowed. -/
theorem regressionResidualMatrix_covariance {p q : ℕ}
    (K : Matrix (Fin p) (Fin p) ℝ) (C : Matrix (Fin p) (Fin q) ℝ)
    (L : Matrix (Fin q) (Fin q) ℝ) (Kinv : Matrix (Fin p) (Fin p) ℝ)
    (hInv : Kinv * K = 1) :
    regressionResidualMatrix C Kinv * Matrix.fromBlocks K C C.transpose L *
      (regressionResidualMatrix C Kinv).transpose = L - C.transpose * Kinv * C := by
  have hCross : -(C.transpose * Kinv) * K + C.transpose = 0 := by
    rw [Matrix.neg_mul, Matrix.mul_assoc, hInv, Matrix.mul_one, neg_add_cancel]
  simp only [regressionResidualMatrix, Matrix.fromCols_mul_fromBlocks,
    Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows, Matrix.one_mul,
    Matrix.transpose_one, Matrix.mul_one, hCross, Matrix.zero_mul, zero_add]
  simp [Matrix.neg_mul, sub_eq_add_neg, Matrix.mul_assoc, add_comm]

/-- Exact Gaussian residual law in the centered invertible-conditioning case
of the course theorem. The covariance is the possibly singular Schur complement. -/
theorem regressionCanonical_centered_residual_law
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p q : ℕ}
    (Z : Ω → EuclideanSpace ℝ (Fin p ⊕ Fin q))
    (K : Matrix (Fin p) (Fin p) ℝ)
    (C : Matrix (Fin p) (Fin q) ℝ) (L : Matrix (Fin q) (Fin q) ℝ)
    (hΓ : (Matrix.fromBlocks K C C.transpose L).PosSemidef)
    (hK : IsUnit K.det)
    (hLaw : HasLaw Z (multivariateGaussian 0 (Matrix.fromBlocks K C C.transpose L)) P) :
    P.map (fun ω => regressionSourceY Z ω -
      regressionCoefficient C K⁻¹ (regressionSourceX Z ω)) =
      multivariateGaussian 0 (L - C.transpose * K⁻¹ * C) := by
  have h := vgcov_affine_canonical_law Z (0 : Fin p ⊕ Fin q → ℝ)
    (Matrix.fromBlocks K C C.transpose L) hΓ hLaw (regressionResidualMatrix C K⁻¹) 0
  simpa only [regressionResidualMatrix_apply, WithLp.toLp_zero, map_zero, zero_add,
    regressionResidualMatrix_covariance K C L K⁻¹ (Matrix.nonsing_inv_mul K hK)] using h

end ProSto.Gaussian
