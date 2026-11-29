import ProSto.Gaussian.MaxwellOriginalLawRecovery

/-! Actual canonical N(0,vI) equals the scalar Gaussian coordinate product,
including v=0 and dimension0. No covariance identification is a premise. -/
open MeasureTheory ProbabilityTheory InnerProductSpace
open scoped NNReal MatrixOrder
noncomputable section
namespace ProSto.Gaussian

theorem gaussianIsotropic_covariance_psd (n : ℕ) (v : ℝ≥0) :
    ((v:ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef :=
  Matrix.PosSemidef.one.smul v.property

theorem gaussianIsotropic_canonical_covariance (n : ℕ) (v : ℝ≥0)
    (u w : EuclideanSpace ℝ (Fin n)) :
    covarianceBilin (multivariateGaussian 0 ((v:ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))) u w=
      (v:ℝ)*inner ℝ u w := by
  rw [covarianceBilin_multivariateGaussian (gaussianIsotropic_covariance_psd n v),
    Matrix.smul_mulVec,Matrix.one_mulVec,dotProduct_smul,EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct_comm,mul_comm]

theorem gaussianIsotropic_canonical_product (n : ℕ) (v : ℝ≥0) :
    multivariateGaussian 0 ((v:ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))=
      maxwellGaussianProductEuclidean n v := by
  have hp := maxwellGaussianProductEuclidean_parameters n v
  letI := hp.1
  apply IsGaussian.ext
  · change (∫ x, x ∂multivariateGaussian 0 ((v:ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)))=
      (∫ x, x ∂maxwellGaussianProductEuclidean n v)
    rw [integral_id_multivariateGaussian]
    exact hp.2.1.symm
  · ext u w
    rw [gaussianIsotropic_canonical_covariance,hp.2.2]
    rfl

end ProSto.Gaussian
