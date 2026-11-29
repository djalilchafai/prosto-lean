import ProSto.Gaussian.ConditionalRegressionSourceCoordinates
import ProSto.Gaussian.AffineCanonicalLaw

/-!
# Centered regression from the canonical source Gaussian law

Source: `ch-gaussiennes.tex:696–731,750–773`. Mean, covariance, the inverse
identity and inverse symmetry are derived from the displayed Gaussian law
and invertibility of its conditioning covariance. No orthogonality,
independence or conditional expectation is taken as a premise.
-/

open MeasureTheory ProbabilityTheory

namespace ProSto.Gaussian

/-- Symmetry of the covariance block implies symmetry of its actual inverse. -/
theorem regressionCovariance_inverse_symm {p q : ℕ}
    (K : Matrix (Fin p) (Fin p) ℝ) (C : Matrix (Fin p) (Fin q) ℝ)
    (L : Matrix (Fin q) (Fin q) ℝ)
    (hΓ : (Matrix.fromBlocks K C C.transpose L).PosSemidef) :
    (K⁻¹).transpose = K⁻¹ := by
  have hK : K.transpose = K := by
    ext i j
    simpa using hΓ.isHermitian.apply (Sum.inl i) (Sum.inl j)
  rw [Matrix.transpose_nonsing_inv, hK]

/-- The centered conditional-mean formula with the source covariance
invertibility, rather than inverse and parameter identities, as input. -/
theorem regressionCanonical_centered_condExp
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p q : ℕ}
    (Z : Ω → EuclideanSpace ℝ (Fin p ⊕ Fin q)) (hMeasZ : Measurable Z)
    (K : Matrix (Fin p) (Fin p) ℝ)
    (C : Matrix (Fin p) (Fin q) ℝ) (L : Matrix (Fin q) (Fin q) ℝ)
    (hΓ : (Matrix.fromBlocks K C C.transpose L).PosSemidef)
    (hK : IsUnit K.det)
    (hLaw : HasLaw Z (multivariateGaussian 0 (Matrix.fromBlocks K C C.transpose L)) P) :
    P[regressionSourceY Z | MeasurableSpace.comap (regressionSourceX Z) inferInstance] =ᵐ[P]
      fun ω => regressionCoefficient C K⁻¹ (regressionSourceX Z ω) := by
  have hMean : (∫ z, z ∂P.map Z) = WithLp.toLp 2 (0 : Fin p ⊕ Fin q → ℝ) := by
    rw [hLaw.map_eq, integral_id_multivariateGaussian]
    rfl
  have hCov (u v : EuclideanSpace ℝ (Fin p ⊕ Fin q)) :
      covarianceBilin (P.map Z) u v =
        matrixCovarianceBilinear (Matrix.fromBlocks K C C.transpose L) u.ofLp v.ofLp := by
    rw [hLaw.map_eq, covarianceBilin_multivariateGaussian hΓ]
    rfl
  exact regressionSource_condExp_response Z hLaw.hasGaussianLaw hMeasZ hMean
    K C L hCov K⁻¹ (Matrix.nonsing_inv_mul K hK)
    (regressionCovariance_inverse_symm K C L hΓ)

/-- The residual is independent of the conditioning block under the same
canonical source-law assumptions, with inverse identities derived. -/
theorem regressionCanonical_centered_residual_independent
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p q : ℕ}
    (Z : Ω → EuclideanSpace ℝ (Fin p ⊕ Fin q))
    (K : Matrix (Fin p) (Fin p) ℝ)
    (C : Matrix (Fin p) (Fin q) ℝ) (L : Matrix (Fin q) (Fin q) ℝ)
    (hΓ : (Matrix.fromBlocks K C C.transpose L).PosSemidef)
    (hK : IsUnit K.det)
    (hLaw : HasLaw Z (multivariateGaussian 0 (Matrix.fromBlocks K C C.transpose L)) P) :
    IndepFun (fun ω => regressionSourceY Z ω -
      regressionCoefficient C K⁻¹ (regressionSourceX Z ω)) (regressionSourceX Z) P := by
  have hMean : (∫ z, z ∂P.map Z) = WithLp.toLp 2 (0 : Fin p ⊕ Fin q → ℝ) := by
    rw [hLaw.map_eq, integral_id_multivariateGaussian]
    rfl
  have hCov (u v : EuclideanSpace ℝ (Fin p ⊕ Fin q)) :
      covarianceBilin (P.map Z) u v =
        matrixCovarianceBilinear (Matrix.fromBlocks K C C.transpose L) u.ofLp v.ofLp := by
    rw [hLaw.map_eq, covarianceBilin_multivariateGaussian hΓ]
    rfl
  have h := regressionAffinePair_independent_of_sourceCovariance
    Z hLaw.hasGaussianLaw hMean K C L hCov K⁻¹ (Matrix.nonsing_inv_mul K hK)
    (regressionCovariance_inverse_symm K C L hΓ)
  simpa only [regressionResidualPair_eq_source] using h

end ProSto.Gaussian
