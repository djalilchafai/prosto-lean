import ProSto.Gaussian.GramFactorInvertible
import ProSto.Gaussian.GaussianDensityJacobianPSD
import ProSto.Gaussian.GaussianExponentGramIdentity
import ProSto.Gaussian.GramFactorImage
import ProSto.Gaussian.InverseJacobianCovarianceDeterminant

/-!
# Matrix assembly for the proof of the Gaussian density theorem

Source: `ch-gaussiennes.tex`, proof of `gaudens`, lines 241–249. This module
assembles the already formalized matrix steps in the order used there:
`K = A Aᵀ`, invertibility of `K` gives invertibility of `A`, the inverse
quadratic form becomes a squared norm, and the inverse Jacobian is
`det(K)^(-1/2)`. In the singular case it assembles `Im(A) = Im(K)` and the
resulting pointwise affine-image containment.

Scope: this is the algebraic assembly of the written proof, not the full
measure-theoretic theorem. Existing modules do not establish that the standard
Gaussian product measure has the stated density, nor identify the law of
`m + A Z` with `𝓝(m,K)`. Consequently this module makes no assertion that the
full Gaussian law has a density iff `K` is invertible, and does not assert
measure-theoretic support of that law.
-/

namespace ProSto.Gaussian

/-- The nonsingular matrix calculations used together in the first case of
`gaudens`. The hypotheses keep the source's Gram factorization, PSD factor,
and invertibility assumptions visible. -/
theorem gaudens_nonsingular_matrix_assembly
    {n : ℕ} (A K : Matrix (Fin n) (Fin n) ℝ)
    (hK : K = A * A.transpose)
    (hK_unit : IsUnit K)
    (hA_psd : A.PosSemidef) :
    IsUnit A ∧
      (∀ v : Fin n → ℝ,
        (K⁻¹.mulVec v) ⬝ᵥ v =
          (A⁻¹.mulVec v) ⬝ᵥ (A⁻¹.mulVec v)) ∧
      |Matrix.det (A⁻¹)| = (Matrix.det K) ^ (-(1 : ℝ) / 2) := by
  refine ⟨isUnit_of_gram_eq_and_isUnit A K hK hK_unit, ?_, ?_⟩
  · intro v
    exact gram_inverse_quadratic_eq_transformed_dotProduct A K hK hK_unit v
  · exact abs_det_inverse_gram_eq_rpow A K hK hK_unit hA_psd

/-- In the singular case, the source's range identity and the values of the
affine image are assembled explicitly. This is a pointwise containment, the
deterministic support step used in `gaudens`. -/
theorem gaudens_singular_affine_image_assembly
    {n : ℕ} (A K : Matrix (Fin n) (Fin n) ℝ)
    (hA_psd : A.PosSemidef)
    (hK : K = A * A.transpose)
    (hK_singular : ¬ IsUnit K)
    (m z : Fin n → ℝ) :
    ¬ IsUnit A ∧
      LinearMap.range (Matrix.toLin' A) = LinearMap.range (Matrix.toLin' K) ∧
      LinearMap.range (Matrix.toLin' K) ≠ ⊤ ∧
      m + A.mulVec z ∈
        {x : Fin n → ℝ | ∃ y, y ∈ LinearMap.range (Matrix.toLin' K) ∧ x = m + y} := by
  have hA_singular : ¬ IsUnit A := by
    intro hA_unit
    apply hK_singular
    apply (Matrix.isUnit_iff_isUnit_det K).mpr
    rw [hK, Matrix.det_mul, Matrix.det_transpose]
    exact IsUnit.mul_iff.mpr ⟨(Matrix.isUnit_iff_isUnit_det A).mp hA_unit,
      (Matrix.isUnit_iff_isUnit_det A).mp hA_unit⟩
  have hK_range_proper : LinearMap.range (Matrix.toLin' K) ≠ ⊤ := by
    intro htop
    have hsurj : Function.Surjective K.mulVec := by
      intro x
      obtain ⟨y, hy⟩ := LinearMap.range_eq_top.mp htop x
      exact ⟨y, by simpa using hy⟩
    exact hK_singular (Matrix.mulVec_surjective_iff_isUnit.mp hsurj)
  refine ⟨hA_singular, gram_image_eq A K hA_psd hK, hK_range_proper, ?_⟩
  refine ⟨A.mulVec z, ?_, rfl⟩
  rw [← gram_image_eq A K hA_psd hK]
  exact ⟨z, rfl⟩

end ProSto.Gaussian
