import ProSto.Gaussian.GramFactorInvertible

/-!
# Quadratic-form identity under the Gaussian affine substitution

Source: `ch-gaussiennes.tex`, proof of `gaudens`, lines 243–249. For
`K=A Aᵀ` and the inverse change of variables `z=A⁻¹(x-m)`, the exponent
satisfies `⟨K⁻¹(x-m),x-m⟩=|z|²`. In coordinates the Euclidean inner product
is the finite dot product. This module proves that matrix identity directly;
it does not invoke a Gaussian density or simplify the normalizing constant.
-/

namespace ProSto.Gaussian

/-- The covariance quadratic form becomes the squared Euclidean length after
the source's substitution `z=A⁻¹v`. `hK_unit` is the nonsingularity
assumption in `gaudens`; the Gram-factor lemma confirms that the factor `A`
is invertible. -/
theorem gram_inverse_quadratic_eq_transformed_dotProduct
    {n : ℕ} (A K : Matrix (Fin n) (Fin n) ℝ)
    (hK : K = A * A.transpose)
    (hK_unit : IsUnit K)
    (v : Fin n → ℝ) :
    (K⁻¹.mulVec v) ⬝ᵥ v =
      (A⁻¹.mulVec v) ⬝ᵥ (A⁻¹.mulVec v) := by
  have hA_unit : IsUnit A := isUnit_of_gram_eq_and_isUnit A K hK hK_unit
  have hinvK : K⁻¹ = A.transpose⁻¹ * A⁻¹ := by
    rw [hK, Matrix.mul_inv_rev]
  have htranspose : A.transpose⁻¹ = A⁻¹.transpose :=
    (Matrix.transpose_nonsing_inv A).symm
  let z : Fin n → ℝ := A⁻¹.mulVec v
  have hvec : A⁻¹.transpose.mulVec z = Matrix.vecMul z A⁻¹ := by
    simpa [z] using (Matrix.vecMul_transpose A⁻¹.transpose z).symm
  calc
    (K⁻¹.mulVec v) ⬝ᵥ v =
        ((A⁻¹.transpose * A⁻¹).mulVec v) ⬝ᵥ v := by rw [hinvK, htranspose]
    _ = (A⁻¹.transpose.mulVec z) ⬝ᵥ v := by
      rw [Matrix.mulVec_mulVec]
    _ = Matrix.vecMul z A⁻¹ ⬝ᵥ v := by rw [hvec]
    _ = z ⬝ᵥ A⁻¹.mulVec v := by rw [← Matrix.dotProduct_mulVec]
    _ = (A⁻¹.mulVec v) ⬝ᵥ (A⁻¹.mulVec v) := by rfl

end ProSto.Gaussian
