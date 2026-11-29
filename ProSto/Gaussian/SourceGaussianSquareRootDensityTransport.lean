import ProSto.Gaussian.GaussianDensityCanonical
import ProSto.Gaussian.AffineCanonicalLaw

/-! The nonsingular square-root change of variables for a Gaussian density
in `ch-gaussiennes.tex`, lines 241–247. -/

open MeasureTheory ProbabilityTheory Matrix InnerProductSpace
open scoped MatrixOrder

namespace ProSto.Gaussian

/-- The inverse Jacobian times the standard Gaussian density at the inverse
affine coordinate is the covariance density at each point. The hypotheses
involve the given square matrix factor and its Gram covariance. -/
theorem gaussian_square_root_jacobian_density
    {n : ℕ} (A K : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosSemidef)
    (hGram : K = A * A.transpose) (hK : IsUnit K)
    (m x : EuclideanSpace ℝ (Fin n)) :
    |A⁻¹.det| * standardGaussianDensityReal n (Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹ (x - m)) =
      Real.exp (-inner ℝ (Matrix.toEuclideanCLM (𝕜 := ℝ) K⁻¹ (x - m)) (x - m) / 2) /
        Real.sqrt ((2 * Real.pi) ^ n * K.det) := by
  obtain ⟨_, hquad, hjac⟩ := gaudens_nonsingular_matrix_assembly A K hGram hK hA
  have hnorm (v : EuclideanSpace ℝ (Fin n)) :
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹ v‖ ^ 2 =
        inner ℝ (Matrix.toEuclideanCLM (𝕜 := ℝ) K⁻¹ v) v := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toEuclideanCLM, star_trivial]
    simpa only [dotProduct_comm] using (hquad v.ofLp).symm
  have hdet : 0 ≤ K.det := by rw [hGram, det_mul, det_transpose]; exact mul_self_nonneg _
  rw [standardGaussianDensityReal, hjac, hnorm, Fintype.card_fin,
    div_eq_mul_inv (Real.exp _), ← gaussian_density_normalization n K.det hdet]
  ring

/-- For any given positive semidefinite factor of an invertible covariance,
a standard Gaussian transported by this affine map and the original Gaussian
vector have the same law, even on different probability spaces. The density
on the target uses the inverse coordinate and its Jacobian. -/
theorem gaussian_square_root_affine_density_transport
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
    {n : ℕ} {X : Ω → EuclideanSpace ℝ (Fin n)} {Z : Ω' → EuclideanSpace ℝ (Fin n)}
    (m : EuclideanSpace ℝ (Fin n)) (A K : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.PosSemidef) (hGram : K = A * A.transpose) (hK : IsUnit K)
    (hX : HasLaw X (multivariateGaussian m K) P) (hZ : HasLaw Z (stdGaussian _) Q) :
    let Y := fun ω => m + matrixEuclideanMap A (Z ω)
    IsUnit A ∧ A.det = Real.sqrt K.det ∧ P.map X = Q.map Y ∧
      Q.map Y = volume.withDensity (fun x => ENNReal.ofReal
        (|A⁻¹.det| * standardGaussianDensityReal n
          (Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹ (x - m)))) := by
  have hz : HasLaw Z (multivariateGaussian (WithLp.toLp 2 (0 : Fin n → ℝ)) 1) Q := by
    simpa using hZ
  have hY := vgcov_affine_canonical_law Z 0 1 Matrix.PosSemidef.one hz A m
  simp only [WithLp.toLp_zero, map_zero, add_zero, mul_one, ← hGram] at hY
  have hpos : K.PosSemidef := by
    simpa only [hGram, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose A
  refine ⟨isUnit_of_gram_eq_and_isUnit A K hGram hK, hGram ▸ psd_det_eq_sqrt_det_mul_transpose A hA,
    hX.map_eq.trans hY.symm, ?_⟩
  simp_rw [gaussian_square_root_jacobian_density A K hA hGram hK m]
  exact hY.trans (multivariateGaussian_source_density m K hpos hK)

end ProSto.Gaussian
