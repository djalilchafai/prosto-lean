import ProSto.Gaussian.GaussianSingularSupport
import ProSto.Gaussian.GaussianDensityInvertible

/-! Canonical-law affine change of variables in `gaudens`,
ch-gaussiennes.tex:223–249. -/

open MeasureTheory ProbabilityTheory Matrix
open scoped MatrixOrder

namespace ProSto.Gaussian

theorem det_toEuclideanCLM {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (Matrix.toEuclideanCLM (𝕜 := ℝ) A).det = A.det := by
  change LinearMap.det (Matrix.toEuclideanCLM (𝕜 := ℝ) A).toLinearMap = A.det
  rw [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin,
    Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin]

noncomputable def matrixEuclideanEquiv {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : IsUnit A) :
    EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  ContinuousLinearEquiv.ofContinuousLinearMap (Matrix.toEuclideanCLM (𝕜 := ℝ) A)
    (Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹)
    (by
      change Matrix.toEuclideanCLM (𝕜 := ℝ) A * Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹ = 1
      rw [← map_mul, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det A).mp hA), map_one])
    (by
      change Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹ * Matrix.toEuclideanCLM (𝕜 := ℝ) A = 1
      rw [← map_mul, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det A).mp hA), map_one])

/-- Explicit density for every positive semidefinite invertible covariance.
The affine factor is constructed as the positive square root of K. -/
theorem multivariateGaussian_invertible_density
    {n : ℕ} (m : EuclideanSpace ℝ (Fin n))
    (K : Matrix (Fin n) (Fin n) ℝ) (hK : K.PosSemidef) (hUnit : IsUnit K) :
    multivariateGaussian m K = volume.withDensity (fun x => ENNReal.ofReal
      ((2 * Real.pi) ^ (-(n : ℝ) / 2) * K.det ^ (-(1 : ℝ) / 2) *
        Real.exp (-(@inner ℝ _ _
          (Matrix.toEuclideanCLM (𝕜 := ℝ) K⁻¹ (x - m)) (x - m)) / 2))) := by
  classical
  let A := CFC.sqrt K
  have hA : A.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg K)
  have hAT : A.transpose = A := by simpa using hA.isHermitian.eq
  have hGram : K = A * A.transpose := by
    rw [hAT]
    exact (CFC.sqrt_mul_sqrt_self K hK.nonneg).symm
  obtain ⟨hAunit, hQuad, hJac⟩ := gaudens_nonsingular_matrix_assembly A K hGram hUnit hA
  let eA := matrixEuclideanEquiv A hAunit
  let eK := matrixEuclideanEquiv K hUnit
  have hJac' : |eA.symm.toContinuousLinearMap.det| =
      eK.toContinuousLinearMap.det ^ (-(1 : ℝ) / 2) := by
    change |(Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹).det| =
      (Matrix.toEuclideanCLM (𝕜 := ℝ) K).det ^ (-(1 : ℝ) / 2)
    simpa only [det_toEuclideanCLM] using hJac
  have hQuad' (v : EuclideanSpace ℝ (Fin n)) :
      ‖eA.symm v‖ ^ 2 = @inner ℝ _ _ (eK.symm v) v := by
    rw [← real_inner_self_eq_norm_sq]
    change @inner ℝ _ _ (Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹ v)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹ v) =
      @inner ℝ _ _ (Matrix.toEuclideanCLM (𝕜 := ℝ) K⁻¹ v) v
    simp only [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toEuclideanCLM, star_trivial]
    simpa only [dotProduct_comm] using (hQuad v.ofLp).symm
  apply Measure.ext
  intro s hs
  have h := affine_standard_gaussian_has_density n eA eK m hJac' hQuad' s hs
  simpa [multivariateGaussian, eA, eK, matrixEuclideanEquiv, A, det_toEuclideanCLM] using h

theorem gaussian_density_normalization (n : ℕ) (d : ℝ) (hd : 0 ≤ d) :
    (2 * Real.pi) ^ (-(n : ℝ) / 2) * d ^ (-(1 : ℝ) / 2) =
      (Real.sqrt ((2 * Real.pi) ^ n * d))⁻¹ := by
  have ha : 0 ≤ 2 * Real.pi := by positivity
  calc
    (2 * Real.pi) ^ (-(n : ℝ) / 2) * d ^ (-(1 : ℝ) / 2) =
        ((2 * Real.pi) ^ (n : ℝ)) ^ (-(1 : ℝ) / 2) * d ^ (-(1 : ℝ) / 2) := by
      rw [← Real.rpow_mul ha]
      congr 2
      ring
    _ = ((2 * Real.pi) ^ n * d) ^ (-(1 : ℝ) / 2) := by
      rw [Real.mul_rpow (pow_nonneg ha _) hd]
      simp only [Real.rpow_natCast]
    _ = (Real.sqrt ((2 * Real.pi) ^ n * d))⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (mul_nonneg (pow_nonneg ha _) hd)]
      congr 1
      norm_num

/-- The displayed source density with its square-root denominator. -/
theorem multivariateGaussian_source_density
    {n : ℕ} (m : EuclideanSpace ℝ (Fin n))
    (K : Matrix (Fin n) (Fin n) ℝ) (hK : K.PosSemidef) (hUnit : IsUnit K) :
    multivariateGaussian m K = volume.withDensity (fun x => ENNReal.ofReal
      (Real.exp (-(@inner ℝ _ _
        (Matrix.toEuclideanCLM (𝕜 := ℝ) K⁻¹ (x - m)) (x - m)) / 2) /
        Real.sqrt ((2 * Real.pi) ^ n * K.det))) := by
  rw [multivariateGaussian_invertible_density m K hK hUnit]
  congr 1
  funext x
  rw [gaussian_density_normalization n K.det hK.det_nonneg]
  simp only [div_eq_mul_inv, mul_comm]

/-- A positive semidefinite canonical Gaussian has a Lebesgue density
if and only if its covariance is invertible. -/
theorem multivariateGaussian_absolutelyContinuous_iff_isUnit
    {n : ℕ} (m : EuclideanSpace ℝ (Fin n))
    (K : Matrix (Fin n) (Fin n) ℝ) (hK : K.PosSemidef) :
    multivariateGaussian m K ≪ volume ↔ IsUnit K := by
  constructor
  · intro hac
    by_contra hSing
    exact (multivariateGaussian_singular_support m K hK hSing).2.2.2.2 hac
  · intro hUnit
    rw [multivariateGaussian_source_density m K hK hUnit]
    exact withDensity_absolutelyContinuous _ _

end ProSto.Gaussian
