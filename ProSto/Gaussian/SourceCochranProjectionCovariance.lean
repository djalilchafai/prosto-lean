import ProSto.Gaussian.AffineCanonicalLaw

/-! The projected law and covariance multiplication in French lines 332–334. -/
open MeasureTheory ProbabilityTheory
noncomputable section
namespace ProSto.Gaussian

/-- The covariance of the projected standard Gaussian on the original space
is the literal matrix product PPᵀ. For an orthogonal projection this equals
P² and P. -/
theorem source_cochran_projection_covariance {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {n : ℕ} (Z : Ω → EuclideanSpace ℝ (Fin n))
    (hZ : HasLaw Z (multivariateGaussian 0 1) μ)
    (P : Matrix (Fin n) (Fin n) ℝ) (hself : P.transpose = P) (hid : P * P = P) :
    HasLaw (fun ω => matrixEuclideanMap P (Z ω)) (multivariateGaussian 0 (P * P.transpose)) μ ∧
    P * P.transpose = P ^ 2 ∧ P ^ 2 = P ∧
    HasLaw (fun ω => matrixEuclideanMap P (Z ω)) (multivariateGaussian 0 P) μ := by
  have h := vgcov_affine_canonical_law Z 0 1 Matrix.PosSemidef.one hZ P 0
  have hl : HasLaw (fun ω => matrixEuclideanMap P (Z ω)) (multivariateGaussian 0 (P * P.transpose)) μ :=
    ⟨(matrixEuclideanMap P).continuous.measurable.comp_aemeasurable hZ.aemeasurable, by simpa using h⟩
  exact ⟨hl, by rw [hself,pow_two], by rw [pow_two,hid], by simpa only [hself,hid] using hl⟩

end ProSto.Gaussian
