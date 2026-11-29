import ProSto.Gaussian.GaussianCovarianceMatrixConstruction
import ProSto.Gaussian.VgcovFiniteDimensionalParameters

/-! Source: `ch-gaussiennes.tex`, affine covariance identity at lines 50–55.
The result only needs a finite-second-moment law, not Gaussianity. -/

open MeasureTheory ProbabilityTheory

namespace ProSto.Gaussian

/-- The vector mean of an affine image of a square-integrable law is the
same affine image of its mean. -/
theorem source_mean_affine_map_of_memLp
    {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    [CompleteSpace E] [CompleteSpace F]
    [SecondCountableTopology E] [SecondCountableTopology F]
    {μ : Measure E} [IsProbabilityMeasure μ]
    (hX : MemLp (fun x : E => x) 2 μ)
    (A : E →L[ℝ] F) (b : F) :
    ∫ y, y ∂μ.map (fun x => b + A x) = b + A (∫ x, x ∂μ) := by
  have hμ_integrable : Integrable (fun x : E => x) μ := hX.integrable (by norm_num)
  change (∫ y, id y ∂μ.map (fun x => b + A x)) = _
  rw [integral_map (by fun_prop) measurable_id.aestronglyMeasurable]
  change (∫ x, b + A x ∂μ) = _
  calc
    (∫ x, b + A x ∂μ) = (∫ x, b ∂μ) + ∫ x, A x ∂μ :=
      integral_add (integrable_const b) (A.integrable_comp hμ_integrable)
    _ = b + A (∫ x, x ∂μ) := by
      rw [integral_const]
      have hA : (∫ x, A x ∂μ) = A (∫ x, x ∂μ) := by
        simpa using A.integral_comp_comm hμ_integrable
      rw [hA]
      simp

/-- A square-integrable random vector's affine image has covariance bilinear
form obtained by applying the adjoint to both tests. This is the coordinate
free identity `Cov(a + A X) = A Cov(X) Aᵀ`. -/
theorem source_covarianceBilin_affine_map_of_memLp
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] [CompleteSpace F]
    [SecondCountableTopology E] [SecondCountableTopology F]
    {μ : Measure E} [IsProbabilityMeasure μ]
    (hX : MemLp (fun x : E => x) 2 μ)
    (A : E →L[ℝ] F) (b : F) (u v : F) :
    covarianceBilin (μ.map (fun x => b + A x)) u v =
      covarianceBilin μ (A.adjoint u) (A.adjoint v) := by
  have hmap : μ.map (fun x => b + A x) = (μ.map A).map (fun y => b + y) := by
    calc
      μ.map (fun x => b + A x) = μ.map ((fun y => b + y) ∘ A) := by rfl
      _ = (μ.map A).map (fun y => b + y) := by
        symm
        exact Measure.map_map (by fun_prop) (by fun_prop)
  rw [hmap, covarianceBilin_map_const_add]
  rw [covarianceBilin_map hX A]

/-- Finite-coordinate form of the affine covariance identity for an
arbitrary square-integrable vector law and rectangular real matrix. -/
theorem source_covariance_matrix_affine_map_of_memLp
    {n d : Type*} [Fintype n] [DecidableEq n] [Fintype d] [DecidableEq d]
    (μ : Measure (EuclideanSpace ℝ n)) [IsProbabilityMeasure μ]
    (hX : MemLp (fun x : EuclideanSpace ℝ n => x) 2 μ)
    (A : Matrix d n ℝ) (b : EuclideanSpace ℝ d) :
    ∀ u v : EuclideanSpace ℝ d,
      covarianceBilin (μ.map (fun x => b + matrixEuclideanMap A x)) u v =
        matrixCovarianceBilinear
          (A * gaussianCovarianceMatrix μ * A.transpose) u.ofLp v.ofLp := by
  intro u v
  let Aclm := matrixEuclideanMap A
  rw [source_covarianceBilin_affine_map_of_memLp hX Aclm b u v]
  rw [gaussianCovarianceMatrix_bilinear μ (Aclm.adjoint u) (Aclm.adjoint v)]
  rw [matrixEuclideanMap_adjoint_apply, matrixEuclideanMap_adjoint_apply]
  exact (affineCovarianceBilinear_eq_matrix_product A
    (gaussianCovarianceMatrix μ) u.ofLp v.ofLp).symm

end ProSto.Gaussian
