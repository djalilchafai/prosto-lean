import ProSto.Gaussian.SourceVectorCovarianceMatrixMoments

/-! Source-facing finite-second-moment properties from `ch-gaussiennes.tex:42–45`:
the covariance matrix is symmetric positive semidefinite. -/

open MeasureTheory Matrix

namespace ProSto.Gaussian

/-- Under componentwise square integrability, the source covariance matrix is
symmetric positive semidefinite. -/
theorem source_vector_covarianceMatrix_symmetric_posSemidef
    {n : Type*} [Fintype n] [DecidableEq n]
    (μ : Measure (EuclideanSpace ℝ n)) [IsProbabilityMeasure μ]
    (_hcoord : ∀ i, MemLp (fun x : EuclideanSpace ℝ n => x i) 2 μ) :
    (gaussianCovarianceMatrix μ).IsSymm ∧
      (gaussianCovarianceMatrix μ).PosSemidef := by
  have hK := gaussianCovarianceMatrix_posSemidef μ
  exact ⟨hK.1, ⟨hK.1, hK.2⟩⟩

end ProSto.Gaussian
