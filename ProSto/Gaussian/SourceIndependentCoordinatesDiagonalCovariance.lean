import ProSto.Gaussian.SourceVectorCovarianceMatrixMoments
import ProSto.Gaussian.IndependenceImpliesUncorrelated

/-! Source: `ch-gaussiennes.tex`, claim `claim-43-203`. Independent square-
integrable coordinates have diagonal covariance; no Gaussianity is assumed. -/

open MeasureTheory ProbabilityTheory

namespace ProSto.Gaussian

/-- Mutual independence of square-integrable Euclidean coordinates forces
all off-diagonal entries of the covariance matrix to vanish. -/
theorem source_vector_covarianceMatrix_diagonal_of_independent
    {n : Type*} [Fintype n] [DecidableEq n]
    (μ : Measure (EuclideanSpace ℝ n)) [IsProbabilityMeasure μ]
    (hcoord : ∀ i, MemLp (fun x : EuclideanSpace ℝ n => x i) 2 μ)
    (hind : iIndepFun (fun i (x : EuclideanSpace ℝ n) => x i) μ) :
    ∀ i j, i ≠ j → gaussianCovarianceMatrix μ i j = 0 := by
  intro i j hij
  have hX := source_vector_memLp_two_of_coordinate_memLp μ hcoord
  rw [source_vector_covarianceMatrix_entry_of_memLp μ hX i j]
  exact covariance_eq_zero_of_independent (hind.indepFun hij)
    (hcoord i) (hcoord j)

end ProSto.Gaussian
