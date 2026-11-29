import ProSto.Gaussian.CochranSampleDecomposition

/-!
# Gaussian sample mean and residual: projection-level corollary

Source: `ch-gaussiennes.tex:344–358`. This module specializes the audited
Cochran decomposition theorem to the printed split
`ℝ 1ₙ ⊕ (ℝ 1ₙ)ᗮ`. It records the exact vector projections, their independence,
and the chi-square law of the residual sum of squares. The scalar normal law
and the Student ratio are intentionally stated as further corollaries, not
silently inferred here.
-/

open MeasureTheory ProbabilityTheory

namespace ProSto.Gaussian

/-- The vector residual whose squared norm is the numerator in the sample
variance formula. -/
noncomputable def cochranSampleResidual {n : ℕ}
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  x - cochranEmpiricalMean n x • cochranOnesVector n

/-- Source-facing projection-level sample corollary. For `n ≥ 2`, a vector
with law `N(m 1ₙ, σ² I)` splits into independent mean and residual
projections; the residual squared norm divided by `σ²` has `χ²(n−1)` law.
The equalities identify these projections with the formulas printed in the
course. -/
theorem cochran_sample_projection_corollary
    {n : ℕ} (hn : 2 ≤ n) (m σ : ℝ) (hσ : 0 < σ) :
    iIndepFun (fun b x => (cochranSampleSubspaces n b).starProjection x)
      (multivariateGaussian
        (m • cochranOnesVector n)
        (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))) ∧
    (∀ x, (cochranSampleSubspaces n false).starProjection x =
      cochranEmpiricalMean n x • cochranOnesVector n) ∧
    (∀ x, (cochranSampleSubspaces n true).starProjection x =
      cochranSampleResidual x) ∧
    (multivariateGaussian (m • cochranOnesVector n)
      (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))).map
        (fun x => ‖cochranSampleResidual x‖ ^ 2 / σ ^ 2) =
      chiSquareLaw (n - 1) := by
  have hdata := cochran_from_orthogonal_subspace_decomposition
    n (cochranSampleSubspaces n)
    (cochran_sampleSubspaces_orthogonalFamily n)
    cochran_sampleSubspaces_iSup_eq_top
    (m • cochranOnesVector n) σ hσ
  rcases hdata with ⟨hindep, hgauss, hmean, hcov, hchi⟩
  have hn0 : 0 < n := by omega
  have hdf : Module.finrank ℝ ((cochranMeanSubspace n)ᗮ) = n - 1 :=
    cochran_residualSubspace_finrank hn0
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hindep
  · intro x
    simpa [cochranSampleSubspaces] using
      cochran_meanSubspace_starProjection_eq_empiricalMean hn0 x
  · intro x
    simpa [cochranSampleSubspaces, cochranSampleResidual] using
      cochran_residualSubspace_starProjection_eq_centered hn0 x
  · have h := hchi true
    simp only [cochranSampleSubspaces] at h
    simp only [cochran_residualSubspace_starProjection_eq_centered hn0] at h
    have hshift : ∀ x : EuclideanSpace ℝ (Fin n),
        cochranSampleResidual (x - m • cochranOnesVector n) =
          cochranSampleResidual x := by
      intro x
      simp [cochranSampleResidual, cochranEmpiricalMean_sub_smul_ones hn0]
      module
    change Measure.map
        (fun x => ‖cochranSampleResidual (x - m • cochranOnesVector n)‖ ^ 2 / σ ^ 2)
        (multivariateGaussian (m • cochranOnesVector n)
          (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))) =
        chiSquareLaw (Module.finrank ℝ ((cochranMeanSubspace n)ᗮ)) at h
    simpa [hdf, hshift] using h

end ProSto.Gaussian
