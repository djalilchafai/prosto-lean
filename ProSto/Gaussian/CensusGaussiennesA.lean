import ProSto.Gaussian.SourceCovarianceMatrixSemidefinite
import ProSto.Gaussian.SourcePSDCovarianceRealization
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.Matrix.PosDef

/-!
# Census exhaustiveness, batch `cx-gaussiennes-a`

Two remarks of `ch-gaussiennes.tex` (v2) missed by the census:

* lines 44–46: the covariance matrix `K` is the mean of the random symmetric
  positive semidefinite matrix `(X-m)(X-m)ᵀ`, which has rank `≤ 1`, while `K`
  itself may have full rank;
* lines 56–64: every symmetric matrix with nonnegative spectrum is a covariance
  matrix, with a lower triangular (Cholesky) factor `A`, `K = A Aᵀ`, read as a
  particular `LU` factorization (`L = A` lower triangular, `U = Aᵀ` upper
  triangular).

The objects are those of the accepted endpoints for the surrounding claims:
`gaussianCovarianceMatrix`, `sourceVectorMean`, `multivariateGaussian`,
`gaussianSimulationCholesky`, `gaussianSimulationDraw`.
-/

open MeasureTheory ProbabilityTheory Matrix

noncomputable section

namespace ProSto.Gaussian

/-- The random centered outer-product matrix `(x - m)(x - m)ᵀ` evaluated at the
point `x`, where `m` is the mean of the law `μ` (`ch-gaussiennes.tex` v2 l.44–46). -/
def censusCenteredOuterMatrix {n : Type*} [Fintype n] [DecidableEq n]
    (μ : Measure (EuclideanSpace ℝ n)) (x : EuclideanSpace ℝ n) : Matrix n n ℝ :=
  vecMulVec (fun i => x i - sourceVectorMean μ i) (fun i => x i - sourceVectorMean μ i)

/-- `ch-gaussiennes.tex` v2 lines 44–46. For a law `μ` on `ℝⁿ` with
square-integrable coordinates, `K` is symmetric positive semidefinite and is
(entrywise) the mean of the random matrix `(X-m)(X-m)ᵀ`, which at every point is
symmetric, positive semidefinite and of rank `≤ 1`. -/
theorem census_covariance_mean_of_rank_le_one_psd
    {n : Type*} [Fintype n] [DecidableEq n]
    (μ : Measure (EuclideanSpace ℝ n)) [IsProbabilityMeasure μ]
    (hcoord : ∀ i, MemLp (fun x : EuclideanSpace ℝ n => x i) 2 μ) :
    (gaussianCovarianceMatrix μ).IsSymm ∧ (gaussianCovarianceMatrix μ).PosSemidef ∧
    (∀ i j, gaussianCovarianceMatrix μ i j = ∫ x, censusCenteredOuterMatrix μ x i j ∂μ) ∧
    (∀ x, (censusCenteredOuterMatrix μ x).IsSymm ∧
      (censusCenteredOuterMatrix μ x).PosSemidef ∧
      (censusCenteredOuterMatrix μ x).rank ≤ 1) := by
  obtain ⟨hs, hp⟩ := source_vector_covarianceMatrix_symmetric_posSemidef μ hcoord
  refine ⟨hs, hp, ?_, ?_⟩
  · intro i j
    rw [(source_vector_covariance_moment_identities μ hcoord).1]
    rfl
  · intro x
    set v : n → ℝ := fun i => x i - sourceVectorMean μ i
    have hpsd : (vecMulVec v v).PosSemidef := by
      simpa using posSemidef_vecMulVec_self_star (R := ℝ) v
    refine ⟨?_, hpsd, rank_vecMulVec_le v v⟩
    ext i j
    show vecMulVec v v j i = vecMulVec v v i j
    simp only [vecMulVec_apply, mul_comm]

/-- `ch-gaussiennes.tex` v2 line 46, "tandis que `K` peut très bien être de
rang plein": the standard Gaussian law `N(0, Iₙ)` has square-integrable
coordinates and covariance matrix `Iₙ`, of full rank `n`; for `n ≥ 2` this
exceeds the rank `≤ 1` of every realization of `(X-m)(X-m)ᵀ`. -/
theorem census_covariance_full_rank_example (n : ℕ) :
    (∀ i, MemLp (fun x : EuclideanSpace ℝ (Fin n) => x i) 2
      (multivariateGaussian 0 (1 : Matrix (Fin n) (Fin n) ℝ))) ∧
    gaussianCovarianceMatrix (multivariateGaussian 0 (1 : Matrix (Fin n) (Fin n) ℝ)) = 1 ∧
    (gaussianCovarianceMatrix
      (multivariateGaussian 0 (1 : Matrix (Fin n) (Fin n) ℝ))).rank = n ∧
    (2 ≤ n → ∀ x, (censusCenteredOuterMatrix
      (multivariateGaussian 0 (1 : Matrix (Fin n) (Fin n) ℝ)) x).rank <
      (gaussianCovarianceMatrix
        (multivariateGaussian 0 (1 : Matrix (Fin n) (Fin n) ℝ))).rank) := by
  have h1 : (1 : Matrix (Fin n) (Fin n) ℝ).PosSemidef := PosSemidef.one
  have hmem : ∀ i, MemLp (fun x : EuclideanSpace ℝ (Fin n) => x i) 2
      (multivariateGaussian 0 (1 : Matrix (Fin n) (Fin n) ℝ)) := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).comp_memLp'
      IsGaussian.memLp_two_id
  have hK : gaussianCovarianceMatrix
      (multivariateGaussian 0 (1 : Matrix (Fin n) (Fin n) ℝ)) = 1 := by
    ext i j
    rw [gaussianCovarianceMatrix_entry, covariance_eval_multivariateGaussian h1]
  have hr : (gaussianCovarianceMatrix
      (multivariateGaussian 0 (1 : Matrix (Fin n) (Fin n) ℝ))).rank = n := by
    rw [hK, rank_one, Fintype.card_fin]
  refine ⟨hmem, hK, hr, fun hn x => ?_⟩
  rw [hr]
  exact lt_of_le_of_lt (rank_vecMulVec_le _ _) (by omega)

/-- `ch-gaussiennes.tex` v2 lines 56–64, Cholesky/`LU` reading. Every
symmetric real matrix with nonnegative spectrum is a covariance matrix; more
precisely it equals `A Aᵀ` with `A` lower triangular with nonnegative diagonal,
so that `K = L U` with `L = A` lower triangular and `U = Aᵀ` upper triangular
(an `LU` factorization), and the vector `A G` with `G` standard Gaussian has
covariance matrix `K`. The singular case is included. -/
theorem census_cholesky_lu_covariance {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ)
    (hsym : K.IsHermitian) (hspec : ∀ i, 0 ≤ hsym.eigenvalues i) :
    ∃ A : Matrix (Fin n) (Fin n) ℝ,
      (∀ i j, i < j → A i j = 0) ∧ (∀ i, 0 ≤ A i i) ∧
      (∀ i j, j < i → A.transpose i j = 0) ∧
      A * A.transpose = K ∧
      HasLaw (gaussianSimulationDraw 0 A) (multivariateGaussian 0 K)
        (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) ∧
      (∀ i j, covariance (fun z => gaussianSimulationDraw 0 A z i)
        (fun z => gaussianSimulationDraw 0 A z j)
        (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) = K i j) := by
  have hK : K.PosSemidef := hsym.posSemidef_iff_eigenvalues_nonneg.mpr hspec
  obtain ⟨-, -, -, -, -, -, htri, hdiag, hL, hX, hcov⟩ :=
    source_psd_covariance_realization K hK
  refine ⟨gaussianSimulationCholesky K, htri, hdiag, fun i j hij => ?_, hL, hX, hcov⟩
  rw [transpose_apply]
  exact htri j i hij

end ProSto.Gaussian
