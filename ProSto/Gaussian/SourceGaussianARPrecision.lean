import ProSto.Gaussian.SourceGaussianARInnovationMatrix
import ProSto.Gaussian.GaussianSimulationSourceLaw
import ProSto.Gaussian.GaussianCovarianceMatrixConstruction

/-! The finite-dimensional AR(1) law and its tridiagonal precision matrix,
`ch-gaussiennes.tex`, lines 871–873. -/

open MeasureTheory ProbabilityTheory
open scoped Matrix MatrixOrder

namespace ProSto.Gaussian

/-- Each column of T is supported on its own row and the following row.
Columns separated by more than one step give zero in their Gram matrix. -/
theorem gaussianAR_gram_tridiagonal (θ : ℝ) (n : ℕ) (i j : Fin (n + 1))
    (h : i.val + 1 < j.val ∨ j.val + 1 < i.val) :
    let T := gaussianARInnovationMatrix θ n
    (T.transpose * T) i j = 0 := by
  dsimp only
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  change gaussianARInnovationMatrix θ n k i * gaussianARInnovationMatrix θ n k j = 0
  by_cases hi : i = k ∨ i.val + 1 = k.val
  · have h₁ : j ≠ k := by rintro rfl; rcases hi with (rfl | hi) <;> omega
    have h₂ : j.val + 1 ≠ k.val := by rcases hi with (rfl | hi) <;> omega
    simp [gaussianARInnovationMatrix, h₁, h₂]
  · push Not at hi
    simp [gaussianARInnovationMatrix, hi.1, hi.2]

/-- Starting with the actual independent standard normal innovations and an
almost-sure recursion, the observed prefix has covariance (TᵀT)⁻¹ and its
actual covariance matrix has inverse TᵀT. -/
theorem gaussianAR_observation_law_and_precision
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (θ : ℝ) (X ε : ℕ → Ω → ℝ) (hi : iIndepFun ε P)
    (hε : ∀ k, HasLaw (ε k) (gaussianReal 0 1) P)
    (h0 : X 0 =ᵐ[P] ε 0) (hstep : ∀ k, ∀ᵐ ω ∂P, X (k + 1) ω = θ * X k ω + ε (k + 1) ω)
    (n : ℕ) :
    let T := gaussianARInnovationMatrix θ n
    let Y := fun ω => WithLp.toLp 2 (fun i : Fin (n + 1) => X i.val ω)
    HasLaw Y (multivariateGaussian 0 (T.transpose * T)⁻¹) P ∧
      (gaussianCovarianceMatrix (P.map Y))⁻¹ = T.transpose * T := by
  let T := gaussianARInnovationMatrix θ n
  let Y := fun ω => WithLp.toLp 2 (fun i : Fin (n + 1) => X i.val ω)
  have hdet : T.det = 1 := (gaussianARInnovationMatrix_triangular_det θ n).2
  have hu : IsUnit T.det := hdet ▸ isUnit_one
  have hG := gaussianSimulationDraw_hasLaw P (fun i : Fin (n + 1) => ε i.val)
    (hi.precomp Fin.val_injective) (fun i => hε i.val) 0 T⁻¹
  have hY : HasLaw Y (multivariateGaussian 0 (T⁻¹ * T⁻¹.transpose)) P := by
    apply hG.congr
    filter_upwards [gaussianAR_innovations_eq_matrix_mulVec_ae P θ X ε h0 hstep] with ω hω
    have he := hω n
    change (fun i : Fin (n + 1) => ε i.val ω) = T *ᵥ (fun j => X j.val ω) at he
    simp only [gaussianSimulationDraw, zero_add]
    apply WithLp.ofLp_injective 2
    change (fun i : Fin (n + 1) => X i.val ω) =
      (matrixEuclideanMap T⁻¹ (WithLp.toLp 2 (fun i => ε i.val ω))).ofLp
    rw [matrixEuclideanMap_apply_ofLp, WithLp.ofLp_toLp, he, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]
  have hcov : (T.transpose * T)⁻¹ = T⁻¹ * T⁻¹.transpose := by
    rw [Matrix.mul_inv_rev, Matrix.transpose_nonsing_inv]
  have hpsd : (T⁻¹ * T⁻¹.transpose).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose T⁻¹
  have hc : gaussianCovarianceMatrix (P.map Y) = T⁻¹ * T⁻¹.transpose := by
    rw [hY.map_eq]
    ext i j
    rw [gaussianCovarianceMatrix_entry, covariance_eval_multivariateGaussian hpsd]
  refine ⟨hcov ▸ hY, ?_⟩
  change (gaussianCovarianceMatrix (P.map Y))⁻¹ = T.transpose * T
  rw [hc, ← hcov, Matrix.nonsing_inv_nonsing_inv]
  simp [Matrix.det_mul, hdet]

end ProSto.Gaussian
