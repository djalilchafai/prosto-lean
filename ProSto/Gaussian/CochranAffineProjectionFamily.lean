import ProSto.Gaussian.CochranAffineProjectionLaw
import ProSto.Gaussian.VgcovAssembly
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-!
# Affine projection laws and independence in Cochran's theorem

Source: `ch-gaussiennes.tex:329–337`. This follows the printed proof: linear
images of the multivariate Gaussian are Gaussian; their means and covariances
are computed by `vgcov`; the joint image is Gaussian; and zero cross covariance
implies independence. The chi-square marginal is already established in
`CochranAffineProjectionLaw`.
-/

open MeasureTheory ProbabilityTheory
open scoped MatrixOrder

namespace ProSto.Gaussian

private theorem cochran_isotropic_covariance_psd
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : ℝ) : (σ ^ 2 • (1 : Matrix ι ι ℝ)).PosSemidef := by
  rw [show σ ^ 2 • (1 : Matrix ι ι ℝ) = Matrix.diagonal (fun _ : ι => σ ^ 2) by
    ext i j
    by_cases hij : i = j
    · subst j
      simp
    · simp [hij]]
  apply Matrix.PosSemidef.diagonal
  intro i
  positivity

private theorem cochran_multivariateGaussian_covariance
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) (σ : ℝ)
    (u v : EuclideanSpace ℝ ι) :
    covarianceBilin
      (multivariateGaussian m (σ ^ 2 • (1 : Matrix ι ι ℝ))) u v =
        σ ^ 2 * inner ℝ u v := by
  rw [covarianceBilin_multivariateGaussian (cochran_isotropic_covariance_psd σ)]
  rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
    EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct_comm, mul_comm]

/-- The affine projection parameters in the source theorem: a linear image of
`N(m,σ²I)` is Gaussian, with mean `Pm` and covariance bilinear form
`(u,v) ↦ σ² ⟪u,Pv⟫`. -/
theorem cochran_affine_projection_parameters
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) (σ : ℝ)
    (P : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    (hself : P.adjoint = P) (hidempotent : P.comp P = P) :
    HasGaussianLaw (fun x : EuclideanSpace ℝ ι => P x)
      (multivariateGaussian m (σ ^ 2 • (1 : Matrix ι ι ℝ))) ∧
    (∫ y, y ∂(multivariateGaussian m
      (σ ^ 2 • (1 : Matrix ι ι ℝ))).map P) = P m ∧
    ∀ u v : EuclideanSpace ℝ ι,
      covarianceBilin ((multivariateGaussian m
        (σ ^ 2 • (1 : Matrix ι ι ℝ))).map P) u v =
          σ ^ 2 * inner ℝ u (P v) := by
  let μ : Measure (EuclideanSpace ℝ ι) :=
    multivariateGaussian m (σ ^ 2 • (1 : Matrix ι ι ℝ))
  have hZ : HasGaussianLaw id μ := IsGaussian.hasGaussianLaw_id
  have hMean : ∫ x, x ∂μ = m := by
    change ∫ x, x ∂multivariateGaussian m
      (σ ^ 2 • (1 : Matrix ι ι ℝ)) = m
    exact integral_id_multivariateGaussian
  have hAffine := vgcov_affine_parameters hZ P 0
  refine ⟨?_, ?_, ?_⟩
  · simpa [μ] using hAffine.1
  · have hm := hAffine.2.1
    rw [Measure.map_id] at hm
    rw [hMean] at hm
    simpa [μ, zero_add] using hm
  · intro u v
    have hcov := hAffine.2.2 u v
    simp only [zero_add, id_eq] at hcov
    rw [Measure.map_id] at hcov
    rw [hself] at hcov
    change covarianceBilin (μ.map P) u v =
      covarianceBilin μ (P u) (P v) at hcov
    rw [cochran_multivariateGaussian_covariance] at hcov
    have hcov' : covarianceBilin (μ.map P) u v =
        σ ^ 2 * inner ℝ (P u) (P v) := by simpa [μ] using hcov
    calc
      covarianceBilin (μ.map P) u v =
          σ ^ 2 * inner ℝ (P u) (P v) := hcov'
      _ = σ ^ 2 * inner ℝ u (P (P v)) := by
        congr 1
        rw [real_inner_comm, ← ContinuousLinearMap.adjoint_inner_left,
          real_inner_comm, hself]
      _ = σ ^ 2 * inner ℝ u (P v) := by
        rw [show P (P v) = (P.comp P) v by rfl, hidempotent]

/-- For pairwise orthogonal projections, the projected vectors of
`N(m,σ²I)` are independent. The proof follows the source's joint-Gaussian
criterion: the tuple is a linear image of the Gaussian input, and all
cross-covariances vanish because `PᵢPⱼ=0`. -/
theorem cochran_affine_projection_family_independent
    {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) (σ : ℝ)
    (P : κ → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    (hself : ∀ k, (P k).adjoint = P k)
    (horth : ∀ i j, i ≠ j → (P i).comp (P j) = 0) :
    iIndepFun (fun k x => P k x)
      (multivariateGaussian m (σ ^ 2 • (1 : Matrix ι ι ℝ))) := by
  let μ : Measure (EuclideanSpace ℝ ι) :=
    multivariateGaussian m (σ ^ 2 • (1 : Matrix ι ι ℝ))
  let L : EuclideanSpace ℝ ι →L[ℝ] (κ → EuclideanSpace ℝ ι) :=
    ContinuousLinearMap.pi fun k => P k
  have hZ : HasGaussianLaw id μ := IsGaussian.hasGaussianLaw_id
  have hJoint : HasGaussianLaw (fun x : EuclideanSpace ℝ ι => fun k => P k x) μ := by
    have h := hZ.map_of_measurable L (by fun_prop)
    change HasGaussianLaw (fun x : EuclideanSpace ℝ ι => L x) μ at h
    simpa [L] using h
  apply hJoint.iIndepFun_of_covariance_inner
  intro i j hij u v
  have hCovEq :
      covariance (fun x : EuclideanSpace ℝ ι => inner ℝ u (P i x))
        (fun x => inner ℝ v (P j x)) μ =
      covarianceBilin μ ((P i).adjoint u) ((P j).adjoint v) := by
    rw [show (fun x : EuclideanSpace ℝ ι => inner ℝ u (P i x)) =
        fun x => inner ℝ ((P i).adjoint u) x by
          funext x
          exact (ContinuousLinearMap.adjoint_inner_left _ _ _).symm,
      show (fun x : EuclideanSpace ℝ ι => inner ℝ v (P j x)) =
        fun x => inner ℝ ((P j).adjoint v) x by
          funext x
          exact (ContinuousLinearMap.adjoint_inner_left _ _ _).symm]
    rw [← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id]
  rw [hself i, hself j] at hCovEq
  rw [hCovEq]
  have hzero : (P i) ((P j) v) = 0 := by
    have h := congrArg (fun Q : _ →L[ℝ] _ => Q v) (horth i j hij)
    simpa using h
  calc
    covarianceBilin μ (P i u) (P j v) =
        σ ^ 2 * inner ℝ (P i u) (P j v) := by
          exact cochran_multivariateGaussian_covariance m σ _ _
    _ = σ ^ 2 * inner ℝ u (P i (P j v)) := by
          congr 1
          rw [real_inner_comm, ← ContinuousLinearMap.adjoint_inner_left,
            real_inner_comm, hself i]
    _ = 0 := by simp [hzero]

end ProSto.Gaussian
