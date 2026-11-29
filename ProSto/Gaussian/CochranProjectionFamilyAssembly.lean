import ProSto.Gaussian.CochranProjectionGaussian
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-!
# Independent projected pieces in the standard Gaussian case

Source: `ch-gaussiennes.tex`, proof of Cochran's theorem, lines 332–337.
After the source's translation and scaling reduction, this module assembles
the `vgcov` projection parameters with the joint-Gaussian uncorrelatedness
criterion. It proves independence and assembles the Gaussian law/parameters
of the projected pieces. The remaining chi-square norm calculation is not
replaced by the source's footnote argument.
-/

open MeasureTheory ProbabilityTheory

namespace ProSto.Gaussian

variable {κ ι : Type*} [Fintype κ] [Fintype ι]

/-- For pairwise orthogonal self-adjoint projections, the projected components
of a standard Gaussian are independent. The proof follows the source's
joint-Gaussian, block-diagonal covariance argument. -/
theorem cochran_standard_projection_family_independent
    (P : κ → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    (hself : ∀ k, (P k).adjoint = P k)
    (_hidempotent : ∀ k, (P k).comp (P k) = P k)
    (horth : ∀ i j, i ≠ j → (P i).comp (P j) = 0) :
    iIndepFun (fun k x => P k x) (stdGaussian (EuclideanSpace ℝ ι)) := by
  let μ : Measure (EuclideanSpace ℝ ι) := stdGaussian (EuclideanSpace ℝ ι)
  let L : EuclideanSpace ℝ ι →L[ℝ] (κ → EuclideanSpace ℝ ι) :=
    ContinuousLinearMap.pi fun k => P k
  have hZ : HasGaussianLaw id μ := IsGaussian.hasGaussianLaw_id
  have hJoint : HasGaussianLaw (fun x : EuclideanSpace ℝ ι => fun k => P k x) μ := by
    have h := hZ.map_of_measurable L (by fun_prop)
    change HasGaussianLaw (fun x : EuclideanSpace ℝ ι => L x) μ at h
    simpa [L] using h
  apply hJoint.iIndepFun_of_covariance_inner
  intro i j hij u v
  have hCovEq : covariance (fun x : EuclideanSpace ℝ ι => inner ℝ u (P i x))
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
    covarianceBilin μ (P i u) (P j v) = inner ℝ (P i u) (P j v) := by
      rw [show μ = stdGaussian (EuclideanSpace ℝ ι) by rfl,
        covarianceBilin_stdGaussian]
      exact innerSL_apply_apply (𝕜 := ℝ) (v := (P i) u) (w := (P j) v)
    _ = inner ℝ u (P i (P j v)) := by
      rw [real_inner_comm, ← ContinuousLinearMap.adjoint_inner_left,
        real_inner_comm, hself i]
    _ = 0 := by simp [hzero]

/-- The single projection law/parameter calculation used in Cochran's proof.
It is the `vgcov` consequence `P Pᵀ=P` already isolated in the previous
module. -/
theorem cochran_standard_projection_parameters
    (P : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    (hself : P.adjoint = P) (hidempotent : P.comp P = P) :
    HasGaussianLaw (fun x : EuclideanSpace ℝ ι => P x)
        (stdGaussian (EuclideanSpace ℝ ι)) ∧
      (∫ y, y ∂(stdGaussian (EuclideanSpace ℝ ι)).map P) = 0 ∧
      ∀ u v : EuclideanSpace ℝ ι,
        covarianceBilin ((stdGaussian (EuclideanSpace ℝ ι)).map P) u v =
          inner ℝ u (P v) :=
  cochran_projection_standardGaussian_parameters P hself hidempotent

end ProSto.Gaussian
