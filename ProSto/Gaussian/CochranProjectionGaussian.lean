import ProSto.Gaussian.VgcovAssembly
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# The projection covariance calculation in Cochran's theorem

Source: `ch-gaussiennes.tex`, proof of Cochran's theorem, lines 332–334.
After the source's translation and scaling reduction to a standard centered
Gaussian, this file applies `vgcov` to the linear image under an orthogonal
projection and simplifies its covariance using self-adjointness and
idempotence. The statement is in the continuous bilinear covariance form on
`EuclideanSpace`, which is the coordinate-free form of the source matrix
identity `P Pᵀ = P`. It proves only this distribution-parameter substep, not
the independence or chi-square conclusions of Cochran's theorem.
-/

open MeasureTheory ProbabilityTheory

namespace ProSto.Gaussian

variable {ι : Type*} [Fintype ι]

/-- For the centered standard Gaussian, an orthogonal projection has mean zero
and covariance bilinear form `(u,v) ↦ ⟪u,Pv⟫`. This is the `P Pᵀ=P` step in
the source proof of Cochran's theorem, obtained through the affine `vgcov`
identity. -/
theorem cochran_projection_standardGaussian_parameters
    (P : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    (hself : P.adjoint = P) (hidempotent : P.comp P = P) :
    HasGaussianLaw (fun x : EuclideanSpace ℝ ι => P x) (stdGaussian (EuclideanSpace ℝ ι)) ∧
      (∫ y, y ∂(stdGaussian (EuclideanSpace ℝ ι)).map P) = 0 ∧
      ∀ u v : EuclideanSpace ℝ ι,
        covarianceBilin ((stdGaussian (EuclideanSpace ℝ ι)).map P) u v =
          inner ℝ u (P v) := by
  let μ : Measure (EuclideanSpace ℝ ι) := stdGaussian (EuclideanSpace ℝ ι)
  have hZ : HasGaussianLaw id μ := IsGaussian.hasGaussianLaw_id
  have hAffine := vgcov_affine_parameters hZ P 0
  refine ⟨?_, ?_, ?_⟩
  · simpa [μ] using hAffine.1
  · simpa [μ, zero_add, integral_id_stdGaussian] using hAffine.2.1
  · intro u v
    have hcov := hAffine.2.2 u v
    simp only [zero_add, id_eq] at hcov
    rw [hself] at hcov
    change covarianceBilin (μ.map P) u v =
      covarianceBilin (μ.map id) (P u) (P v) at hcov
    simp only [μ, Measure.map_id, covarianceBilin_stdGaussian] at hcov
    change covarianceBilin ((stdGaussian (EuclideanSpace ℝ ι)).map P) u v =
      inner ℝ (P u) (P v) at hcov
    have hcov' : covarianceBilin (μ.map P) u v =
        inner ℝ (P u) (P v) := by
      simpa [μ, Measure.map_id] using hcov
    calc
      covarianceBilin (μ.map P) u v = inner ℝ (P u) (P v) := hcov'
      _ = inner ℝ u (P.adjoint (P v)) := by
        rw [real_inner_comm, ← ContinuousLinearMap.adjoint_inner_left,
          real_inner_comm]
      _ = inner ℝ u (P (P v)) := by rw [hself]
      _ = inner ℝ u (P v) := by
        rw [show P (P v) = (P.comp P) v by rfl, hidempotent]

end ProSto.Gaussian
