import Mathlib

/-!
# Mean and covariance under an affine transformation

Source: `ch-gaussiennes.tex`, theorem `vgcov`, point (i),
`ch-gaussiennes.tex:165–167`.

The source proof checks every linear form of `m' + A X`. The companion module
`AffineStability.lean` establishes Gaussianity of the affine image by those
linear tests. This file identifies its parameters directly from the definitions
of mean and covariance: the mean is `b + A μ[id]`, and its covariance bilinear
form evaluates at `(u,v)` as the original form at `(A†u,A†v)`, the operator
version of `A K Aᵀ`.

No Gaussian transformation theorem is used here; only the integral and
covariance change-of-variable identities are applied.
-/

open MeasureTheory ProbabilityTheory

namespace ProSto.Gaussian

/-- The mean of an affine image of a Gaussian measure is the affine image of
the original mean. -/
theorem mean_affine_map
    {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    [CompleteSpace E] [CompleteSpace F]
    [SecondCountableTopology E] [SecondCountableTopology F]
    {μ : Measure E} [IsGaussian μ]
    (A : E →L[ℝ] F) (b : F) :
    ∫ y, y ∂μ.map (fun x => b + A x) = b + A (∫ x, x ∂μ) := by
  have hμ_integrable : Integrable id μ := IsGaussian.integrable_id
  change (∫ y, id y ∂μ.map (fun x => b + A x)) = _
  rw [integral_map (by fun_prop) measurable_id.aestronglyMeasurable]
  change (∫ x, b + A x ∂μ) = b + A (∫ x, x ∂μ)
  calc
    (∫ x, b + A x ∂μ) = (∫ x, b ∂μ) + ∫ x, A x ∂μ :=
      integral_add (integrable_const b) (A.integrable_comp hμ_integrable)
    _ = b + A (∫ x, x ∂μ) := by
      rw [integral_const]
      have hA : (∫ x, A x ∂μ) = A (∫ x, x ∂μ) := by
        simpa only [Function.id_def] using A.integral_comp_comm hμ_integrable
      rw [hA]
      simp

/-- The covariance of an affine image is obtained by applying the original
covariance form to the adjoints of the two linear tests. This is the
operator-form identity `A K Aᵀ` from `ch-gaussiennes.tex:167`. -/
theorem covariance_affine_map
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] [CompleteSpace F]
    [SecondCountableTopology E] [SecondCountableTopology F]
    {μ : Measure E} [IsGaussian μ]
    (A : E →L[ℝ] F) (b : F) (u v : F) :
    covarianceBilin (μ.map (fun x => b + A x)) u v =
      covarianceBilin μ (A.adjoint u) (A.adjoint v) := by
  have hmap :
      μ.map (fun x => b + A x) = (μ.map A).map (fun y => b + y) := by
    calc
      μ.map (fun x => b + A x) = μ.map ((fun y => b + y) ∘ A) := by rfl
      _ = (μ.map A).map (fun y => b + y) := by
        symm
        exact Measure.map_map (by fun_prop) (by fun_prop)
  rw [hmap, covarianceBilin_map_const_add]
  rw [covarianceBilin_map IsGaussian.memLp_two_id A]

end ProSto.Gaussian
