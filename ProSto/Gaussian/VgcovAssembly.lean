import ProSto.Gaussian.AffineStability
import ProSto.Gaussian.AffineParameters
import ProSto.Gaussian.DiagonalCharacteristicIndependence
import ProSto.Gaussian.IndependenceImpliesUncorrelated

/-!
# Assembly of the active theorem `vgcov`

This file assembles results proved in their own modules and records the exact
remaining scope of the source theorem. Its statements are in the Banach space
language used by Mathlib; in particular they do not claim a formalization of
all the finite-dimensional matrix notation in the lecture notes.
-/

open MeasureTheory ProbabilityTheory

namespace ProSto.Gaussian

/-- The affine part of `vgcov` (i), with both parameters identified. The mean
is stated as a Bochner integral and the covariance in its bilinear/operator
form, which is the coordinate-free meaning of `A K Aᵀ` in the notes.

Source: `ch-gaussiennes.tex`, theorem `vgcov` (i), lines 165–167. -/
theorem vgcov_affine_parameters
    {Ω E F : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [CompleteSpace E]
    [SecondCountableTopology E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] [CompleteSpace F]
    [SecondCountableTopology F]
    {P : Measure Ω} {X : Ω → E} (hX : HasGaussianLaw X P)
    (A : E →L[ℝ] F) (b : F) :
    HasGaussianLaw (fun ω ↦ b + A (X ω)) P ∧
      (∫ y, y ∂(P.map (fun ω ↦ b + A (X ω)))) =
        b + A (∫ x, x ∂(P.map X)) ∧
      (∀ u v : F,
        covarianceBilin (P.map (fun ω ↦ b + A (X ω))) u v =
          covarianceBilin (P.map X) (A.adjoint u) (A.adjoint v)) := by
  let μ : Measure E := P.map X
  have hμ : IsGaussian μ := hX.isGaussian_map
  have hmap : P.map (fun ω ↦ b + A (X ω)) = μ.map (fun x ↦ b + A x) := by
    dsimp [μ]
    exact (AEMeasurable.map_map_of_aemeasurable
      (by fun_prop : AEMeasurable (fun x : E ↦ b + A x) (P.map X))
      hX.aemeasurable).symm
  refine ⟨affine_image_hasGaussianLaw hX A b, ?_, ?_⟩
  · rw [hmap]
    exact mean_affine_map A b
  · intro u v
    rw [hmap]
    exact covariance_affine_map A b u v

end ProSto.Gaussian
