import ProSto.Gaussian.CochranAffineStandardization
import ProSto.Gaussian.CochranProjectionChiSquareFinN

/-!
# Affine chi-square law in a common `Fin n` ambient space

This is the finite-coordinate adapter for the source studentized projection
claim. The explicit equality `d+q=n` transports the previously proved
`Fin (d+q)` law to the common ambient coordinates.
-/

open MeasureTheory ProbabilityTheory

namespace ProSto.Gaussian

/-- For an orthogonal projection of rank `d` on a common `Fin n` ambient
space, the centered squared norm under `N(m,σ²I)`, divided by `σ²`, has law
`χ²(d)`. -/
theorem multivariateGaussian_projection_centered_scaled_squaredNorm_law_of_finCongr
    (d q n : ℕ) (hsize : d + q = n)
    (m : EuclideanSpace ℝ (Fin n)) (σ : ℝ) (hσ : 0 < σ)
    (P : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hself : P.adjoint = P)
    (hidempotent : P.comp P = P)
    (hrank : Module.finrank ℝ (LinearMap.range P.toLinearMap) = d) :
    (multivariateGaussian m (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))).map
      (fun x => ‖P (x - m)‖ ^ 2 / σ ^ 2) = chiSquareLaw d := by
  let E := EuclideanSpace ℝ (Fin n)
  let μ : Measure E := multivariateGaussian m (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))
  let f : E → E := fun x => σ⁻¹ • (x - m)
  have hstd : μ.map f = stdGaussian E := by
    simpa [μ, E] using multivariateGaussian_isotropic_standardize m σ hσ
  have hcomp : (fun x : E => ‖P (x - m)‖ ^ 2 / σ ^ 2) =
      (fun y => ‖P y‖ ^ 2) ∘ f := by
    funext x
    simp only [Function.comp_apply, f, map_smul, norm_smul]
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hσ)]
    field_simp
  rw [show (multivariateGaussian m (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))) = μ by rfl,
    hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), hstd]
  exact cochran_standard_projection_squaredNorm_law_of_finCongr d q n hsize
    P hself hidempotent hrank

end ProSto.Gaussian
