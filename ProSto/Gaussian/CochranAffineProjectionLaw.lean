import ProSto.Gaussian.CochranAffineStandardization
import ProSto.Gaussian.CochranProjectionChiSquareLaw

/-!
# The centered, scaled projection chi-square law

Source: `ch-gaussiennes.tex:329–342`. This module composes the printed
translation/dilation with the standard-Gaussian projection result. It proves
the marginal chi-square claim for one orthogonal projection; independence of
the family of projected vectors is a separate theorem.
-/

open MeasureTheory ProbabilityTheory

namespace ProSto.Gaussian

/-- For `N(m, σ² I)`, the squared norm of one orthogonal projection of the
centered vector, divided by `σ²`, has the source chi-square law. -/
theorem multivariateGaussian_projection_centered_scaled_squaredNorm_law
    (d q : ℕ)
    (m : EuclideanSpace ℝ (Fin (d + q))) (σ : ℝ) (hσ : 0 < σ)
    (P : EuclideanSpace ℝ (Fin (d + q)) →L[ℝ]
      EuclideanSpace ℝ (Fin (d + q)))
    (hself : P.adjoint = P)
    (hidempotent : P.comp P = P)
    (hrank : Module.finrank ℝ (LinearMap.range P.toLinearMap) = d) :
    (multivariateGaussian m (σ ^ 2 • (1 : Matrix (Fin (d + q)) (Fin (d + q)) ℝ))).map
      (fun x => ‖P (x - m)‖ ^ 2 / σ ^ 2) = chiSquareLaw d := by
  let E := EuclideanSpace ℝ (Fin (d + q))
  let μ : Measure E :=
    multivariateGaussian m (σ ^ 2 • (1 : Matrix (Fin (d + q)) (Fin (d + q)) ℝ))
  let f : E → E := fun x => σ⁻¹ • (x - m)
  let g : E → ℝ := fun y => ‖P y‖ ^ 2
  have hstd : μ.map f = stdGaussian E := by
    simpa [μ, E] using multivariateGaussian_isotropic_standardize m σ hσ
  have hcomp : (fun x : E => ‖P (x - m)‖ ^ 2 / σ ^ 2) = g ∘ f := by
    funext x
    simp only [Function.comp_apply, g, f, map_smul, norm_smul]
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hσ)]
    field_simp
  rw [show (multivariateGaussian m
      (σ ^ 2 • (1 : Matrix (Fin (d + q)) (Fin (d + q)) ℝ))) = μ by rfl,
      hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), hstd]
  exact cochran_orthogonal_projection_squaredNorm_law d q P hself hidempotent hrank

end ProSto.Gaussian
