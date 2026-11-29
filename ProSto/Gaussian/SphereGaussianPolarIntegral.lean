import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! The polar-coordinate calculation in the footnote at
ch-gaussiennes.tex:277–285. The direction is totalized by zero at zero; a
nontrivial Haar space assigns that exceptional point measure zero. -/
open MeasureTheory Metric Set
open scoped ENNReal
noncomputable section
namespace ProSto.Gaussian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

def sphereGaussianDirection (x : E) : E := ‖x‖⁻¹ • x

omit [Nontrivial E] in
theorem sphereGaussianDirection_measurable : Measurable (sphereGaussianDirection : E → E) := by
  unfold sphereGaussianDirection
  fun_prop

theorem sphereGaussian_polar_lintegral
    (f : ℝ → ℝ≥0∞) (hf : Measurable f) (H : E → ℝ≥0∞) (hH : Measurable H) :
    (∫⁻ x : E, H (sphereGaussianDirection x) * f ‖x‖ ∂volume) =
      (∫⁻ θ : sphere (0 : E) 1, H θ ∂(volume : Measure E).toSphere) *
        (∫⁻ r : Ioi (0 : ℝ), f r ∂Measure.volumeIoiPow (Module.finrank ℝ E - 1)) := by
  let F : sphere (0 : E) 1 × Ioi (0 : ℝ) → ℝ≥0∞ := fun p => H p.1 * f p.2
  have hF : Measurable F := by dsimp [F]; fun_prop
  calc
    _ = ∫⁻ x : ({0}ᶜ : Set E), H (sphereGaussianDirection x) * f ‖(x : E)‖
        ∂((volume : Measure E).comap (↑)) := by
      rw [lintegral_subtype_comap (measurableSet_singleton (0 : E)).compl
        (fun x : E => H (sphereGaussianDirection x) * f ‖x‖)]
      rw [Measure.restrict_eq_self_of_ae_mem (by simp [ae_iff])]
    _ = ∫⁻ p, F p ∂((volume : Measure E).toSphere.prod
        (Measure.volumeIoiPow (Module.finrank ℝ E - 1))) := by
      convert (volume : Measure E).measurePreserving_homeomorphUnitSphereProd.lintegral_comp hF
        using 1
      apply lintegral_congr
      intro x
      simp only [F, homeomorphUnitSphereProd_apply_fst_coe,
        homeomorphUnitSphereProd_apply_snd_coe, sphereGaussianDirection]
    _ = _ := lintegral_prod_mul (hH.comp measurable_subtype_coe).aemeasurable
      (hf.comp measurable_subtype_coe).aemeasurable

end ProSto.Gaussian
