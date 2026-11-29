import ProSto.Gaussian.SphereGaussianPolarIntegral
import Mathlib.MeasureTheory.Measure.WithDensity

/-! A normalized radial density has normalized surface measure as its actual
direction law. This is proved by the source's polar-coordinate calculation,
without assuming rotation-invariant-law uniqueness or the output law. -/
open MeasureTheory Metric Set
open scoped ENNReal
noncomputable section
namespace ProSto.Gaussian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- Uniform surface measure, regarded as a measure on the ambient space. -/
def sphereGaussianUnitSurfaceLaw (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    Measure E :=
  ((volume : Measure E).toSphere univ)⁻¹ •
    ((volume : Measure E).toSphere.map (Subtype.val : sphere (0 : E) 1 → E))

theorem sphereGaussian_radial_direction_law (f : ℝ → ℝ≥0∞) (hf : Measurable f)
    [IsProbabilityMeasure ((volume : Measure E).withDensity (fun x => f ‖x‖))] :
    ((volume : Measure E).withDensity (fun x => f ‖x‖)).map sphereGaussianDirection =
      sphereGaussianUnitSurfaceLaw E := by
  let M := (volume : Measure E).toSphere univ
  let I := ∫⁻ r : Ioi (0 : ℝ), f r ∂Measure.volumeIoiPow (Module.finrank ℝ E - 1)
  have hNorm : M * I = 1 := by
    have h := sphereGaussian_polar_lintegral f hf (fun _ : E => 1) measurable_const
    simp only [one_mul, lintegral_const, one_mul] at h
    have hm : (∫⁻ x : E, f ‖x‖ ∂volume) = 1 := by
      simpa only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] using
        (measure_univ : ((volume : Measure E).withDensity (fun x => f ‖x‖)) univ = 1)
    exact h.symm.trans hm
  have hI : I = M⁻¹ := ENNReal.eq_inv_of_mul_eq_one_left (mul_comm M I ▸ hNorm)
  apply Measure.ext_of_lintegral
  intro H hH
  rw [lintegral_map hH sphereGaussianDirection_measurable]
  rw [lintegral_withDensity_eq_lintegral_mul₀ (f := fun x : E => f ‖x‖)
    (g := fun x : E => H (sphereGaussianDirection x)) (by fun_prop)
    (show AEMeasurable (fun x : E => H (sphereGaussianDirection x)) volume from
      (hH.comp sphereGaussianDirection_measurable).aemeasurable)]
  have hpol := sphereGaussian_polar_lintegral f hf H hH
  simp only [Pi.mul_apply, mul_comm (f _) (H _)]
  rw [hpol]
  change (∫⁻ θ : sphere (0 : E) 1, H θ ∂(volume : Measure E).toSphere) * I = _
  rw [hI]
  simp only [sphereGaussianUnitSurfaceLaw, lintegral_smul_measure,
    lintegral_map hH measurable_subtype_coe, smul_eq_mul]
  exact mul_comm _ _

end ProSto.Gaussian
