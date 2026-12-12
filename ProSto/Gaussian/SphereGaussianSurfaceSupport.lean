import ProSto.Gaussian.SphereGaussianSurfaceLaw

/-! Surface support is derived from the actual Haar sphere construction.
This prevents the ambient-space formulation from silently weakening the
source's sphere-valued sampling statement. -/
open MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal
noncomputable section
namespace ProSto.Gaussian

theorem sphereGaussian_unit_surface_norm_ae
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    ∀ᵐ x ∂sphereGaussianUnitSurfaceLaw E, ‖x‖ = 1 := by
  unfold sphereGaussianUnitSurfaceLaw
  apply Measure.ae_smul_measure
  apply (ae_map_iff measurable_subtypeVal.aemeasurable
    (measurableSet_eq_fun measurable_norm measurable_const)).2
  exact Filter.Eventually.of_forall (fun θ => by simpa using θ.property)

theorem sphereGaussian_surface_norm_ae (n : ℕ) :
    ∀ᵐ x ∂sphereGaussianSurfaceLaw n, ‖x‖ = Real.sqrt n := by
  by_cases hn : n = 0
  · subst n
    simp [sphereGaussianSurfaceLaw]
  · rw [sphereGaussianSurfaceLaw, ite_eq_right hn]
    apply (ae_map_iff (show AEMeasurable
      (fun x : EuclideanSpace ℝ (Fin n) => Real.sqrt (n : ℝ) • x)
        (sphereGaussianUnitSurfaceLaw (EuclideanSpace ℝ (Fin n))) by fun_prop)
      (measurableSet_eq_fun measurable_norm measurable_const)).2
    filter_upwards [sphereGaussian_unit_surface_norm_ae (E := EuclideanSpace ℝ (Fin n))] with x hx
    simp [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), hx]

end ProSto.Gaussian
