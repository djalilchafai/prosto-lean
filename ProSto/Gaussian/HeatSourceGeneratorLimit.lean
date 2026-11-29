import ProSto.Gaussian.HeatSourceGeneratorTaylor
import ProSto.Gaussian.HeatSourceGeneratorAction

/-! Dominated convergence of the actual heat action difference quotient. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal
noncomputable section
namespace ProSto.Gaussian

theorem sourceHeatTaylorRemainder_scaled {n : ℕ} (f : HeatGeneratorSpace n → ℝ)
    (x z : HeatGeneratorSpace n) (a : ℝ) :
    sourceHeatTaylorRemainder f x (a • z) (a • z) =
      a^2 * sourceHeatTaylorRemainder f x (a • z) z := by
  unfold sourceHeatTaylorRemainder
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro s hs
  simp only [map_smul,smul_apply,smul_eq_mul]
  ring

theorem sourceHeatTaylorRemainder_gaussian_integrable {n : ℕ}
    {f : HeatGeneratorSpace n → ℝ} (hf : SourceHeatTestCore n f)
    (x : HeatGeneratorSpace n) (t : ℝ≥0) :
    Integrable (fun z => sourceHeatTaylorRemainder f x (Real.sqrt (t:ℝ) • z) z)
      (stdGaussian _) := by
  obtain ⟨C,hC0,hC⟩ := sourceHeatHessian_bounded hf
  apply ((sourceHeatGaussian_norm_sq_integrable n).const_mul C).mono'
  · have hc : Continuous (fun z : HeatGeneratorSpace n => (Real.sqrt (t:ℝ) • z,z)) := by
      fun_prop
    exact ((sourceHeatTaylorRemainder_continuous hf.1 x).comp hc).aestronglyMeasurable
  · exact .of_forall fun z => sourceHeatTaylorRemainder_bound hC0 hC x _ z

theorem sourceHeatTestAction_difference_quotient {n : ℕ}
    {f : HeatGeneratorSpace n → ℝ} (hf : SourceHeatTestCore n f)
    (x : HeatGeneratorSpace n) (t : ℝ≥0) (ht : t ≠ 0) :
    (sourceHeatTestAction n t f x - f x)/(t:ℝ) =
      ∫ z, sourceHeatTaylorRemainder f x (Real.sqrt (t:ℝ) • z) z ∂stdGaussian _ := by
  have hlin : Integrable (fun z => fderiv ℝ f x z) (stdGaussian _) :=
    (fderiv ℝ f x).integrable_comp IsGaussian.integrable_id
  have hr := sourceHeatTaylorRemainder_gaussian_integrable hf x t
  have he (z : HeatGeneratorSpace n) :
      f (x+Real.sqrt (t:ℝ) • z) = f x +
        Real.sqrt (t:ℝ) * fderiv ℝ f x z +
        (t:ℝ)*sourceHeatTaylorRemainder f x (Real.sqrt (t:ℝ) • z) z := by
    rw [sourceHeatTaylor_identity hf.1,sourceHeatTaylorRemainder_scaled]
    simp [Real.sq_sqrt t.coe_nonneg]
  rw [sourceHeatTestAction_scaled n t hf.1.continuous x]
  simp_rw [he]
  rw [integral_add (f := fun z : HeatGeneratorSpace n => f x+Real.sqrt (t:ℝ)*fderiv ℝ f x z)
    (g := fun z => (t:ℝ)*sourceHeatTaylorRemainder f x (Real.sqrt (t:ℝ) • z) z)
    ((integrable_const (f x)).add (hlin.const_mul _)) (hr.const_mul _),
    integral_add (f := fun _ : HeatGeneratorSpace n => f x)
      (g := fun z => Real.sqrt (t:ℝ)*fderiv ℝ f x z)
      (integrable_const _) (hlin.const_mul _),integral_const_mul,
    integral_const_mul,integral_strongDual_stdGaussian]
  have ht' : (t:ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr ht
  simp [ht']

theorem sourceHeatTestAction_generator {n : ℕ}
    {f : HeatGeneratorSpace n → ℝ} (hf : SourceHeatTestCore n f)
    (x : HeatGeneratorSpace n) :
    Tendsto (fun t : ℝ≥0 => (sourceHeatTestAction n t f x-f x)/(t:ℝ))
      (𝓝[>] 0) (𝓝 ((1/2:ℝ)*sourceHeatTestLaplacian f x)) := by
  obtain ⟨C,hC0,hC⟩ := sourceHeatHessian_bounded hf
  have hcont := sourceHeatTaylorRemainder_continuous hf.1 x
  have hpoint (z : HeatGeneratorSpace n) :
      Tendsto (fun t : ℝ≥0 => sourceHeatTaylorRemainder f x (Real.sqrt (t:ℝ) • z) z)
        (𝓝[>] 0) (𝓝 ((1/2:ℝ)*sourceHeatHessian f x z z)) := by
    have hs : Tendsto (fun t : ℝ≥0 => Real.sqrt (t:ℝ)) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ≥0 => Real.sqrt (t:ℝ)) := by fun_prop
      simpa only [NNReal.coe_zero,Real.sqrt_zero] using
        (hc.tendsto (0:ℝ≥0)).mono_left nhdsWithin_le_nhds
    have hp : Tendsto (fun t : ℝ≥0 => (Real.sqrt (t:ℝ) • z,z))
        (𝓝[>] 0) (𝓝 ((0 : HeatGeneratorSpace n),z)) := by
      simpa using (hs.smul_const z).prodMk_nhds (tendsto_const_nhds (x := z))
    have hh := (hcont.tendsto ((0 : HeatGeneratorSpace n),z)).comp hp
    dsimp only [Function.comp_def] at hh
    rw [sourceHeatTaylorRemainder_zero] at hh
    exact hh

  have hd := tendsto_integral_filter_of_dominated_convergence
    (μ := stdGaussian (HeatGeneratorSpace n))
    (F := fun t : ℝ≥0 => fun z => sourceHeatTaylorRemainder f x (Real.sqrt (t:ℝ) • z) z)
    (f := fun z => (1/2:ℝ)*sourceHeatHessian f x z z)
    (l := 𝓝[>] 0) (fun z => C*‖z‖^2)
    (.of_forall fun t => (sourceHeatTaylorRemainder_gaussian_integrable hf x t).1)
    (.of_forall fun t => .of_forall fun z => sourceHeatTaylorRemainder_bound hC0 hC x _ z)
    ((sourceHeatGaussian_norm_sq_integrable n).const_mul C)
    (.of_forall hpoint)
  have hv : (∫ z, (1/2:ℝ)*sourceHeatHessian f x z z ∂stdGaussian _) =
      (1/2:ℝ)*sourceHeatTestLaplacian f x := by
    rw [integral_const_mul,sourceHeatGaussian_quadratic_integral]
    rfl
  rw [hv] at hd
  apply hd.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (sourceHeatTestAction_difference_quotient hf x t (ne_of_gt ht)).symm

end ProSto.Gaussian
