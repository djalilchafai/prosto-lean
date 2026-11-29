import ProSto.Gaussian.HeatC0TaylorRemainder

/-! Uniform C₀ generator convergence on the actual compactly supported C² core. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ZeroAtInfty ContDiff
noncomputable section
namespace ProSto.Gaussian

theorem heatC0TaylorRemainder_zero_integral {n : ℕ} {f : HeatGeneratorSpace n → ℝ}
    (hf : SourceHeatTestCore n f) :
    (∫ z, heatC0TaylorRemainder hf 0 z ∂stdGaussian (HeatGeneratorSpace n)) =
      heatC0ClassicalHalfLaplacian hf := by
  apply ZeroAtInftyContinuousMap.ext
  intro x
  have he := (heatC0Eval x).integral_comp_comm (heatC0TaylorRemainder_integrable hf 0)
  change heatC0Eval x (∫ z, heatC0TaylorRemainder hf 0 z ∂stdGaussian _) = _
  rw [← he,heatC0ClassicalHalfLaplacian_apply]
  simp only [heatC0Eval_apply,heatC0TaylorRemainder_apply,NNReal.coe_zero,Real.sqrt_zero,
    zero_smul,sourceHeatTaylorRemainder_zero]
  rw [integral_const_mul,sourceHeatGaussian_quadratic_integral]
  rfl

theorem heatC0_difference_quotient_integral {n : ℕ} {f : HeatC0Space n}
    (hf : SourceHeatTestCore n (fun x => f x)) (t : ℝ≥0) (ht : t ≠ 0) :
    (t:ℝ)⁻¹ • (heatC0Operator n t f-f) =
      ∫ z, heatC0TaylorRemainder hf t z ∂stdGaussian (HeatGeneratorSpace n) := by
  apply ZeroAtInftyContinuousMap.ext
  intro x
  have he := (heatC0Eval x).integral_comp_comm (heatC0TaylorRemainder_integrable hf t)
  change (t:ℝ)⁻¹*(heatC0Operator n t f x-f x) =
    heatC0Eval x (∫ z, heatC0TaylorRemainder hf t z ∂stdGaussian _)
  rw [← he]
  simp only [heatC0Eval_apply,heatC0TaylorRemainder_apply,heatC0Operator_apply,heatC0Action_apply]
  rw [mul_comm,← div_eq_mul_inv]
  exact sourceHeatTestAction_difference_quotient hf x t ht

theorem heatC0Generator_classical_core {n : ℕ} {f : HeatC0Space n}
    (hf : SourceHeatTestCore n (fun x => f x)) :
    HeatC0GeneratorHasValue f (heatC0ClassicalHalfLaplacian hf) := by
  obtain ⟨C,hC0,hC⟩ := sourceHeatHessian_bounded hf
  have hc := heatC0TaylorRemainder_continuous hf
  have hpoint (z : HeatGeneratorSpace n) :
      Tendsto (fun t : ℝ≥0 => heatC0TaylorRemainder hf t z) (𝓝[>] 0)
        (𝓝 (heatC0TaylorRemainder hf 0 z)) := by
    have hp : Tendsto (fun t : ℝ≥0 => (t,z)) (𝓝[>] 0) (𝓝 ((0:ℝ≥0),z)) :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds
    have hh := (hc.tendsto ((0:ℝ≥0),z)).comp hp
    exact hh
  have hd := tendsto_integral_filter_of_dominated_convergence
    (μ := stdGaussian (HeatGeneratorSpace n)) (l := 𝓝[>] (0:ℝ≥0))
    (F := fun t : ℝ≥0 => heatC0TaylorRemainder hf t)
    (f := heatC0TaylorRemainder hf 0) (fun z => C*‖z‖^2)
    (.of_forall fun t => (heatC0TaylorRemainder_integrable hf t).1)
    (.of_forall fun t => .of_forall fun z => heatC0TaylorRemainder_bound hf hC0 hC t z)
    ((sourceHeatGaussian_norm_sq_integrable n).const_mul C) (.of_forall hpoint)
  rw [heatC0TaylorRemainder_zero_integral] at hd
  apply hd.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (heatC0_difference_quotient_integral hf t (ne_of_gt ht)).symm

theorem heatC0ClassicalCoreGraph_subset_generatorGraph (n : ℕ) :
    heatC0ClassicalCoreGraph n ⊆ (heatC0GeneratorGraph n : Set _) := by
  rintro ⟨f,g⟩ ⟨hf,hcompact,hg⟩
  have hcore := sourceHeatTestCore_of_smooth hf hcompact
  have he : g = heatC0ClassicalHalfLaplacian hcore := by
    apply ZeroAtInftyContinuousMap.ext
    intro x
    exact (hg x).trans (heatC0ClassicalHalfLaplacian_apply hcore x).symm
  change HeatC0GeneratorHasValue f g
  rw [he]
  exact heatC0Generator_classical_core hcore

end ProSto.Gaussian
