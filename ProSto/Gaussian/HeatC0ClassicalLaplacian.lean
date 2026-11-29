import ProSto.Gaussian.HeatC0GeneratorGraph

/-! The classical half-Laplacian on a compactly supported C² test is an
actual C₀ function, not a supplied candidate generator value. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ZeroAtInfty ContDiff
noncomputable section
namespace ProSto.Gaussian

theorem heatC0_hessian_compact {n : ℕ} {f : HeatGeneratorSpace n → ℝ}
    (hf : HasCompactSupport f) : HasCompactSupport (sourceHeatHessian f) := by
  exact (hf.fderiv ℝ).fderiv ℝ

def heatC0SecondTest {n : ℕ} {f : HeatGeneratorSpace n → ℝ}
    (hf : SourceHeatTestCore n f) (z : HeatGeneratorSpace n) : HeatC0Space n where
  toFun x := sourceHeatHessian f x z z
  continuous_toFun := ((sourceHeatHessian_continuous hf.1).clm_apply continuous_const).clm_apply
    continuous_const
  zero_at_infty' := ((heatC0_hessian_compact hf.2).comp_left
    (g := fun B : HeatGeneratorSpace n →L[ℝ] HeatGeneratorSpace n →L[ℝ] ℝ => B z z)
    (by simp)).is_zero_at_infty

@[simp] theorem heatC0SecondTest_apply {n : ℕ} {f : HeatGeneratorSpace n → ℝ}
    (hf : SourceHeatTestCore n f) (z x : HeatGeneratorSpace n) :
    heatC0SecondTest hf z x = sourceHeatHessian f x z z := rfl

def heatC0ClassicalHalfLaplacian {n : ℕ} {f : HeatGeneratorSpace n → ℝ}
    (hf : SourceHeatTestCore n f) : HeatC0Space n :=
  (1/2:ℝ) • ∑ i : Fin n, heatC0SecondTest hf ((EuclideanSpace.basisFun (Fin n) ℝ) i)

theorem heatC0ClassicalHalfLaplacian_apply {n : ℕ} {f : HeatGeneratorSpace n → ℝ}
    (hf : SourceHeatTestCore n f) (x : HeatGeneratorSpace n) :
    heatC0ClassicalHalfLaplacian hf x = (1/2:ℝ)*sourceHeatTestLaplacian f x := by
  change heatC0Eval x ((1/2:ℝ) • ∑ i : Fin n,
    heatC0SecondTest hf ((EuclideanSpace.basisFun (Fin n) ℝ) i)) = _
  rw [map_smul,map_sum]
  rfl

theorem heatC0SecondTest_norm_bound {n : ℕ} {f : HeatGeneratorSpace n → ℝ}
    (hf : SourceHeatTestCore n f) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ x, ‖sourceHeatHessian f x‖ ≤ C) (z : HeatGeneratorSpace n) :
    ‖heatC0SecondTest hf z‖ ≤ C*‖z‖^2 :=
  heatC0_norm_le (by positivity) (fun x => sourceHeatHessian_apply_bound hC x z)

theorem HeatC0GeneratorHasValue.pointwise {n : ℕ} {f g : HeatC0Space n}
    (hg : HeatC0GeneratorHasValue f g) (x : HeatGeneratorSpace n) :
    Tendsto (fun t : ℝ≥0 => (sourceHeatTestAction n t f x-f x)/(t:ℝ))
      (𝓝[>] 0) (𝓝 (g x)) := by
  have hh := ((heatC0Eval x).continuous.tendsto g).comp hg
  simpa only [Function.comp_def,map_smul,map_sub,heatC0Eval_apply,
    heatC0Operator_apply,heatC0Action_apply,smul_eq_mul,div_eq_mul_inv,mul_comm] using hh

/-- Compatibility on the intersection with the full generator domain.
The stronger theorem that every classical-core test belongs to that domain
is a separate obligation requiring a uniform, rather than pointwise, limit. -/
theorem heatC0Generator_eq_classical {n : ℕ} {f g : HeatC0Space n}
    (hf : SourceHeatTestCore n (fun x => f x)) (hg : HeatC0GeneratorHasValue f g) :
    g = heatC0ClassicalHalfLaplacian hf := by
  apply ZeroAtInftyContinuousMap.ext
  intro x
  rw [heatC0ClassicalHalfLaplacian_apply]
  exact tendsto_nhds_unique (hg.pointwise x) (sourceHeatTestAction_generator hf x)

end ProSto.Gaussian
