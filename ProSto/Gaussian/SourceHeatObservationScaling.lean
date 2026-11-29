import ProSto.Gaussian.HeatSourceScaling
import Mathlib.Probability.IdentDistrib

/-! The scaling argument for bounded continuous tests in
`ch-gaussiennes.tex`, lines 518–525. -/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology BoundedContinuousFunction

namespace ProSto.Gaussian

variable {n : ℕ} {Ω : ℝ≥0 → Type*} [∀ t, MeasurableSpace (Ω t)]
    {P : (t : ℝ≥0) → Measure (Ω t)} {Z : (t : ℝ≥0) → Ω t → EuclideanSpace ℝ (Fin n)}

/-- The time-`t` observation and the dilation of the original time-one
observation have the same law, including at time zero. -/
theorem heat_observation_identDistrib_scaled_one
    (hZ : ∀ t, HasLaw (Z t) (multivariateGaussian 0
      ((t : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))) (P t)) (t : ℝ≥0) :
    IdentDistrib (Z t) (fun ω => Real.sqrt (t : ℝ) • Z 1 ω) (P t) (P 1) := by
  have h1 : HasLaw (Z 1) (stdGaussian (EuclideanSpace ℝ (Fin n))) (P 1) := by
    simpa only [NNReal.coe_one, one_smul, multivariateGaussian_zero_one] using hZ 1
  apply (hZ t).identDistrib
  rw [← sourceHeatLaw_eq_multivariateGaussian]
  exact (hasLaw_map (show Measurable (fun x : EuclideanSpace ℝ (Fin n) =>
    Real.sqrt (t : ℝ) • x) by fun_prop).aemeasurable).comp h1

/-- The expectation identity and small-time limit for every bounded continuous
test. Dominated convergence applies on the single observation space at time one. -/
theorem heat_observation_scaling_test_limit
    (hZ : ∀ t, HasLaw (Z t) (multivariateGaussian 0
      ((t : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))) (P t))
    (f : EuclideanSpace ℝ (Fin n) →ᵇ ℝ) :
    (∀ t, (∫ ω, f (Z t ω) ∂P t) = ∫ ω, f (Real.sqrt (t : ℝ) • Z 1 ω) ∂P 1) ∧
    Tendsto (fun t => ∫ ω, f (Z t ω) ∂P t) (𝓝 0) (𝓝 (f 0)) ∧
    f 0 = ∫ x, f x ∂Measure.dirac 0 := by
  have heq (t : ℝ≥0) : (∫ ω, f (Z t ω) ∂P t) =
      ∫ ω, f (Real.sqrt (t : ℝ) • Z 1 ω) ∂P 1 := ((heat_observation_identDistrib_scaled_one hZ t).comp
    f.continuous.measurable).integral_eq
  refine ⟨heq, ?_, by simp⟩
  have : IsProbabilityMeasure (P 1) := (hZ 1).isProbabilityMeasure
  have hscale (ω : Ω 1) : Tendsto (fun t : ℝ≥0 => Real.sqrt (t : ℝ) • Z 1 ω)
      (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ≥0 => Real.sqrt (t : ℝ) • Z 1 ω) := by fun_prop
    simpa using hc.tendsto 0
  have hlim := tendsto_integral_filter_of_dominated_convergence (μ := P 1)
    (l := 𝓝 (0 : ℝ≥0)) (F := fun t ω => f (Real.sqrt (t : ℝ) • Z 1 ω))
    (f := fun _ => f 0) (fun _ => ‖f‖)
    (Eventually.of_forall fun t => (f.continuous.measurable.comp_aemeasurable
      ((hZ 1).aemeasurable.const_smul (Real.sqrt (t : ℝ)))).aestronglyMeasurable)
    (Eventually.of_forall fun t => Eventually.of_forall fun ω => f.norm_coe_le_norm _)
    (integrable_const _) (Eventually.of_forall fun ω => f.continuous.continuousAt.tendsto.comp (hscale ω))
  simpa only [integral_const, probReal_univ, one_smul] using
    hlim.congr' (Eventually.of_forall fun t => (heq t).symm)

end ProSto.Gaussian
