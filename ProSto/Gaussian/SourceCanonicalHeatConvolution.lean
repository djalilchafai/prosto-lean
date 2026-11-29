import ProSto.Gaussian.HeatSourceScaling
import Mathlib.Probability.HasLaw

/-! The convolution semigroup N(0,tI), including the identity at time zero,
in `ch-gaussiennes.tex` lines 472–475. -/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology
noncomputable section

namespace ProSto.Gaussian

/-- The canonical heat laws are weakly continuous for all nonnegative times
and satisfy the convolution semigroup identities, including the time-zero
identity, in every finite dimension. -/
theorem canonical_heat_convolution_semigroup (n : ℕ) :
    let μ := fun t : ℝ≥0 => multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
      ((t : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))
    μ 0 = Measure.dirac 0 ∧ (∀ s t, μ s ∗ μ t = μ (s+t)) ∧
      Continuous (fun t => (μ t).toProbabilityMeasure) := by
  dsimp only
  simp_rw [← sourceHeatLaw_eq_multivariateGaussian]
  refine ⟨sourceHeatLaw_zero n, sourceHeatLaw_convolution n, ?_⟩
  rw [ProbabilityMeasure.continuous_iff_forall_continuous_integral]
  intro f
  have hmap (t : ℝ≥0) : ∫ x, f x ∂sourceHeatLaw n t =
      ∫ z, f (Real.sqrt (t : ℝ) • z) ∂stdGaussian _ := by
    exact integral_map (by fun_prop : Measurable
      (fun z : EuclideanSpace ℝ (Fin n) => Real.sqrt (t : ℝ) • z)).aemeasurable
      f.continuous.aestronglyMeasurable
  simp only [Measure.coe_toProbabilityMeasure, hmap]
  apply continuous_of_dominated (bound := fun _ => ‖f‖)
  · intro t
    exact (f.continuous.comp (by fun_prop)).aestronglyMeasurable
  · exact fun t => Eventually.of_forall fun z => f.norm_coe_le_norm _
  · exact integrable_const _
  · exact Eventually.of_forall fun z => f.continuous.comp (by fun_prop)

/-- On the actual observation space the convolution is the law of the sum
of independent heat observations, even when one or both times vanish. -/
theorem canonical_heat_independent_sum {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} (s t : ℝ≥0) (X Y : Ω → EuclideanSpace ℝ (Fin n))
    (hXY : IndepFun X Y P)
    (hX : HasLaw X (multivariateGaussian 0 ((s : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))) P)
    (hY : HasLaw Y (multivariateGaussian 0 ((t : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))) P) :
    HasLaw (X + Y) (multivariateGaussian 0
      (((s + t : ℝ≥0) : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))) P := by
  have hconv := (canonical_heat_convolution_semigroup n).2.1 s t
  dsimp only at hconv
  rw [← hconv]
  exact hXY.hasLaw_add hX hY

end ProSto.Gaussian
