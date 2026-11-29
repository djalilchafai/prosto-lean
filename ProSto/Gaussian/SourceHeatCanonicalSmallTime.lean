import ProSto.Gaussian.HeatSourceScaling
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-! The small-time limit of the canonical Gaussian heat laws,
`ch-gaussiennes.tex` lines 452–455. -/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology

namespace ProSto.Gaussian

/-- In every dimension, including zero, the canonical law at time zero
is the initial point mass, and the full nonnegative-time family converges
weakly to that point mass as t tends to zero. -/
theorem canonical_heat_law_small_time (n : ℕ) :
    let μ := fun t : ℝ≥0 => multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
      ((t : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))
    μ 0 = Measure.dirac 0 ∧ Tendsto (fun t => (μ t).toProbabilityMeasure) (𝓝 0)
      (𝓝 (Measure.dirac (0 : EuclideanSpace ℝ (Fin n))).toProbabilityMeasure) := by
  dsimp only
  simpa only [← sourceHeatLaw_eq_multivariateGaussian] using
    And.intro (sourceHeatLaw_zero n) (sourceHeatLaw_tendsto_zero n)

/-- For any realizations Zₜ of the specified marginal laws, Z₀ is zero almost
surely and the original random vectors converge in distribution to zero. -/
theorem heat_observations_small_time {n : ℕ} {Ω : ℝ≥0 → Type*}
    [∀ t, MeasurableSpace (Ω t)] (P : (t : ℝ≥0) → Measure (Ω t))
    [∀ t, IsProbabilityMeasure (P t)] (Z : (t : ℝ≥0) → Ω t → EuclideanSpace ℝ (Fin n))
    (hZ : ∀ t, HasLaw (Z t) (multivariateGaussian 0
      ((t : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))) (P t)) :
    (∀ᵐ ω ∂P 0, Z 0 ω = 0) ∧
      TendstoInDistribution Z (𝓝 0) (fun _ : Ω 0 => (0 : EuclideanSpace ℝ (Fin n))) P (P 0) := by
  obtain ⟨h0, ht⟩ := canonical_heat_law_small_time n
  dsimp only at h0 ht
  have hZ0 := hZ 0
  rw [h0] at hZ0
  refine ⟨(hZ0.ae_iff (p := fun x => x = 0) (by fun_prop)).mpr (by simp), ?_⟩
  refine ⟨fun t => (hZ t).aemeasurable, aemeasurable_const, ?_⟩
  simpa only [Measure.map_const, measure_univ, one_smul, (hZ _).map_eq,
    Measure.toProbabilityMeasure] using ht

end ProSto.Gaussian
