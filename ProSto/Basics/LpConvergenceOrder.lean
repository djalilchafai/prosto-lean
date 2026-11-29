import ProSto.Basics.LpMonotonicity

/-!
# Convergence in `L^q` implies convergence in `L^p` on a probability space

Source: `ch-rappels.tex`, “Relations entre convergences”, lines 298–305.

For real-valued errors, this theorem applies the previously formalized
probability-space Hölder inequality to `‖Y n‖₊`. The passage from the pointwise
moment bound to convergence is an explicit order-topology squeeze in
`ℝ≥0∞`. The exponents are finite real numbers and satisfy the source's
`1 ≤ p ≤ q` and `q ≥ 1`; the equality case `p = q` is included.
-/

open MeasureTheory
open Filter
open Topology

namespace ProSto.Basics

/-- On a probability space, convergence of the `q`th absolute moments to zero
implies convergence of the `p`th absolute moments to zero for `1 ≤ p ≤ q`.
The comparison at each index is exactly `probability_lintegral_rpow_le`;
the final limit follows by squeezing against the given `q`th moments. -/
theorem real_moment_order_tendsto_zero
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : ℕ → Ω → ℝ) (hY : ∀ n, Measurable (Y n))
    {p q : ℝ} (hp : 1 ≤ p) (hpq : p ≤ q)
    (h_q : Filter.Tendsto
      (fun n => (∫⁻ ω, ((‖Y n ω‖₊ : ENNReal) ^ q) ∂μ) ^ (1 / q))
      atTop (𝓝 0)) :
    Filter.Tendsto
      (fun n => (∫⁻ ω, ((‖Y n ω‖₊ : ENNReal) ^ p) ∂μ) ^ (1 / p))
      atTop (𝓝 0) := by
  have h_pointwise : ∀ n,
      (∫⁻ ω, ((‖Y n ω‖₊ : ENNReal) ^ p) ∂μ) ^ (1 / p) ≤
        (∫⁻ ω, ((‖Y n ω‖₊ : ENNReal) ^ q) ∂μ) ^ (1 / q) := by
    intro n
    let f : Ω → ENNReal := fun ω => (‖Y n ω‖₊ : ENNReal)
    have hf : AEMeasurable f μ := by
      exact (measurable_coe_nnreal_ennreal.comp (measurable_nnnorm.comp (hY n))).aemeasurable
    simpa [f] using probability_lintegral_rpow_le μ f hf
      (lt_of_lt_of_le zero_lt_one hp) hpq

  rw [ENNReal.tendsto_atTop_zero]
  intro δ hδ
  obtain ⟨N, hN⟩ := (ENNReal.tendsto_atTop_zero.mp h_q) δ hδ
  refine ⟨N, fun n hn => ?_⟩
  exact (h_pointwise n).trans (hN n hn)

end ProSto.Basics
