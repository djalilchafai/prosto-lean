import ProSto.Martingales.PositivePartSubmartingale

/-!
# Monotonicity of expectations for a submartingale

Source: `ch-martingales.tex`, proof of `doobsousmartborL1`, lines 1848–1852.
The source uses `E[X_n] ≥ E[X_0]` to turn a uniform bound on positive-part
expectations into a uniform bound on negative-part expectations. This file
formalizes that exact integrated submartingale inequality. It does not prove
the positive/negative-part bound or the convergence theorem.
-/

open MeasureTheory

namespace ProSto.Martingales

/-- Integrating the defining conditional inequality of a submartingale gives
`E[X_i] ≤ E[X_j]`. The source uses the special case `i = 0` in the `L¹`
submartingale convergence proof (`doobsousmartborL1`, lines 1848–1852). -/
theorem submartingale_integral_mono
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ)
    (hX : Submartingale X ℱ μ) {i j : ℕ} (hij : i ≤ j) :
    ∫ ω, X i ω ∂μ ≤ ∫ ω, X j ω ∂μ := by
  have hConditional := hX.2.1 i j hij
  have hConditionalIntegral :
      ∫ ω, μ[X j | ℱ i] ω ∂μ = ∫ ω, X j ω ∂μ :=
    integral_condExp (μ := μ) (f := X j) (ℱ.le i)
  calc
    ∫ ω, X i ω ∂μ ≤ ∫ ω, μ[X j | ℱ i] ω ∂μ :=
      integral_mono_ae (hX.integrable i) integrable_condExp hConditional
    _ = ∫ ω, X j ω ∂μ := hConditionalIntegral

end ProSto.Martingales
