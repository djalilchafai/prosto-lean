import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Conditional Jensen step in the uniform-integrability remark for stopping

Source: `ch-martingales.tex`, remark after Doob's stopping theorem, lines
623–626. The text says that conditional expectation preserves the
Vallée–Poussin bound by conditional Jensen. This module isolates that exact
step for a family of integrable variables and possibly different sub-σ-fields.
The source's stopped-filtration identity
`M_{n∧T}=E(M_n | F_{n∧T})` and construction of the Vallée–Poussin potential
are separate inputs; this file does not claim the whole stopped family is UI.
-/

open MeasureTheory

namespace ProSto.Martingales

/-- Conditional Jensen, applied member by member to the source's
Vallée–Poussin potential. -/
theorem valleePoussin_condExp_ae_le
    {Ω ι : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ]
    (ℱ : ι → MeasurableSpace Ω)
    (hℱ : ∀ i, ℱ i ≤ mΩ)
    (hσ : ∀ i, SigmaFinite (μ.trim (hℱ i)))
    (X : ι → Ω → ℝ) (φ : ℝ → ℝ)
    (hconvex : ConvexOn ℝ Set.univ φ)
    (hlower : LowerSemicontinuousOn φ Set.univ)
    (hXint : ∀ i, Integrable (X i) μ)
    (hφXint : ∀ i, Integrable (fun ω => φ (X i ω)) μ) :
    ∀ i, (fun ω => φ (μ[X i | ℱ i] ω)) ≤ᵐ[μ]
      (fun ω => μ[fun ω => φ (X i ω) | ℱ i] ω) := by
  intro i
  exact hconvex.map_condExp_le (hℱ i) hlower
    (Filter.Eventually.of_forall fun ω => Set.mem_univ ω)
    isClosed_univ (hXint i) (hφXint i)

/-- Integrating the preceding conditional Jensen inequality preserves the
potential moment for each member. This is the quantitative bound used when the
Vallée–Poussin criterion is applied to conditional expectations. -/
theorem integral_valleePoussin_condExp_le
    {Ω ι : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ]
    (ℱ : ι → MeasurableSpace Ω)
    (hℱ : ∀ i, ℱ i ≤ mΩ)
    (hσ : ∀ i, SigmaFinite (μ.trim (hℱ i)))
    (X : ι → Ω → ℝ) (φ : ℝ → ℝ)
    (hconvex : ConvexOn ℝ Set.univ φ)
    (hlower : LowerSemicontinuousOn φ Set.univ)
    (hφcont : Continuous φ) (hφnonneg : ∀ x, 0 ≤ φ x)
    (hXint : ∀ i, Integrable (X i) μ)
    (hφXint : ∀ i, Integrable (fun ω => φ (X i ω)) μ) :
    ∀ i, ∫ ω, φ (μ[X i | ℱ i] ω) ∂μ ≤
      ∫ ω, φ (X i ω) ∂μ := by
  intro i
  have hJensen := valleePoussin_condExp_ae_le ℱ hℱ hσ X φ hconvex hlower
    hXint hφXint i
  have hRight : Integrable (fun ω => μ[fun ω => φ (X i ω) | ℱ i] ω) μ :=
    integrable_condExp
  have hRightNonneg : 0 ≤ᵐ[μ]
      (fun ω => μ[fun ω => φ (X i ω) | ℱ i] ω) :=
    condExp_nonneg (Filter.Eventually.of_forall fun ω => hφnonneg (X i ω))
  have hLeftMeas : AEStronglyMeasurable
      (fun ω => φ (μ[X i | ℱ i] ω)) μ :=
    hφcont.comp_aestronglyMeasurable
      ((stronglyMeasurable_condExp.mono (hℱ i)).aestronglyMeasurable)
  have hLeftInt : Integrable (fun ω => φ (μ[X i | ℱ i] ω)) μ :=
    hRight.mono_nonneg hLeftMeas
      (Filter.Eventually.of_forall fun ω => hφnonneg (μ[X i | ℱ i] ω)) hJensen
  calc
    ∫ ω, φ (μ[X i | ℱ i] ω) ∂μ ≤
        ∫ ω, μ[fun ω => φ (X i ω) | ℱ i] ω ∂μ :=
      integral_mono_ae hLeftInt hRight hJensen
    _ = ∫ ω, φ (X i ω) ∂μ := integral_condExp (hℱ i)

end ProSto.Martingales
