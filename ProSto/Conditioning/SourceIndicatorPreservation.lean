import Mathlib

/-! Exact source observation at `ch-conditionnement.tex:claim-119-38/39`:
indicators preserve positivity and integrability. -/

open MeasureTheory
open scoped ENNReal

namespace ProSto.Conditioning

/-- Multiplication by the indicator of a measurable set preserves
integrability of a real-valued integrable random variable. -/
theorem source_indicator_preserves_integrability
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A : Set Ω) (hA : MeasurableSet A) (X : Ω → ℝ)
    (hX : Integrable X μ) : Integrable (A.indicator X) μ :=
  hX.indicator hA

/-- Restricting a nonnegative real-valued variable by an event indicator
preserves pointwise nonnegativity. -/
theorem source_indicator_preserves_nonneg
    {Ω : Type*} (A : Set Ω) (X : Ω → ℝ)
    (hX : ∀ ω, 0 ≤ X ω) : ∀ ω, 0 ≤ A.indicator X ω := by
  classical
  intro ω
  by_cases hω : ω ∈ A
  · simp [Set.indicator_of_mem hω, hX ω]
  · simp [Set.indicator_of_notMem hω]

/-- The positive extended-real convention `[0,+∞]` is preserved by an
event indicator, including infinite values. -/
theorem source_indicator_preserves_ennreal_nonneg
    {Ω : Type*} (A : Set Ω) (X : Ω → ℝ≥0∞) :
    ∀ ω, 0 ≤ A.indicator X ω := by
  intro ω
  exact bot_le

end ProSto.Conditioning
