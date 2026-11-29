import Mathlib

/-!
# Continuity from above and the zero–one law for the Brownian small-time event

Source: `ch-brownien.tex`, proof of `bmprop` (ii), lines 659–668. The source
uses the decreasing events
`Aₙ = {sup_{s∈[0,1/n]} Bₛ > 0}`: their probabilities are at least `1/2`,
continuity from above gives `P(⋂ₙ Aₙ) ≥ 1/2`, and membership of the
intersection in `𝔽₀₊` plus the zero–one law upgrades this to probability one.

This module formalizes that measure-theoretic passage. Decrease, measurability,
membership of the limit event in `𝔽₀₊`, the zero–one law there, and the
one-half lower bound are explicit premises; obtaining them from Brownian path
suprema and the Brownian filtration is a separate step.
-/

open MeasureTheory Set
open scoped ENNReal Topology

namespace ProSto.Brownian

/-- If measurable events decrease, each has probability at least `1/2`, and
their intersection belongs to a sub-sigma-algebra satisfying the zero–one
law, then the intersection has probability one. This is the continuity-from-
above and zero–one step in `bmprop` (ii). -/
theorem probability_iInter_eq_one_of_half_and_zeroOne
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : @Measure Ω mΩ)
    [IsProbabilityMeasure μ] (F0plus : MeasurableSpace Ω)
    (hF0plus : F0plus ≤ mΩ)
    (A : ℕ → Set Ω)
    (hMeas : ∀ n, @MeasurableSet Ω mΩ (A n))
    (hAntitone : Antitone A)
    (hHalf : ∀ n, (1 / 2 : ℝ≥0∞) ≤ μ (A n))
    (hLimitF0plus : MeasurableSet[F0plus] (⋂ n, A n))
    (hZeroOne : ∀ E, @MeasurableSet Ω mΩ E →
      MeasurableSet[F0plus] E →
      μ E = 0 ∨ μ E = 1) :
    μ (⋂ n, A n) = 1 := by
  have hLimitMeas : @MeasurableSet Ω mΩ (⋂ n, A n) :=
    hF0plus _ hLimitF0plus
  have hContinuity := tendsto_measure_iInter_atTop
    (μ := μ) (fun n => (hMeas n).nullMeasurableSet (μ := μ)) hAntitone
    ⟨0, measure_ne_top μ (A 0)⟩
  have hHalfLimit : (1 / 2 : ℝ≥0∞) ≤ μ (⋂ n, A n) :=
    ge_of_tendsto' hContinuity hHalf
  rcases hZeroOne (⋂ n, A n) hLimitMeas hLimitF0plus with hZero | hOne
  · rw [hZero] at hHalfLimit
    norm_num at hHalfLimit
  · exact hOne

end ProSto.Brownian
