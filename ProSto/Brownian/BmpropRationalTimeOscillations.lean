import ProSto.Brownian.BmpropShiftedRationalOscillation

/-!
# Simultaneous local oscillations at rational times

Source: `ch-brownien.tex`, proof of `bmprop` (v), lines 710–714. The preceding
module proves the strict local infimum/supremum inequalities at one fixed
time. This file performs the source's countable intersection over nonnegative
rational times, so all those inequalities hold on one event of probability
one. The filtration and zero-one-law inputs are kept as rational-indexed
interfaces; deriving them from the natural filtration is separate.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace ProSto.Brownian

/-- Nonnegative rational times, represented as a countable subtype. -/
abbrev NonnegativeRationalTime := {q : ℚ // 0 ≤ q}

/-- On one full-measure event, the path has the source's strict local
infimum/supremum oscillations after every nonnegative rational time. -/
theorem ae_all_rational_right_oscillations
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : @Measure Ω mΩ)
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (brownian : IsBrownianReal B P)
    (F : NonnegativeRationalTime → MeasureTheory.Filtration ℝ≥0 mΩ)
    (hadapt : ∀ q t, Measurable[F q t]
      (fun ω => B (Real.toNNReal (q.1 : ℝ) + t) ω -
        B (Real.toNNReal (q.1 : ℝ)) ω))
    (hZeroOne : ∀ q E, @MeasurableSet Ω mΩ E →
      MeasurableSet[bmpropF0plusAll (F q)] E → P E = 0 ∨ P E = 1) :
    ∀ᵐ ω ∂P, ∀ q : NonnegativeRationalTime,
      ω ∈ rightOscillationEvent (B := B) (Real.toNNReal (q.1 : ℝ)) := by
  apply MeasureTheory.ae_all_iff.mpr
  intro q
  exact ae_rightOscillation_at P brownian (Real.toNNReal (q.1 : ℝ))
    (F q) (hadapt q) (hZeroOne q)

end ProSto.Brownian
