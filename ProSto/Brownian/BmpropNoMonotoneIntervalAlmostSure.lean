import ProSto.Brownian.BmpropRationalTimeOscillations

/-!
# Almost-sure absence of monotone Brownian intervals

Source: `ch-brownien.tex`, theorem `bmprop` (v), proof lines 710–714. This
module intersects the Brownian continuity event with the simultaneous
rational-time oscillation event, converts the latter to the deterministic
`HasRationalRightOscillation` hypothesis, and applies the already proved
pathwise no-monotone-interval lemma. The rational-indexed filtration,
adaptation, and Blumenthal zero-one-law interfaces remain explicit.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace ProSto.Brownian

/-- The simultaneous rational oscillations and almost-sure continuity imply
that almost surely no nontrivial closed time interval is monotone in either
direction. -/
theorem ae_no_monotoneOn_nontrivial_closed_interval
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : @Measure Ω mΩ)
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (brownian : IsBrownianReal B P)
    (F : NonnegativeRationalTime → MeasureTheory.Filtration ℝ≥0 mΩ)
    (hadapt : ∀ q t, Measurable[F q t]
      (fun ω => B (Real.toNNReal (q.1 : ℝ) + t) ω -
        B (Real.toNNReal (q.1 : ℝ)) ω))
    (hZeroOne : ∀ q E, @MeasurableSet Ω mΩ E →
      MeasurableSet[bmpropF0plusAll (F q)] E → P E = 0 ∨ P E = 1) :
    ∀ᵐ ω ∂P, ∀ a b : ℝ≥0, a < b →
      (¬ MonotoneOn (fun t => B t ω) (Set.Icc a b) ∧
        ¬ AntitoneOn (fun t => B t ω) (Set.Icc a b)) := by
  have hOsc := ae_all_rational_right_oscillations P brownian F hadapt hZeroOne
  filter_upwards [brownian.cont, hOsc] with ω hcont hωosc
  intro a b hab
  let f : ℝ≥0 → ℝ := fun t => B t ω
  have hRational : HasRationalRightOscillation f := by
    intro q hq ε hε
    let qNN : NonnegativeRationalTime := ⟨q, Rat.cast_nonneg.mp hq⟩
    let qTime : ℝ≥0 := ⟨(q : ℝ), hq⟩
    have htime : Real.toNNReal (q : ℝ) = qTime := by
      apply Subtype.ext
      exact Real.coe_toNNReal _ hq
    have hEvent := hωosc qNN
    change sInf (f '' Set.Icc qTime (qTime + ε)) < f qTime ∧
      f qTime < sSup (f '' Set.Icc qTime (qTime + ε))
    simpa [rightOscillationEvent, f, htime, qNN] using hEvent ε hε
  exact no_monotone_or_antitoneOn_nontrivial_interval f hcont hRational a b hab

end ProSto.Brownian
