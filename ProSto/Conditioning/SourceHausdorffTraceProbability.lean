import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! Source-bounded formalization for `ch-conditionnement.tex:claim-991-162`.
If a metric space subset has positive finite Hausdorff measure and is Borel,
restricting that measure to the subset and normalizing gives a probability
measure supported there. This is a measure-theoretic trace construction; it
does not assert Hausdorff finiteness/positivity for arbitrary null sets or
compact submanifolds. -/

open MeasureTheory Set
open scoped MeasureTheory ENNReal

namespace ProSto.Conditioning

variable {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X] [Nonempty X]

/-- The probability law obtained by restricting `d`-dimensional Hausdorff
measure to a Borel set of positive finite Hausdorff measure. -/
noncomputable def sourceHausdorffTraceFiniteMeasure (d : ℝ) (A : Set X)
    (hfinite : Measure.hausdorffMeasure d A < ∞) : FiniteMeasure X :=
  ⟨(Measure.hausdorffMeasure d).restrict A, by
    rw [isFiniteMeasure_restrict]
    exact ne_of_lt hfinite⟩

noncomputable def sourceHausdorffTraceProbability (d : ℝ) (A : Set X)
    (hA : MeasurableSet A)
    (hfinite : Measure.hausdorffMeasure d A < ∞)
    (hpositive : 0 < Measure.hausdorffMeasure d A) : ProbabilityMeasure X :=
  (sourceHausdorffTraceFiniteMeasure d A hfinite).normalize

theorem sourceHausdorffTraceFiniteMeasure_ne_zero (d : ℝ) (A : Set X)
    (hA : MeasurableSet A)
    (hfinite : Measure.hausdorffMeasure d A < ∞)
    (hpositive : 0 < Measure.hausdorffMeasure d A) :
    sourceHausdorffTraceFiniteMeasure d A hfinite ≠ 0 := by
  intro hz
  have hmass : (Measure.hausdorffMeasure d A : ℝ≥0∞) = 0 := by
    have hu : (sourceHausdorffTraceFiniteMeasure d A hfinite : Measure X) Set.univ = 0 := by
      rw [hz]
      simp
    simpa [sourceHausdorffTraceFiniteMeasure,
      Measure.restrict_apply_univ, hA, inter_comm] using hu
  exact (ne_of_gt hpositive) hmass

theorem sourceHausdorffMeasure_isometry_invariant
    {Y : Type*} [EMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (e : X ≃ᵢ Y) (d : ℝ) (A : Set X) :
    Measure.hausdorffMeasure d (e '' A) = Measure.hausdorffMeasure d A :=
  e.hausdorffMeasure_image d A

end ProSto.Conditioning
