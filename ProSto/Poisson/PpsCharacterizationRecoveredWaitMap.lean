import ProSto.Poisson.PpsCharacterizationCanonicalLevelTimes
import ProSto.Poisson.SourcePoissonCanonicalClock

/-! Source `pps-carac` (ii) ⇒ (i): measurable successive differences of
actual level times recover the original iid waiting sequence on canonical
counting paths. The inverse law is proved from the constructed clock. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace ProSto.Poisson

def ppsSourceRecoveredWaits (p : ℝ≥0 → ℕ) : ℕ → ℝ :=
  fun i => (ppsSourceLevelTime p (i+1)).toReal - (ppsSourceLevelTime p i).toReal

theorem ppsSourceRecoveredWaits_measurable : Measurable ppsSourceRecoveredWaits :=
  Measurable.of_eval fun i =>
    (ENNReal.measurable_toReal.comp (ppsSourceLevelTime_measurable (i+1))).sub
      (ENNReal.measurable_toReal.comp (ppsSourceLevelTime_measurable i))

theorem ppsSourceRecoveredWaits_arrival (p : ℝ≥0 → ℕ) (n : ℕ) :
    sourcePoissonArrival (ppsSourceRecoveredWaits p) n = (ppsSourceLevelTime p n).toReal := by
  induction n with
  | zero => simp [sourcePoissonArrival, ppsSourceLevelTime_zero]
  | succ n ih =>
    rw [sourcePoissonArrival_succ, ih, ppsSourceRecoveredWaits]
    ring

theorem ppsSourceRecoveredWaits_canonical_inverse (w : ℕ → ℝ)
    (hp : ∀ i, 0 < w i) (hu : ∀ x : ℝ, ∃ n, x < sourcePoissonArrival w n) :
    ppsSourceRecoveredWaits (sourcePoissonPath w) = w := by
  funext i
  rw [ppsSourceRecoveredWaits, ppsSourceLevelTime_count_toReal w hp hu (i+1),
    ppsSourceLevelTime_count_toReal w hp hu i, sourcePoissonArrival_succ]
  ring

theorem ppsSourceRecoveredWaits_canonical_law (rate : ℝ) (hr : 0 < rate) :
    HasLaw ppsSourceRecoveredWaits (sourcePoissonWaitLaw rate) (sourcePoissonProcessLaw rate) := by
  refine ⟨ppsSourceRecoveredWaits_measurable.aemeasurable, ?_⟩
  change ((sourcePoissonWaitLaw rate).map sourcePoissonPath).map ppsSourceRecoveredWaits = _
  rw [Measure.map_map ppsSourceRecoveredWaits_measurable measurable_sourcePoissonPath]
  have he : ppsSourceRecoveredWaits ∘ sourcePoissonPath =ᵐ[sourcePoissonWaitLaw rate] id := by
    filter_upwards [sourcePoissonWaitLaw_good_ae rate hr] with w hw
    exact ppsSourceRecoveredWaits_canonical_inverse w hw.1 hw.2
  rw [Measure.map_congr he, Measure.map_id]

end ProSto.Poisson
