import ProSto.Poisson.PpsCharacterizationMeasurableLevelTimes
import ProSto.Poisson.SourcePoissonCountGlobalRightContinuity
import ProSto.Poisson.SourcePoissonFinitePast
import ProSto.Poisson.SourcePoissonNaturalPast

/-! Source `pps-carac` reverse implication: the actual canonical counting
path's measurable level times recover its original arrival sums, including
level zero. This is a deterministic consequence of the actual count bracket. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace ProSto.Poisson

theorem pps_counting_arrival_threshold (w : ℕ → ℝ)
    (hp : ∀ i, 0 < w i) (hu : ∀ x : ℝ, ∃ n, x < sourcePoissonArrival w n)
    (n : ℕ) (t : ℝ≥0) : sourcePoissonArrival w n ≤ (t : ℝ) ↔ n ≤ sourcePoissonCount w t := by
  have hb := (sourcePoissonCount_eq_iff_bracket w t t.prop hp hu _).mp rfl
  have hm := (sourcePoissonArrival_strictMono w hp).monotone
  constructor
  · intro h
    by_contra hn
    have hle : sourcePoissonCount w t+1 ≤ n := by omega
    exact (hb.2.trans_le ((hm hle).trans h)).false
  · intro h
    exact (hm h).trans hb.1

theorem pps_ennreal_eq_coe_of_upper_bounds (x : ℝ≥0∞) (a : ℝ≥0)
    (h : ∀ t : ℝ≥0, x ≤ (t : ℝ≥0∞) ↔ a ≤ t) : x = (a : ℝ≥0∞) := by
  apply le_antisymm ((h a).mpr le_rfl)
  by_cases hx : x = ∞
  · rw [hx]
    exact le_top
  · have he : (x.toNNReal : ℝ≥0∞) = x := ENNReal.coe_toNNReal hx
    have ha := (h x.toNNReal).mp (by rw [he])
    rw [← he]
    exact ENNReal.coe_le_coe.mpr ha

theorem ppsSourceLevelTime_count_toReal (w : ℕ → ℝ)
    (hp : ∀ i, 0 < w i) (hu : ∀ x : ℝ, ∃ n, x < sourcePoissonArrival w n) (n : ℕ) :
    (ppsSourceLevelTime (sourcePoissonPath w) n).toReal = sourcePoissonArrival w n := by
  have hpos : 0 ≤ sourcePoissonArrival w n := by
    have h := (sourcePoissonArrival_strictMono w hp).monotone (Nat.zero_le n)
    simpa [sourcePoissonArrival] using h
  let a : ℝ≥0 := ⟨sourcePoissonArrival w n, hpos⟩
  have hm : Monotone (sourcePoissonPath w) := fun s t hst =>
    sourcePoissonCount_mono w s t s.prop (by exact_mod_cast hst) hp hu
  have hiff (t : ℝ≥0) : ppsSourceLevelTime (sourcePoissonPath w) n ≤ (t : ℝ≥0∞) ↔ a ≤ t := by
    rw [ppsSourceLevelTime_eq_firstHit _ n hm (sourcePoissonPath_rightContinuous_all w)]
    exact (PpsFirstHitTime.firstHitTime_le_iff_of_rightContinuous _ n hm
      (sourcePoissonPath_rightContinuous_all w) t).trans (pps_counting_arrival_threshold w hp hu n t).symm
  rw [pps_ennreal_eq_coe_of_upper_bounds _ a hiff, ENNReal.coe_toReal]
  rfl

end ProSto.Poisson
