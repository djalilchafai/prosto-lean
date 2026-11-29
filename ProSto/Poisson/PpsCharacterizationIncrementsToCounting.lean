import ProSto.Poisson.PpsCharacterizationRecoveredIidWaits
import ProSto.Poisson.PpsCharacterizationRecoveredClockReconstruction
import ProSto.Poisson.PpsCharacterizationNonnegativePathRestriction

/-! Full literal source `pps-carac` (ii) ⇒ (i). The constructed waits are
measurable versions of actual successive infimum hitting-time differences.
Their iid law is derived from the stipulated increments, and their actual
count reconstructs N simultaneously at every nonnegative time. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace ProSto.Poisson

theorem ppsSourceRecoveredWaits_eq_firstHit_differences (p : ℝ≥0 → ℕ)
    (hm : Monotone p) (hc : ∀ t, ContinuousWithinAt p (Ici t) t) :
    ppsSourceRecoveredWaits p = fun i =>
      ENNReal.toReal (PpsFirstHitTime.firstHitTime p (i+1)) -
        ENNReal.toReal (PpsFirstHitTime.firstHitTime p i) := by
  funext i
  rw [ppsSourceRecoveredWaits, ppsSourceLevelTime_eq_firstHit p (i+1) hm hc,
    ppsSourceLevelTime_eq_firstHit p i hm hc]

theorem pps_source_recovered_clock_representation
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → ℝ → ℕ) (rate : ℝ) (hr : 0 < rate)
    (hN : ∀ t : ℝ, 0 ≤ t → Measurable (fun ω => N ω t))
    (hzero : ∀ᵐ ω ∂P, N ω 0 = 0)
    (hmono : ∀ᵐ ω ∂P, ∀ s t : ℝ, 0 ≤ s → s ≤ t → N ω s ≤ N ω t)
    (hcont : ∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → ContinuousWithinAt (N ω) (Ici t) t)
    (hII : PpsSourcePoissonIncrements P N rate) :
    ∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → N ω t = sourcePoissonCount (fun i => ppsSourceRecoveredWait N i ω) t := by
  have hiid := pps_source_recovered_waits_iid P N rate hr hN hzero hmono hII
  have hgood := sourcePoisson_clock_good_ae P (ppsSourceRecoveredWait N) rate hr hiid.1 hiid.2
  filter_upwards [hmono, hcont, hgood] with ω hm hc hg
  let p : ℝ≥0 → ℕ := fun t => N ω (t : ℝ)
  have hpm : Monotone p := pps_nonnegative_path_monotone (N ω) hm
  have hpc : ∀ t, ContinuousWithinAt p (Ici t) t := pps_nonnegative_path_rightContinuous (N ω) hc
  have hrep := pps_recovered_clock_reconstructs p hpm hpc hg.1 hg.2
  intro t ht
  exact (congrFun hrep (⟨t, ht⟩ : ℝ≥0)).symm

theorem pps_source_poisson_increments_implies_counting
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → ℝ → ℕ) (rate : ℝ) (hr : 0 < rate)
    (hN : ∀ t : ℝ, 0 ≤ t → Measurable (fun ω => N ω t))
    (hzero : ∀ᵐ ω ∂P, N ω 0 = 0)
    (hmono : ∀ᵐ ω ∂P, ∀ s t : ℝ, 0 ≤ s → s ≤ t → N ω s ≤ N ω t)
    (hcont : ∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → ContinuousWithinAt (N ω) (Ici t) t)
    (hII : PpsSourcePoissonIncrements P N rate) : PpsSourceCounting P N rate := by
  have hiid := pps_source_recovered_waits_iid P N rate hr hN hzero hmono hII
  exact ⟨ppsSourceRecoveredWait N, ppsSourceRecoveredWait_measurable N hN, hiid.1, hiid.2,
    pps_source_recovered_clock_representation P N rate hr hN hzero hmono hcont hII⟩

end ProSto.Poisson
