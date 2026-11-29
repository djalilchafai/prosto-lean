import ProSto.Poisson.PpsCharacterizationRecoveredWaitMap

/-! Source `pps-carac` (ii) ⇒ (i): the recovered inter-hit waits reconstruct
an actual monotone right-continuous count path. Positivity/nonexplosion will
be derived from their recovered iid law, not assumed at the source endpoint. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace ProSto.Poisson

theorem pps_recovered_clock_reconstructs (p : ℝ≥0 → ℕ)
    (hm : Monotone p) (hc : ∀ t, ContinuousWithinAt p (Ici t) t)
    (hp : ∀ i, 0 < ppsSourceRecoveredWaits p i)
    (hu : ∀ x : ℝ, ∃ n, x < sourcePoissonArrival (ppsSourceRecoveredWaits p) n) :
    sourcePoissonPath (ppsSourceRecoveredWaits p) = p := by
  funext t
  apply (sourcePoissonCount_eq_iff_bracket (ppsSourceRecoveredWaits p) t t.prop hp hu (p t)).mpr
  constructor
  · rw [ppsSourceRecoveredWaits_arrival]
    have hhit := (ppsSourceLevelTime_le_iff p (p t) hm hc t).mpr le_rfl
    simpa only [ENNReal.coe_toReal] using ENNReal.toReal_mono ENNReal.coe_ne_top hhit
  · have hpos : 0 < sourcePoissonArrival (ppsSourceRecoveredWaits p) (p t+1) := by
      have h := sourcePoissonArrival_strictMono (ppsSourceRecoveredWaits p) hp (Nat.zero_lt_succ (p t))
      simpa [sourcePoissonArrival] using h
    have hfinite : ppsSourceLevelTime p (p t+1) ≠ ∞ := by
      intro h
      rw [ppsSourceRecoveredWaits_arrival, h, ENNReal.toReal_top] at hpos
      exact (lt_irrefl (0 : ℝ)) hpos
    by_contra hn
    have hreal : (ppsSourceLevelTime p (p t+1)).toReal ≤ (t : ℝ) := by
      rw [ppsSourceRecoveredWaits_arrival] at hn
      exact le_of_not_gt hn
    have hhit : ppsSourceLevelTime p (p t+1) ≤ (t : ℝ≥0∞) := by
      have h := ENNReal.ofReal_le_ofReal hreal
      rwa [ENNReal.ofReal_toReal hfinite, ENNReal.ofReal_coe_nnreal] at h
    have hbad := (ppsSourceLevelTime_le_iff p (p t+1) hm hc t).mp hhit
    omega

end ProSto.Poisson
