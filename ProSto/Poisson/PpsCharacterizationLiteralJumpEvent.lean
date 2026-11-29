import ProSto.Poisson.PpsCharacterizationMeasurableLevelTimes
import ProSto.Poisson.PpsCharacterizationNonnegativePathRestriction

/-! The literal displayed jump/count event identity in `pps-carac`.
The jump event's measurability is now derived from actual countable infimum
hitting maps, rather than supplied as the old conditional bridge's premise. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace ProSto.Poisson

def ppsSourceJointJumpEvent {Ω : Type*} (N : Ω → ℝ → ℕ) {n : ℕ}
    (time : Fin n → ℝ≥0) (hn : 0 < n) : Set Ω :=
  {ω | (∀ i : Fin n, ppsSourceLevelTime (fun t : ℝ≥0 => N ω (t : ℝ)) (i.val+1) ≤
      (time i : ℝ≥0∞)) ∧ (time ⟨n-1, by omega⟩ : ℝ≥0∞) <
        ppsSourceLevelTime (fun t : ℝ≥0 => N ω (t : ℝ)) (n+1)}

set_option maxHeartbeats 1000000 in
theorem ppsSourceJointJumpEvent_measurable
    {Ω : Type*} [MeasurableSpace Ω] (N : Ω → ℝ → ℕ)
    (hN : ∀ t : ℝ, 0 ≤ t → Measurable (fun ω => N ω t))
    {n : ℕ} (time : Fin n → ℝ≥0) (hn : 0 < n) : MeasurableSet (ppsSourceJointJumpEvent N time hn) := by
  have hp : Measurable (fun ω (t : ℝ≥0) => N ω (t : ℝ)) := Measurable.of_eval fun t => hN t t.prop
  have hq (j : ℕ) : Measurable (fun ω => ppsSourceLevelTime (fun t : ℝ≥0 => N ω (t : ℝ)) j) :=
    (ppsSourceLevelTime_measurable j).comp hp
  change MeasurableSet ({ω | ∀ i : Fin n, ppsSourceLevelTime (fun t : ℝ≥0 => N ω (t : ℝ)) (i.val+1) ≤
    (time i : ℝ≥0∞)} ∩ {ω | (time ⟨n-1, by omega⟩ : ℝ≥0∞) <
      ppsSourceLevelTime (fun t : ℝ≥0 => N ω (t : ℝ)) (n+1)})
  apply MeasurableSet.inter
  · simp only [← Set.iInter_ofPred]
    exact MeasurableSet.iInter fun i => measurableSet_le
      (hq (i.val+1)) measurable_const
  · exact measurableSet_lt measurable_const (hq (n+1))

theorem pps_source_joint_jump_event_identity
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (N : Ω → ℝ → ℕ)
    (hmono : ∀ᵐ ω ∂P, ∀ s t : ℝ, 0 ≤ s → s ≤ t → N ω s ≤ N ω t)
    (hcont : ∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → ContinuousWithinAt (N ω) (Ici t) t)
    {n : ℕ} (time : Fin n → ℝ≥0) (hn : 0 < n) :
    ppsSourceJointJumpEvent N time hn =ᵐ[P]
      {ω | (∀ i : Fin n, i.val+1 ≤ N ω (time i : ℝ)) ∧
        N ω (time ⟨n-1, by omega⟩ : ℝ) = n} := by
  filter_upwards [hmono, hcont] with ω hm hc
  let p : ℝ≥0 → ℕ := fun t => N ω (t : ℝ)
  have hpm := pps_nonnegative_path_monotone (N ω) hm
  have hpc := pps_nonnegative_path_rightContinuous (N ω) hc
  let last : Fin n := ⟨n-1, by omega⟩
  apply propext
  change ((∀ i : Fin n, ppsSourceLevelTime p (i.val+1) ≤ (time i : ℝ≥0∞)) ∧
      (time last : ℝ≥0∞) < ppsSourceLevelTime p (n+1)) ↔
    ((∀ i : Fin n, i.val+1 ≤ p (time i)) ∧ p (time last) = n)
  constructor
  · rintro ⟨ha, hb⟩
    have hcounts (i : Fin n) := (ppsSourceLevelTime_le_iff p (i.val+1) hpm hpc (time i)).mp (ha i)
    refine ⟨hcounts, ?_⟩
    have hge : n ≤ p (time last) := by
      have h := hcounts last
      simpa only [show last.val+1=n by dsimp [last]; omega] using h
    have hnot : ¬ n+1 ≤ p (time last) := fun h =>
      hb.not_ge ((ppsSourceLevelTime_le_iff p (n+1) hpm hpc (time last)).mpr h)
    omega
  · rintro ⟨ha, hb⟩
    refine ⟨fun i => (ppsSourceLevelTime_le_iff p (i.val+1) hpm hpc (time i)).mpr (ha i), ?_⟩
    apply lt_of_not_ge
    intro h
    have hh := (ppsSourceLevelTime_le_iff p (n+1) hpm hpc (time last)).mp h
    rw [hb] at hh
    omega

end ProSto.Poisson
