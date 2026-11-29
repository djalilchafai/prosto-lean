import ProSto.Martingales.UpcrossingSourceFiniteCount
import ProSto.Martingales.PredictableTransformSourceLemma

/-!
# Source interval holdings and predictability

Source: `ch-martingales.tex:doobup`, lines 2162–2168 and 2184–2192.
The actual recursive S/T times are bridged to bounded crossing intervals.
The holding at increment k is the sum of their indicators S_j<k≤T_j;
clipping at n+1 retains precisely those source intervals relevant through n.
Stopping-time measurability of the bounded crossing recursion then derives
predictability, and disjoint crossing intervals derive 0≤H≤1.
-/

open MeasureTheory

namespace ProSto.Martingales
open Classical

/-- The holding for source increment k; k=0 is unused and set to zero. -/
noncomputable def sourceUpcrossingHolding
    {Ω : Type*} (X : ℕ → Ω → ℝ) (a b : ℝ) (horizon : ℕ) : ℕ → Ω → ℝ
  | 0 => fun _ => 0
  | k + 1 => upcrossingStrat a b X (horizon + 1) k

/-- The exact interval event in the source's holding strategy. -/
def sourceUpcrossingHoldingEvent (x : ℕ → ℝ) (a b : ℝ) (j k : ℕ) : Prop :=
  ∃ s, (upcrossingFirstPassageState x a b (j + 1)).1 = some s ∧ s < k ∧
    match (upcrossingFirstPassageState x a b (j + 1)).2 with
    | none => True
    | some t => k ≤ t

/-- Source interval events equal the bounded interval events at each
relevant increment, including the case of an unfinished final crossing. -/
theorem sourceUpcrossingHoldingEvent_iff
    {Ω : Type*} (X : ℕ → Ω → ℝ) (a b : ℝ) (ω : Ω) (N j k : ℕ)
    (hk0 : 0 < k) (hkN : k ≤ N) :
    sourceUpcrossingHoldingEvent (fun i => X i ω) a b j k ↔
      lowerCrossingTime a b X N j ω ≤ k - 1 ∧
        k - 1 < upperCrossingTime a b X N (j + 1) ω := by
  rw [← sourceCrossing_low_clip_eq, ← sourceCrossing_high_clip_eq]
  unfold sourceUpcrossingHoldingEvent
  have hGap : k - 1 < N := by omega
  have hNo : ¬ N ≤ k - 1 := by omega
  cases hS : (upcrossingFirstPassageState (fun i => X i ω) a b (j + 1)).1 <;>
    cases hT : (upcrossingFirstPassageState (fun i => X i ω) a b (j + 1)).2 <;>
    simp [sourceCrossingClip, hGap, hNo] <;> omega

/-- The actual holding is exactly the finite sum of the source recursive
interval indicators through the given horizon. -/
theorem sourceUpcrossingHolding_eq_source_intervals
    {Ω : Type*} (X : ℕ → Ω → ℝ) (a b : ℝ) (ω : Ω) (horizon k : ℕ)
    (hk0 : 0 < k) (hkN : k ≤ horizon + 1) :
    sourceUpcrossingHolding X a b horizon k ω =
      ∑ j ∈ Finset.range (horizon + 1),
        if sourceUpcrossingHoldingEvent (fun i => X i ω) a b j k then (1 : ℝ) else 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk0)
  unfold sourceUpcrossingHolding upcrossingStrat
  apply Finset.sum_congr rfl
  intro j hj
  have h := sourceUpcrossingHoldingEvent_iff X a b ω (horizon + 1) j (r + 1) (by omega) hkN
  simp only [Nat.add_sub_cancel] at h
  simp [Set.indicator, Set.mem_Ico, h]

/-- Disjoint crossing intervals give the source holding range [0,1]. -/
theorem sourceUpcrossingHolding_range
    {Ω : Type*} (X : ℕ → Ω → ℝ) (a b : ℝ) (horizon k : ℕ) (ω : Ω) :
    0 ≤ sourceUpcrossingHolding X a b horizon k ω ∧
      sourceUpcrossingHolding X a b horizon k ω ≤ 1 := by
  cases k with
  | zero => simp [sourceUpcrossingHolding]
  | succ k => exact ⟨upcrossingStrat_nonneg, upcrossingStrat_le_one⟩

/-- Stopping-time measurability of the crossing events derives the source
predictability; no strategy measurability is assumed. -/
theorem sourceUpcrossingHolding_predictable
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ) (hX : StronglyAdapted ℱ X)
    (a b : ℝ) (horizon : ℕ) :
    IsStronglyPredictable ℱ (sourceUpcrossingHolding X a b horizon) := by
  apply IsStronglyPredictable.iff_measurable_add_one.mpr
  exact ⟨stronglyMeasurable_const, fun n => hX.upcrossingStrat n⟩

/-- Reindex the source transform to increments k→k+1, retaining its sum
from 1 through n. -/
theorem sourceUpcrossing_transform_range
    {Ω : Type*} (H Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    discreteTransform H Y n ω =
      ∑ k ∈ Finset.range n, H (k + 1) ω * (Y (k + 1) ω - Y k ω) := by
  induction n with
  | zero => simp [discreteTransform]
  | succ n ih =>
      rw [discreteTransform, Finset.sum_Icc_succ_top (by omega), Finset.sum_range_succ]
      change discreteTransform H Y n ω + _ = _
      rw [ih]
      simp only [Nat.add_sub_cancel]

/-- No omitted recursive interval can be active at a relevant increment:
its preceding completed high time is at least its crossing index. -/
theorem sourceUpcrossingHolding_no_omitted_intervals
    (x : ℕ → ℝ) {a b : ℝ} (hab : a < b) (N j k : ℕ) (hNj : N ≤ j) (hkN : k ≤ N) :
    ¬ sourceUpcrossingHoldingEvent x a b j k := by
  rintro ⟨s, hs, hsk, _hupper⟩
  have hs' : sourceNextHit (fun i => x i ≤ a) (upcrossingFirstPassageState x a b j).2 = some s := hs
  cases hp : (upcrossingFirstPassageState x a b j).2 with
  | none => simp [sourceNextHit, hp] at hs'
  | some r =>
      have hHit : firstIndexAfter (fun i => x i ≤ a) r = some s := by
        simpa [sourceNextHit, hp] using hs'
      have hrs := (firstIndexAfter_spec hHit).1
      have hjr := upcrossingStateFrom_time_lower_bound x hab j 0 r (by
        simpa only [upcrossingStateFrom_zero_eq_source] using hp)
      omega

/-- The derived finite interval sum is exactly the source infinite holding
sum; there are no omitted active recursive crossings. -/
theorem sourceUpcrossingHolding_eq_indicator_tsum
    {Ω : Type*} (X : ℕ → Ω → ℝ) {a b : ℝ} (hab : a < b) (ω : Ω) (horizon k : ℕ)
    (hk0 : 0 < k) (hkN : k ≤ horizon + 1) :
    sourceUpcrossingHolding X a b horizon k ω =
      ∑' j : ℕ, if sourceUpcrossingHoldingEvent (fun i => X i ω) a b j k then (1 : ℝ) else 0 := by
  rw [tsum_eq_sum (s := Finset.range (horizon + 1)) (fun j hj => by
    have hNj : horizon + 1 ≤ j := by
      have h : ¬ j < horizon + 1 := by simpa only [Finset.mem_range] using hj
      omega
    simp [sourceUpcrossingHolding_no_omitted_intervals (fun i => X i ω) hab (horizon + 1) j k hNj hkN])]
  exact sourceUpcrossingHolding_eq_source_intervals X a b ω horizon k hk0 hkN

/-- Interpret the actual source none=∞ passage time as a stopping time. -/
def sourceUpcrossingOptionTime : Option ℕ → WithTop ℕ
  | none => ⊤
  | some t => t

/-- Both actual unbounded source first-passage sequences are stopping times.
Their finite threshold events are the already identified bounded crossing
events, so no filtration completeness or supplied stop-time contract enters. -/
theorem sourceUpcrossing_passage_stopping_times
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ) (hX : StronglyAdapted ℱ X)
    (a b : ℝ) (j : ℕ) :
    IsStoppingTime ℱ (fun ω => sourceUpcrossingOptionTime
      (upcrossingFirstPassageState (fun i => X i ω) a b j).2) ∧
    IsStoppingTime ℱ (fun ω => sourceUpcrossingOptionTime
      (upcrossingFirstPassageState (fun i => X i ω) a b (j + 1)).1) := by
  constructor
  · intro n
    have h := (hX.isStoppingTime_upperCrossingTime (a := a) (b := b) (N := n + 1) (n := j)) n
    have hSet : {ω | sourceUpcrossingOptionTime (upcrossingFirstPassageState (fun i => X i ω) a b j).2 ≤ (n : WithTop ℕ)} =
        {ω | upperCrossingTime a b X (n + 1) j ω ≤ n} := by
      ext ω
      change sourceUpcrossingOptionTime (upcrossingFirstPassageState (fun i => X i ω) a b j).2 ≤ (n : WithTop ℕ) ↔
        upperCrossingTime a b X (n + 1) j ω ≤ n
      rw [← sourceCrossing_high_clip_eq]
      cases (upcrossingFirstPassageState (fun i => X i ω) a b j).2 <;>
        simp [sourceUpcrossingOptionTime, sourceCrossingClip, min_le_iff]
    change MeasurableSet[ℱ n] {ω | sourceUpcrossingOptionTime (upcrossingFirstPassageState (fun i => X i ω) a b j).2 ≤ (n : WithTop ℕ)}
    rw [hSet]
    simpa using h
  · intro n
    have h := (hX.isStoppingTime_lowerCrossingTime (a := a) (b := b) (N := n + 1) (n := j)) n
    have hSet : {ω | sourceUpcrossingOptionTime (upcrossingFirstPassageState (fun i => X i ω) a b (j + 1)).1 ≤ (n : WithTop ℕ)} =
        {ω | lowerCrossingTime a b X (n + 1) j ω ≤ n} := by
      ext ω
      change sourceUpcrossingOptionTime (upcrossingFirstPassageState (fun i => X i ω) a b (j + 1)).1 ≤ (n : WithTop ℕ) ↔
        lowerCrossingTime a b X (n + 1) j ω ≤ n
      rw [← sourceCrossing_low_clip_eq]
      cases (upcrossingFirstPassageState (fun i => X i ω) a b (j + 1)).1 <;>
        simp [sourceUpcrossingOptionTime, sourceCrossingClip, min_le_iff]
    change MeasurableSet[ℱ n] {ω | sourceUpcrossingOptionTime (upcrossingFirstPassageState (fun i => X i ω) a b (j + 1)).1 ≤ (n : WithTop ℕ)}
    rw [hSet]
    simpa using h

end ProSto.Martingales
