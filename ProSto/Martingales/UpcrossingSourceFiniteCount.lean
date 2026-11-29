import ProSto.Martingales.UpcrossingConvergentCountFinite
import Mathlib.Probability.Martingale.Upcrossing

/-!
# Exact finite source crossing count and bounded crossing recursion

Source: `ch-martingales.tex:2076–2097`. The source recursive S/T times use
Option ℕ, with none=∞. Clipping these actual first hits at N gives precisely
the bounded hitting-time recursion used for finite interval telescoping.
This bridge retains the source inclusive completion convention T_k≤n by
using the strict-before bound N=n+1.
-/

open MeasureTheory
open scoped ENNReal

namespace ProSto.Martingales
open Classical

/-- Clip the source's infinity-valued first-passage time at a finite bound. -/
def sourceCrossingClip (N : ℕ) : Option ℕ → ℕ
  | none => N
  | some t => min t N

/-- The source first hit has occurred by i exactly when there is a target
visit after the starting index and before i. -/
theorem sourceFirstIndexAfter_le_iff (p : ℕ → Prop) (start i : ℕ) :
    (∃ t, firstIndexAfter p start = some t ∧ t ≤ i) ↔
      ∃ j, start ≤ j ∧ j ≤ i ∧ p j := by
  constructor
  · rintro ⟨t, ht, hti⟩
    exact ⟨t, (firstIndexAfter_spec ht).1, hti, (firstIndexAfter_spec ht).2⟩
  · rintro ⟨j, hsj, hji, hpj⟩
    obtain ⟨t, ht⟩ := firstIndexAfter_exists_of_hit hsj hpj
    exact ⟨t, ht, (firstIndexAfter_min ht hsj hpj).trans hji⟩

/-- Clipping a source first hit yields the actual bounded hitting time. -/
theorem sourceFirstIndexAfter_clip_eq_hitting
    {Ω : Type*} {β : Type*} (u : ℕ → Ω → β) (s : Set β) (ω : Ω) (start N : ℕ) :
    sourceCrossingClip N (firstIndexAfter (fun k => u k ω ∈ s) start) =
      hittingBtwn u s (min start N) N ω := by
  have hClipLe : sourceCrossingClip N (firstIndexAfter (fun k => u k ω ∈ s) start) ≤ N := by
    cases firstIndexAfter (fun k => u k ω ∈ s) start <;> simp [sourceCrossingClip]
  have hEq (i : ℕ) (hi : i < N) :
      sourceCrossingClip N (firstIndexAfter (fun k => u k ω ∈ s) start) ≤ i ↔
        hittingBtwn u s (min start N) N ω ≤ i := by
    rw [hittingBtwn_le_iff_of_lt i hi]
    have hClip : sourceCrossingClip N (firstIndexAfter (fun k => u k ω ∈ s) start) ≤ i ↔
        ∃ t, firstIndexAfter (fun k => u k ω ∈ s) start = some t ∧ t ≤ i := by
      cases h : firstIndexAfter (fun k => u k ω ∈ s) start with
      | none => simp [sourceCrossingClip, Nat.not_le.mpr hi]
      | some t => simp [sourceCrossingClip, min_le_iff, Nat.not_le.mpr hi]
    rw [hClip, sourceFirstIndexAfter_le_iff]
    constructor
    · rintro ⟨j, hsj, hji, hpj⟩
      exact ⟨j, ⟨(min_le_left _ _).trans hsj, hji⟩, hpj⟩
    · rintro ⟨j, ⟨hsj, hji⟩, hpj⟩
      have hmin : start ≤ j := by
        rw [min_le_iff] at hsj
        rcases hsj with hs | hN
        · exact hs
        · omega
      exact ⟨j, hmin, hji, hpj⟩
  apply le_antisymm
  · by_cases h : hittingBtwn u s (min start N) N ω < N
    · exact (hEq _ h).mpr le_rfl
    · exact hClipLe.trans (Nat.le_of_not_gt h)
  · by_cases h : sourceCrossingClip N (firstIndexAfter (fun k => u k ω ∈ s) start) < N
    · exact (hEq _ h).mp le_rfl
    · exact (hittingBtwn_le _).trans (Nat.le_of_not_gt h)

/-- One source recursion step, allowing an infinite previous time. -/
noncomputable def sourceNextHit (p : ℕ → Prop) : Option ℕ → Option ℕ
  | none => none
  | some start => firstIndexAfter p start

/-- The clipped source next-hit step equals the bounded hitting step. -/
theorem sourceNextHit_clip_eq
    {Ω β : Type*} (u : ℕ → Ω → β) (s : Set β) (ω : Ω) (N : ℕ) (prev : Option ℕ) :
    sourceCrossingClip N (sourceNextHit (fun k => u k ω ∈ s) prev) =
      hittingBtwn u s (sourceCrossingClip N prev) N ω := by
  cases prev with
  | none => simp [sourceNextHit, sourceCrossingClip, hittingBtwn_of_le le_rfl]
  | some start => exact sourceFirstIndexAfter_clip_eq_hitting u s ω start N

/-- Actual source high-passage recursion clipped at N is exactly the
bounded high-passage recursion. -/
theorem sourceCrossing_high_clip_eq
    {Ω : Type*} (X : ℕ → Ω → ℝ) (a b : ℝ) (ω : Ω) (N k : ℕ) :
    sourceCrossingClip N (upcrossingFirstPassageState (fun i => X i ω) a b k).2 =
      upperCrossingTime a b X N k ω := by
  induction k with
  | zero => simp [upcrossingFirstPassageState, sourceCrossingClip]
  | succ k ih =>
      change sourceCrossingClip N (sourceNextHit (fun j => X j ω ∈ Set.Ici b)
        (sourceNextHit (fun j => X j ω ∈ Set.Iic a)
          (upcrossingFirstPassageState (fun i => X i ω) a b k).2)) = _
      rw [sourceNextHit_clip_eq, sourceNextHit_clip_eq, ih, upperCrossingTime_succ_eq]
      rfl

/-- Actual source low-passage recursion clipped at N is the bounded lower
crossing after the preceding completed high passage. -/
theorem sourceCrossing_low_clip_eq
    {Ω : Type*} (X : ℕ → Ω → ℝ) (a b : ℝ) (ω : Ω) (N k : ℕ) :
    sourceCrossingClip N (upcrossingFirstPassageState (fun i => X i ω) a b (k + 1)).1 =
      lowerCrossingTime a b X N k ω := by
  change sourceCrossingClip N (sourceNextHit (fun j => X j ω ∈ Set.Iic a)
    (upcrossingFirstPassageState (fun i => X i ω) a b k).2) = _
  rw [sourceNextHit_clip_eq, sourceCrossing_high_clip_eq, lowerCrossingTime]

/-- Completed source crossings through n, indexed from source k=1. -/
noncomputable def sourceUpcrossingsAt (x : ℕ → ℝ) (a b : ℝ) (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), if ∃ t,
    (upcrossingFirstPassageState x a b (k + 1)).2 = some t ∧ t ≤ n then 1 else 0

/-- Exact source finite count equals bounded-recursion count strictly before
n+1; this establishes the inclusive terminal-time convention. -/
theorem sourceUpcrossingsAt_eq_bounded_count
    {Ω : Type*} (X : ℕ → Ω → ℝ) {a b : ℝ} (hab : a < b) (ω : Ω) (n : ℕ) :
    sourceUpcrossingsAt (fun i => X i ω) a b n = upcrossingsBefore a b X (n + 1) ω := by
  rw [upcrossingsBefore_eq_sum hab, Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel]
  unfold sourceUpcrossingsAt
  apply Finset.sum_congr rfl
  intro k hk
  have hIff : (∃ t, (upcrossingFirstPassageState (fun i => X i ω) a b (k + 1)).2 = some t ∧ t ≤ n) ↔
      upperCrossingTime a b X (n + 1) (k + 1) ω < n + 1 := by
    rw [← sourceCrossing_high_clip_eq]
    cases h : (upcrossingFirstPassageState (fun i => X i ω) a b (k + 1)).2 with
    | none => simp [sourceCrossingClip]
    | some t => simp [sourceCrossingClip]
  simp [Set.indicator, hIff, Nat.add_comm]

/-- Terms beyond the finite count range cannot have completed by n: actual
source high times increase by at least one at each crossing. -/
theorem sourceUpcrossingsAt_no_omitted_completions
    (x : ℕ → ℝ) {a b : ℝ} (hab : a < b) (n k : ℕ) (hk : n + 1 ≤ k) :
    ¬ ∃ t, (upcrossingFirstPassageState x a b (k + 1)).2 = some t ∧ t ≤ n := by
  rintro ⟨t, ht, htn⟩
  have hBound := upcrossingStateFrom_time_lower_bound x hab (k + 1) 0 t (by
    simpa only [upcrossingStateFrom_zero_eq_source] using ht)
  omega

/-- The finite natural count is exactly the source infinite sum of
completion indicators; all omitted terms vanish by the derived time bound. -/
theorem sourceUpcrossingsAt_eq_indicator_tsum
    (x : ℕ → ℝ) {a b : ℝ} (hab : a < b) (n : ℕ) :
    (sourceUpcrossingsAt x a b n : ℝ≥0∞) =
      ∑' k : ℕ, if ∃ t, (upcrossingFirstPassageState x a b (k + 1)).2 = some t ∧ t ≤ n
        then (1 : ℝ≥0∞) else 0 := by
  rw [tsum_eq_sum (s := Finset.range (n + 1)) (fun k hk => by
    have hNo := sourceUpcrossingsAt_no_omitted_completions x hab n k (by
      have hk' : ¬ k < n + 1 := by simpa only [Finset.mem_range] using hk
      omega)
    simp [hNo])]
  simp [sourceUpcrossingsAt]

end ProSto.Martingales
