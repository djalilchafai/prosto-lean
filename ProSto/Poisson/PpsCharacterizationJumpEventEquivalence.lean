import Mathlib
import ProSto.Poisson.PpsFirstHitTime

/-!
# Threshold-event identity for Poisson jump times

Source: `ch-poisson.tex`, proof of `pps-carac`, final implication
(iii) ⇒ (i), displayed event identity at lines 930–932.

The source defines `T k = inf {t ≥ 0 | N t ≥ k}` and rewrites the event
that the first `n` jumps occur before the prescribed times and the next jump
after `t_n`. The first theorem isolates the pathwise rewrite under an explicit
threshold characterization. The source-facing theorem derives that premise
from the infimum definition, monotonicity and right-continuity, with `⊤` for
a level never reached. No probability-law transfer is claimed.
-/

open MeasureTheory

namespace ProSto.Poisson.PpsCharacterizationJumpEventEquivalence

/-- The event rewrite used to recover the first jump times from the values of
    a counting path on a finite time grid. `hHit` records the defining
    threshold property of each jump time. -/
theorem firstJumpEvent_iff_gridCounts
    {Ω : Type*} {n : ℕ}
    (N : Ω → ℝ → ℕ) (T : Ω → ℕ → ℝ) (t : Fin n → ℝ)
    (hn : 0 < n)
    (hHit : ∀ ω k s, T ω k ≤ s ↔ k ≤ N ω s) :
    (∀ ω, (∀ i : Fin n, T ω (i.val + 1) ≤ t i) ∧
      T ω (n + 1) > t ⟨n - 1, by omega⟩) ↔
    (∀ ω, (∀ i : Fin n, i.val + 1 ≤ N ω (t i)) ∧
      N ω (t ⟨n - 1, by omega⟩) = n) := by
  constructor
  · intro h ω
    rcases h ω with ⟨hBefore, hAfter⟩
    refine ⟨?_, ?_⟩
    · intro i
      exact (hHit ω (i.val + 1) (t i)).1 (hBefore i)
    · have hnot : ¬ n + 1 ≤ N ω (t ⟨n - 1, by omega⟩) := by
        intro hn
        have : T ω (n + 1) ≤ t ⟨n - 1, by omega⟩ :=
          (hHit ω (n + 1) _).2 hn
        linarith
      have hlastidx : (⟨n - 1, by omega⟩ : Fin n).val + 1 = n := by simp; omega
      have hlast : T ω n ≤ t ⟨n - 1, by omega⟩ := by
        simpa [hlastidx] using hBefore ⟨n - 1, by omega⟩
      have hge : n ≤ N ω (t ⟨n - 1, by omega⟩) :=
        (hHit ω n _).1 hlast
      omega
  · intro h ω
    rcases h ω with ⟨hCounts, hTotal⟩
    refine ⟨?_, ?_⟩
    · intro i
      exact (hHit ω (i.val + 1) (t i)).2 (hCounts i)
    · have hnot : ¬ n + 1 ≤ N ω (t ⟨n - 1, by omega⟩) := by rw [hTotal]; omega
      have : ¬ T ω (n + 1) ≤ t ⟨n - 1, by omega⟩ :=
        fun htime => hnot ((hHit ω (n + 1) _).1 htime)
      linarith


/-- Source-facing event identity: instantiate the first-hit characterization
    from monotonicity and right-continuity of each path, rather than assuming
    `T k ≤ s ↔ k ≤ N s` as a separate premise. The time variable is `NNReal`
    and the first-hit time is `WithTop NNReal`, so a level never reached is
    represented by `⊤`. -/
theorem firstJumpEvent_iff_gridCounts_of_rightContinuous
    {Ω : Type*} {n : ℕ}
    (N : Ω → NNReal → ℕ) (t : Fin n → NNReal)
    (hn : 0 < n)
    (hmono : ∀ ω, Monotone (N ω))
    (hcont : ∀ ω s, ContinuousWithinAt (N ω) (Set.Ici s) s) :
    (∀ ω, (∀ i : Fin n,
        ProSto.Poisson.PpsFirstHitTime.firstHitTime (N ω) (i.val + 1) ≤
          (t i : WithTop NNReal)) ∧
      ProSto.Poisson.PpsFirstHitTime.firstHitTime (N ω) (n + 1) >
        (t ⟨n - 1, by omega⟩ : WithTop NNReal)) ↔
    (∀ ω, (∀ i : Fin n, i.val + 1 ≤ N ω (t i)) ∧
      N ω (t ⟨n - 1, by omega⟩) = n) := by
  constructor
  · intro h ω
    rcases h ω with ⟨hBefore, hAfter⟩
    have hHit (k : ℕ) (s : NNReal) :
        ProSto.Poisson.PpsFirstHitTime.firstHitTime (N ω) k ≤
          (s : WithTop NNReal) ↔ k ≤ N ω s :=
      ProSto.Poisson.PpsFirstHitTime.firstHitTime_le_iff_of_rightContinuous
        (N ω) k (hmono ω) (hcont ω) s
    refine ⟨?_, ?_⟩
    · intro i
      exact (hHit (i.val + 1) (t i)).1 (hBefore i)
    · have hnot : ¬ n + 1 ≤ N ω (t ⟨n - 1, by omega⟩) := by
        intro hnHit
        have htime := (hHit (n + 1) (t ⟨n - 1, by omega⟩)).2 hnHit
        exact (not_lt_of_ge htime) hAfter
      have hlastidx : (⟨n - 1, by omega⟩ : Fin n).val + 1 = n := by simp; omega
      have hlast : ProSto.Poisson.PpsFirstHitTime.firstHitTime (N ω) n ≤
          (t ⟨n - 1, by omega⟩ : WithTop NNReal) := by
        simpa [hlastidx] using hBefore ⟨n - 1, by omega⟩
      have hge : n ≤ N ω (t ⟨n - 1, by omega⟩) :=
        (hHit n (t ⟨n - 1, by omega⟩)).1 hlast
      omega
  · intro h ω
    rcases h ω with ⟨hCounts, hTotal⟩
    have hHit (k : ℕ) (s : NNReal) :
        ProSto.Poisson.PpsFirstHitTime.firstHitTime (N ω) k ≤
          (s : WithTop NNReal) ↔ k ≤ N ω s :=
      ProSto.Poisson.PpsFirstHitTime.firstHitTime_le_iff_of_rightContinuous
        (N ω) k (hmono ω) (hcont ω) s
    refine ⟨?_, ?_⟩
    · intro i
      exact (hHit (i.val + 1) (t i)).2 (hCounts i)
    · have hnot : ¬ n + 1 ≤ N ω (t ⟨n - 1, by omega⟩) := by
        rw [hTotal]
        omega
      have htime : ¬ ProSto.Poisson.PpsFirstHitTime.firstHitTime (N ω) (n + 1) ≤
          (t ⟨n - 1, by omega⟩ : WithTop NNReal) :=
        fun hle => hnot ((hHit (n + 1) (t ⟨n - 1, by omega⟩)).1 hle)
      exact lt_of_not_ge htime


/-- One-path form of the source event identity, under monotonicity and
right-continuity of that trajectory. -/
theorem firstJumpEvent_at_iff_gridCounts_at_of_rightContinuous
    (N : NNReal → ℕ) (t : Fin n → NNReal)
    (hn : 0 < n)
    (hmono : Monotone N)
    (hcont : ∀ s, ContinuousWithinAt N (Set.Ici s) s) :
    ((∀ i : Fin n,
        ProSto.Poisson.PpsFirstHitTime.firstHitTime N (i.val + 1) ≤
          (t i : WithTop NNReal)) ∧
      ProSto.Poisson.PpsFirstHitTime.firstHitTime N (n + 1) >
        (t ⟨n - 1, by omega⟩ : WithTop NNReal)) ↔
    ((∀ i : Fin n, i.val + 1 ≤ N (t i)) ∧
      N (t ⟨n - 1, by omega⟩) = n) := by
  have hHit (k : ℕ) (s : NNReal) :
      ProSto.Poisson.PpsFirstHitTime.firstHitTime N k ≤
        (s : WithTop NNReal) ↔ k ≤ N s :=
    ProSto.Poisson.PpsFirstHitTime.firstHitTime_le_iff_of_rightContinuous
      N k hmono hcont s
  constructor
  · rintro ⟨hBefore, hAfter⟩
    refine ⟨?_, ?_⟩
    · intro i
      exact (hHit (i.val + 1) (t i)).1 (hBefore i)
    · have hnot : ¬ n + 1 ≤ N (t ⟨n - 1, by omega⟩) := by
        intro hnHit
        have htime := (hHit (n + 1) (t ⟨n - 1, by omega⟩)).2 hnHit
        exact (not_lt_of_ge htime) hAfter
      have hlastidx : (⟨n - 1, by omega⟩ : Fin n).val + 1 = n := by simp; omega
      have hlast : ProSto.Poisson.PpsFirstHitTime.firstHitTime N n ≤
          (t ⟨n - 1, by omega⟩ : WithTop NNReal) := by
        simpa [hlastidx] using hBefore ⟨n - 1, by omega⟩
      have hge : n ≤ N (t ⟨n - 1, by omega⟩) :=
        (hHit n (t ⟨n - 1, by omega⟩)).1 hlast
      omega
  · rintro ⟨hCounts, hTotal⟩
    refine ⟨?_, ?_⟩
    · intro i
      exact (hHit (i.val + 1) (t i)).2 (hCounts i)
    · have hnot : ¬ n + 1 ≤ N (t ⟨n - 1, by omega⟩) := by
        rw [hTotal]
        omega
      have htime : ¬ ProSto.Poisson.PpsFirstHitTime.firstHitTime N (n + 1) ≤
          (t ⟨n - 1, by omega⟩ : WithTop NNReal) :=
        fun hle => hnot ((hHit (n + 1) (t ⟨n - 1, by omega⟩)).1 hle)
      exact lt_of_not_ge htime

/-- Event that the first `n` thresholds are reached before their grid times,
    with the next threshold unreached at the last grid time. -/
def firstJumpEvent
    {Ω : Type*} {n : ℕ} (N : Ω → NNReal → ℕ) (t : Fin n → NNReal) (hn : 0 < n) : Set Ω :=
  {ω | (∀ i : Fin n,
      ProSto.Poisson.PpsFirstHitTime.firstHitTime (N ω) (i.val + 1) ≤
        (t i : WithTop NNReal)) ∧
    ProSto.Poisson.PpsFirstHitTime.firstHitTime (N ω) (n + 1) >
      (t ⟨n - 1, by omega⟩ : WithTop NNReal)}

/-- The equivalent count event at the finite grid. -/
def gridCountEvent
    {Ω : Type*} {n : ℕ} (N : Ω → NNReal → ℕ) (t : Fin n → NNReal) (hn : 0 < n) : Set Ω :=
  {ω | (∀ i : Fin n, i.val + 1 ≤ N ω (t i)) ∧
    N ω (t ⟨n - 1, by omega⟩) = n}

/-- Measurability of the finite-grid count event follows from measurability of
    the process at the sampled times. Since `ℕ` has the discrete measurable
    structure, all threshold and singleton events are measurable. -/
theorem gridCountEvent_measurable
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (N : Ω → NNReal → ℕ) (t : Fin n → NNReal) (hn : 0 < n)
    (hN : ∀ i, Measurable (fun ω => N ω (t i))) :
    MeasurableSet (gridCountEvent N t hn) := by
  let last : Fin n := ⟨n - 1, by omega⟩
  have hcount (i : Fin n) : MeasurableSet {ω | i.val + 1 ≤ N ω (t i)} := by
    have hthreshold : MeasurableSet {m : ℕ | i.val + 1 ≤ m} :=
      MeasurableSet.of_discrete
    exact hthreshold.preimage (hN i)
  have hset : {ω | ∀ i : Fin n, i.val + 1 ≤ N ω (t i)} =
      ⋂ i : Fin n, {ω | i.val + 1 ≤ N ω (t i)} := by
    ext ω
    simp
  have hall : MeasurableSet {ω | ∀ i : Fin n, i.val + 1 ≤ N ω (t i)} := by
    rw [hset]
    exact MeasurableSet.iInter hcount
  have hlast : MeasurableSet {ω | N ω (t last) = n} := by
    have hsingleton : MeasurableSet {m : ℕ | m = n} := MeasurableSet.of_discrete
    exact hsingleton.preimage (hN last)
  change MeasurableSet {ω | (∀ i : Fin n, i.val + 1 ≤ N ω (t i)) ∧
    N ω (t last) = n}
  have hand : {ω | (∀ i : Fin n, i.val + 1 ≤ N ω (t i)) ∧
      N ω (t last) = n} =
      {ω | ∀ i : Fin n, i.val + 1 ≤ N ω (t i)} ∩
        {ω | N ω (t last) = n} := by
    ext ω
    simp
  rw [hand]
  exact hall.inter hlast

/-- Probability-level bridge for the source's displayed event identity.
    Monotonicity and right-continuity are required only almost surely, as in the
    theorem's path assumptions. Measurability of the first-hit event is stated
    explicitly; in applications it comes from measurability of the jump-time
    variables. -/
theorem firstJumpEvent_measure_eq_gridCountEvent
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (N : Ω → NNReal → ℕ) (t : Fin n → NNReal)
    (hn : 0 < n)
    (hmono : ∀ᵐ ω ∂μ, Monotone (N ω))
    (hcont : ∀ᵐ ω ∂μ, ∀ s, ContinuousWithinAt (N ω) (Set.Ici s) s)
    (hN : ∀ i, Measurable (fun ω => N ω (t i)))
    (hFirstMeas : MeasurableSet (firstJumpEvent N t hn)) :
    MeasurableSet (firstJumpEvent N t hn) ∧
      MeasurableSet (gridCountEvent N t hn) ∧
      μ (firstJumpEvent N t hn) = μ (gridCountEvent N t hn) := by
  have hgrid : MeasurableSet (gridCountEvent N t hn) :=
    gridCountEvent_measurable N t hn hN
  have hevents : firstJumpEvent N t hn =ᵐ[μ] gridCountEvent N t hn := by
    filter_upwards [hmono, hcont] with ω hmonoω hcontω
    exact propext (firstJumpEvent_at_iff_gridCounts_at_of_rightContinuous
      (N ω) t hn hmonoω hcontω)
  exact ⟨hFirstMeas, hgrid, MeasureTheory.measure_congr hevents⟩

end ProSto.Poisson.PpsCharacterizationJumpEventEquivalence
