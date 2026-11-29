import Mathlib

/-!
# First-hit times for an integer-valued right-continuous counting path

Source: `ch-poisson.tex`, proof of `pps-carac`, lines 926–931, where
`Tₖ = inf {t ≥ 0 | Nₜ ≥ k}` and the events `{Tₖ ≤ s}` are replaced by
`{k ≤ Nₛ}`.

Time is represented by `WithTop NNReal`; `⊤` is the value when the threshold is
never reached. The right-continuity hypothesis below is its discrete-valued
form: near each time, all sufficiently close future values equal the current
value. For a monotone path into discrete `ℕ`, ordinary right-continuity implies
this property. It ensures the threshold set is closed, so a nonempty threshold
set contains its infimum. No non-vacancy assumption is needed: the empty set
produces the time `⊤` and the event equivalence remains valid.
-/

open Set Filter Topology

namespace ProSto.Poisson.PpsFirstHitTime

/-- Times at which the path has reached level `k`. -/
def thresholdSet (N : NNReal → ℕ) (k : ℕ) : Set NNReal :=
  {t | k ≤ N t}

/-- The first time level `k` is reached, or `⊤` if it is never reached. -/
noncomputable def firstHitTime (N : NNReal → ℕ) (k : ℕ) : WithTop NNReal := by
  classical
  exact if h : (thresholdSet N k).Nonempty then
    ((sInf (thresholdSet N k) : NNReal) : WithTop NNReal) else ⊤

/-- Discrete right-continuity: a neighborhood of `s` contains no future value
    different from `N s`. This follows from right-continuity for a path into
    discrete `ℕ`. -/
def RightLocallyConstant (N : NNReal → ℕ) : Prop :=
  ∀ s, ∃ V : Set NNReal, V ∈ 𝓝 s ∧
    ∀ t ∈ V, s ≤ t → N t = N s

/-- Right-continuity of a path into discrete `ℕ` gives local constancy on the
    future side of each time. This is the exact form used to show that the
    threshold set is closed. -/
theorem rightContinuous_implies_rightLocallyConstant
    (N : NNReal → ℕ)
    (hcont : ∀ s, ContinuousWithinAt N (Ici s) s) :
    RightLocallyConstant N := by
  intro s
  let U : Set NNReal := N ⁻¹' {N s}
  have hsingle : {N s} ∈ 𝓝 (N s) :=
    (isOpen_discrete {N s}).mem_nhds (by simp)
  have hU : U ∈ 𝓝[Set.Ici s] s := by
    change N ⁻¹' {N s} ∈ 𝓝[Set.Ici s] s
    exact (hcont s).preimage_mem_nhdsWithin hsingle
  obtain ⟨V, hV, hVsub⟩ :=
    (mem_nhdsWithin_iff_exists_mem_nhds_inter).mp hU
  refine ⟨V, hV, ?_⟩
  intro t ht hst
  have hmem : t ∈ V ∩ Ici s := ⟨ht, hst⟩
  have hpre : t ∈ U := hVsub hmem
  change t ∈ N ⁻¹' {N s} at hpre
  exact Set.mem_singleton_iff.mp hpre

/-- The threshold set is closed for a monotone integer-valued path that is
    right-continuous in the discrete-valued sense. -/
theorem thresholdSet_isClosed
    (N : NNReal → ℕ) (k : ℕ)
    (hmono : Monotone N) (hright : RightLocallyConstant N) :
    IsClosed (thresholdSet N k) := by
  rw [← isOpen_compl_iff]
  rw [isOpen_iff_mem_nhds]
  intro s hs
  have hslt : N s < k := by
    simpa [thresholdSet] using hs
  obtain ⟨V, hV, hVright⟩ := hright s
  refine Filter.mem_of_superset hV ?_
  intro t ht
  have hnot : ¬ k ≤ N t := by
    by_cases hts : t ≤ s
    · exact not_le_of_gt (lt_of_le_of_lt (hmono hts) hslt)
    · have hst : s ≤ t := le_of_not_ge hts
      rw [hVright t ht hst]
      exact not_le_of_gt hslt
  simpa [thresholdSet] using hnot

/-- The threshold set contains its infimum whenever it is nonempty. This is
the attainment step needed to turn an infimum bound into an actual threshold
crossing. -/
theorem firstHitTime_mem_thresholdSet
    (N : NNReal → ℕ) (k : ℕ)
    (hmono : Monotone N) (hright : RightLocallyConstant N)
    (hne : (thresholdSet N k).Nonempty) :
    (sInf (thresholdSet N k)) ∈ thresholdSet N k := by
  have hclosed := thresholdSet_isClosed N k hmono hright
  have hbounded : BddBelow (thresholdSet N k) := ⟨0, by
    intro t ht
    exact bot_le⟩
  exact hclosed.csInf_mem hne hbounded

/-- Exact first-hit characterization: for finite `s`, the infimum hitting
time is at most `s` iff the level has already been reached at `s`. -/
theorem firstHitTime_le_iff
    (N : NNReal → ℕ) (k : ℕ)
    (hmono : Monotone N) (hright : RightLocallyConstant N)
    (s : NNReal) :
    firstHitTime N k ≤ (s : WithTop NNReal) ↔ k ≤ N s := by
  classical
  by_cases hne : (thresholdSet N k).Nonempty
  · simp only [firstHitTime, dite_eq_left hne]
    constructor
    · intro h
      have hhit := firstHitTime_mem_thresholdSet N k hmono hright hne
      have hle : sInf (thresholdSet N k) ≤ s := WithTop.coe_le_coe.mp h
      have hk : k ≤ N (sInf (thresholdSet N k)) := by
        simpa [thresholdSet] using hhit
      exact le_trans hk (hmono hle)
    · intro hs
      have hsSet : s ∈ thresholdSet N k := by simpa [thresholdSet] using hs
      have hbounded : BddBelow (thresholdSet N k) := ⟨0, by
        intro t ht
        exact bot_le⟩
      exact_mod_cast (csInf_le hbounded hsSet)
  · simp only [firstHitTime, dite_eq_right hne]
    constructor
    · intro h
      exfalso
      exact (not_lt_of_ge h) (WithTop.coe_lt_top s)
    · intro hs
      exfalso
      exact hne ⟨s, by simpa [thresholdSet] using hs⟩


/-- Source-facing form of the first-hit characterization, with right-
    continuity stated directly as continuity within the future half-line. -/
theorem firstHitTime_le_iff_of_rightContinuous
    (N : NNReal → ℕ) (k : ℕ)
    (hmono : Monotone N)
    (hcont : ∀ s, ContinuousWithinAt N (Ici s) s)
    (s : NNReal) :
    firstHitTime N k ≤ (s : WithTop NNReal) ↔ k ≤ N s := by
  exact firstHitTime_le_iff N k hmono
    (rightContinuous_implies_rightLocallyConstant N hcont) s

end ProSto.Poisson.PpsFirstHitTime
