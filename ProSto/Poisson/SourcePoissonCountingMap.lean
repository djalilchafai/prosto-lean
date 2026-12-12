import ProSto.Poisson.PpsWeakMarkovArrivalCounting
import Mathlib.MeasureTheory.MeasurableSpace.Constructions

/-!
# The actual measurable counting map of a waiting sequence

Source: `ch-poisson.tex:pps-markov-faible` and the PPS construction. Waits
are indexed from zero here. The search is total even on explosive or invalid
sequences; its default branch is zero. On every positive nonexplosive path
it is exactly the original counting construction and uses the closed-left,
open-right arrival convention, including jump times.
-/
open MeasureTheory Set
open scoped NNReal
noncomputable section
namespace ProSto.Poisson

/-- Actual finite arrival sum of the first n waits. -/
def sourcePoissonArrival (w : ℕ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ Finset.range n, w i

private def sourcePoissonSearch (w : ℕ → ℝ) (t : ℝ) (n : ℕ) : Prop :=
  t < sourcePoissonArrival w (n+1) ∨
    (n = 0 ∧ ∀ k, ¬ t < sourcePoissonArrival w (k+1))

private theorem sourcePoissonSearch_exists (w : ℕ → ℝ) (t : ℝ) :
    ∃ n, sourcePoissonSearch w t n := by
  by_cases h : ∃ n, t < sourcePoissonArrival w (n+1)
  · obtain ⟨n, hn⟩ := h
    exact ⟨n, Or.inl hn⟩
  · exact ⟨0, Or.inr ⟨rfl, by simpa using h⟩⟩

/-- Source counting map, with explicit zero convention on a nonterminating clock. -/
def sourcePoissonCount (w : ℕ → ℝ) (t : ℝ) : ℕ := by
  classical
  exact Nat.find (sourcePoissonSearch_exists w t)

/-- The full path uses exactly the same count at each nonnegative time. -/
def sourcePoissonPath (w : ℕ → ℝ) : ℝ≥0 → ℕ := fun t => sourcePoissonCount w t

theorem measurable_sourcePoissonArrival (n : ℕ) : Measurable (fun w => sourcePoissonArrival w n) := by
  unfold sourcePoissonArrival
  fun_prop

theorem measurable_sourcePoissonCount (t : ℝ) : Measurable (fun w => sourcePoissonCount w t) := by
  classical
  unfold sourcePoissonCount
  apply measurable_find (fun w => sourcePoissonSearch_exists w t)
  intro n
  change MeasurableSet {w : ℕ → ℝ | t < sourcePoissonArrival w (n+1) ∨
    (n = 0 ∧ ∀ k, ¬ t < sourcePoissonArrival w (k+1))}
  rw [Set.ofPred_or]
  apply MeasurableSet.union
  · exact measurableSet_lt measurable_const (measurable_sourcePoissonArrival _)
  · by_cases hn : n = 0
    · simp only [hn, true_and]
      change MeasurableSet {w : ℕ → ℝ | ∀ k, ¬ t < sourcePoissonArrival w (k+1)}
      have hI := MeasurableSet.iInter (fun k : ℕ =>
        (measurableSet_lt (measurable_const : Measurable (fun _ : ℕ → ℝ => t))
          (measurable_sourcePoissonArrival (k+1))).compl)
      simpa only [Set.compl_ofPred, Set.iInter_ofPred] using hI
    · simp only [hn, false_and]
      change MeasurableSet (∅ : Set (ℕ → ℝ))
      exact MeasurableSet.empty

theorem measurable_sourcePoissonPath : Measurable sourcePoissonPath :=
  measurable_pi_iff.mpr (fun t => measurable_sourcePoissonCount t)

/-- Zero-indexed arrivals coincide exactly with the source one-indexed sums. -/
theorem sourcePoissonArrival_eq_old (w : ℕ → ℝ) (n : ℕ) :
    sourcePoissonArrival w n = ppsArrivalTime (fun k => w (k-1)) n := by
  simp [sourcePoissonArrival, ppsArrivalTime]

/-- For a positive nonexplosive sequence the total count is the old actual count. -/
theorem sourcePoissonCount_eq_old (w : ℕ → ℝ) (t : ℝ)
    (hp : ∀ i, 0 < w i) (hu : ∀ x : ℝ, ∃ n, x < sourcePoissonArrival w n) :
    sourcePoissonCount w t =
      ppsCountFromWaits (fun k => w (k-1)) t (by simpa using hp)
        (by simpa only [sourcePoissonArrival_eq_old] using hu) := by
  classical
  unfold sourcePoissonCount ppsCountFromWaits
  apply Nat.find_congr'
  intro n
  have hex : ∃ k, t < sourcePoissonArrival w (k+1) := by
    obtain ⟨k, hk⟩ := hu t
    have hs := ppsArrivalTime_strictMono (fun k => w (k-1)) (by simpa using hp)
    exact ⟨k, hk.trans (by simpa only [sourcePoissonArrival_eq_old] using hs (Nat.lt_succ_self k))⟩
  simp only [sourcePoissonSearch, sourcePoissonArrival_eq_old]
  constructor
  · rintro (h | ⟨_, h⟩)
    · exact h
    · obtain ⟨k, hk⟩ := hex
      exact False.elim (h k (by simpa only [sourcePoissonArrival_eq_old] using hk))
  · exact Or.inl

/-- Actual count atoms, including t=0 and equality with an arrival time. -/
theorem sourcePoissonCount_eq_iff_bracket (w : ℕ → ℝ) (t : ℝ) (ht : 0 ≤ t)
    (hp : ∀ i, 0 < w i) (hu : ∀ x : ℝ, ∃ n, x < sourcePoissonArrival w n) (m : ℕ) :
    sourcePoissonCount w t = m ↔
      sourcePoissonArrival w m ≤ t ∧ t < sourcePoissonArrival w (m+1) := by
  rw [sourcePoissonCount_eq_old w t hp hu]
  simpa only [sourcePoissonArrival_eq_old] using
    ppsCountFromWaits_eq_iff_arrival_bracket (fun k => w (k-1)) t ht
      (by simpa using hp) (by simpa only [sourcePoissonArrival_eq_old] using hu) m

end ProSto.Poisson
