import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# A discrete inverse-CDF threshold is attained at a finite index

Source: `ch-markov.tex`, proof of `construct-cm`, lines 1094–1101. The course
defines the inverse-CDF sample by the minimum index whose cumulative mass is
at least `u`. This file proves the prerequisite that this set is nonempty
when the probability masses sum to one and `0 < u < 1`. Minimality and the
pushforward/uniform-law calculation are not included.
-/

open scoped ENNReal

namespace ProSto.Markov

/-- Every strict interior probability threshold is reached by some finite
cumulative sum of a countable probability mass function. The index `n` here
denotes the source endpoint `m=n−1`, since `range n` lists `0,…,n−1`. -/
theorem exists_finite_cumulative_mass_ge_threshold
    (p : ℕ → ℝ≥0∞) (hp : ∑' k, p k = 1)
    (u : ℝ≥0∞) (hu₀ : 0 < u) (hu₁ : u < 1) :
    ∃ m, u ≤ ∑ k ∈ Finset.range (m + 1), p k := by
  have hsup : (⨆ n, ∑ k ∈ Finset.range n, p k) = 1 := by
    rw [← ENNReal.tsum_eq_iSup_nat]
    exact hp
  have hex : ∃ n, u ≤ ∑ k ∈ Finset.range n, p k := by
    by_contra h
    have hle : ∀ n, (∑ k ∈ Finset.range n, p k) ≤ u := by
      intro n
      apply le_of_not_ge
      intro hn
      exact h ⟨n, hn⟩
    have hbound : (⨆ n, ∑ k ∈ Finset.range n, p k) ≤ u := iSup_le hle
    rw [hsup] at hbound
    exact (not_le_of_gt hu₁) hbound
  obtain ⟨n, hn⟩ := hex
  have hnpos : 0 < n := by
    by_contra hnot
    have hnzero : n = 0 := Nat.eq_zero_of_not_pos hnot
    subst n
    simpa using (not_le_of_gt hu₀) hn
  refine ⟨n - 1, ?_⟩
  simpa [Nat.sub_add_cancel hnpos] using hn

end ProSto.Markov
