import ProSto.Markov.InverseCdfThresholdExists

/-!
# The discrete inverse-CDF index is the first reached threshold

Source: `ch-markov.tex`, proof of `construct-cm`, lines 1091–1094. Starting
from the finite-threshold existence result, this module implements the
source's minimum by `Nat.find` and records both its threshold property and
minimality. It does not yet prove measurability or the uniform pushforward
law of the resulting sampler.
-/

open scoped ENNReal

namespace ProSto.Markov

/-- The cumulative mass through the source endpoint `m`. -/
noncomputable def inverseCdfCumulativeMass (p : ℕ → ℝ≥0∞) (m : ℕ) : ℝ≥0∞ :=
  ∑ k ∈ Finset.range (m + 1), p k

/-- The first endpoint at which the cumulative mass reaches `u`, matching
the minimum in the course's inverse-CDF formula. -/
noncomputable def inverseCdfThresholdIndex
    (p : ℕ → ℝ≥0∞) (u : ℝ≥0∞)
    (hp : ∑' k, p k = 1) (hu₀ : 0 < u) (hu₁ : u < 1) : ℕ :=
  Nat.find (exists_finite_cumulative_mass_ge_threshold p hp u hu₀ hu₁)

/-- The selected inverse-CDF endpoint reaches the requested cumulative mass. -/
theorem inverseCdfThresholdIndex_reaches
    (p : ℕ → ℝ≥0∞) (u : ℝ≥0∞)
    (hp : ∑' k, p k = 1) (hu₀ : 0 < u) (hu₁ : u < 1) :
    u ≤ inverseCdfCumulativeMass p
      (inverseCdfThresholdIndex p u hp hu₀ hu₁) := by
  exact Nat.find_spec
    (exists_finite_cumulative_mass_ge_threshold p hp u hu₀ hu₁)

/-- Every endpoint whose cumulative mass reaches `u` is at least the selected
index, which is the source's minimality property. -/
theorem inverseCdfThresholdIndex_le_of_reaches
    (p : ℕ → ℝ≥0∞) (u : ℝ≥0∞)
    (hp : ∑' k, p k = 1) (hu₀ : 0 < u) (hu₁ : u < 1)
    (m : ℕ) (hm : u ≤ inverseCdfCumulativeMass p m) :
    inverseCdfThresholdIndex p u hp hu₀ hu₁ ≤ m := by
  exact Nat.find_min'
    (exists_finite_cumulative_mass_ge_threshold p hp u hu₀ hu₁) hm

/-- No earlier endpoint reaches the threshold. -/
theorem inverseCdfThresholdIndex_before_not_reached
    (p : ℕ → ℝ≥0∞) (u : ℝ≥0∞)
    (hp : ∑' k, p k = 1) (hu₀ : 0 < u) (hu₁ : u < 1)
    (k : ℕ) (hk : k < inverseCdfThresholdIndex p u hp hu₀ hu₁) :
    ¬ u ≤ inverseCdfCumulativeMass p k := by
  exact Nat.find_min
    (exists_finite_cumulative_mass_ge_threshold p hp u hu₀ hu₁) hk

end ProSto.Markov
