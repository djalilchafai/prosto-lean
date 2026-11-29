import Mathlib.Probability.Process.Adapted
import Mathlib.Probability.Process.Filtration

/-!
# Measurability of the first crossing event in Doob's maximal inequality

Source: `ch-martingales.tex`, proof of `doobmaxineq` (i), lines 1537–1540.
For a positive adapted process `X` and threshold `r`, the source identifies
`{T = k}` with the event that `X_k ≥ r` while every earlier `X_j` is below
`r`, and states that this event belongs to `ℱ_k`. This module formalizes only
that measurability step. It does not prove the maximal inequality or use a
stopping-time theorem to replace the displayed event calculation.
-/

open MeasureTheory

namespace ProSto.Martingales

/-- The event that `k` is the first index at which `X` reaches the threshold
`r`; this is the source's explicit description of `{T = k}`. -/
def doobFirstHitAt {Ω : Type*} (X : ℕ → Ω → ℝ) (r : ℝ) (k : ℕ) : Set Ω :=
  {ω | r ≤ X k ω ∧ ∀ j ∈ Finset.range k, X j ω < r}

/-- For an adapted process, the first crossing event at time `k` is measurable
with respect to `ℱ_k`, as asserted in the first step of `doobmaxineq` (i). -/
theorem doob_first_hit_event_measurable
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ)
    (hX : Adapted ℱ X) (r : ℝ) (k : ℕ) :
    MeasurableSet[ℱ k] (doobFirstHitAt X r k) := by
  have hCurrent : MeasurableSet[ℱ k] {ω | r ≤ X k ω} := by
    exact measurableSet_Ici.preimage (hX k)
  have hPast : MeasurableSet[ℱ k]
      {ω | ∀ j ∈ Finset.range k, X j ω < r} := by
    rw [show {ω | ∀ j ∈ Finset.range k, X j ω < r} =
        ⋂ j : ℕ, {ω | j ∈ Finset.range k → X j ω < r} by
          ext ω
          simp]
    apply MeasurableSet.iInter
    intro j
    by_cases hj : j < k
    · have hXj : Measurable[ℱ k] (X j) := hX.measurable_le (Nat.le_of_lt hj)
      have hset : MeasurableSet[ℱ k] {ω | X j ω < r} :=
        measurableSet_lt hXj measurable_const
      simpa [Finset.mem_range, hj] using hset
    · simp [Finset.mem_range, hj]
  change MeasurableSet[ℱ k]
    ({ω | r ≤ X k ω} ∩ {ω | ∀ j ∈ Finset.range k, X j ω < r})
  exact hCurrent.inter hPast

end ProSto.Martingales
