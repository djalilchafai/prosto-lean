import ProSto.Poisson.NonSummableReciprocalRatesOnInfiniteVisits
import ProSto.Markov.InfiniteReturnsRecurrence

/-!
# Infinite returns from a recurrent starting state

Source: `ch-poisson.tex:1548–1555`, using the recurrence definition and
successive-return argument in `ch-markov.tex:804–812`. This module isolates
the single-state recurrence implication under the explicitly exposed
iterated strong-Markov contract.

The course's construction of the successive-return contract from the
canonical `construct-cm` path law, and the mixture over an initial law that
charges only recurrent states, remain separate interfaces; this theorem does
not silently assume either bridge.
-/

open MeasureTheory
open scoped ENNReal

namespace ProSto.Poisson

/-- The ENNReal visit-count convention used by the Markov recurrence module
is infinite exactly when the corresponding set of visit times is infinite. -/
theorem infiniteVisitSet_of_pathInfiniteVisits
    {E : Type*} [DecidableEq E] (x : E) (ω : ℕ → E)
    (hω : ω ∈ ProSto.Markov.pathInfiniteVisitsSet x) :
    Set.Infinite {n : ℕ | ω n = x} := by
  classical
  by_contra hInfinite
  have hFinite : ({n : ℕ | ω n = x} : Set ℕ).Finite := Set.not_infinite.mp hInfinite
  let s := hFinite.toFinset
  have hsum : (∑' n : ℕ, if ω n = x then (1 : ℝ≥0∞) else 0) =
      ∑ n ∈ s, (if ω n = x then (1 : ℝ≥0∞) else 0) := by
    apply tsum_eq_sum
    intro n hn
    have hnot : ω n ≠ x := by
      intro heq
      exact hn (by simp [s, hFinite.mem_toFinset, heq])
    simp [hnot]
  have hbound : (∑ n ∈ s, (if ω n = x then (1 : ℝ≥0∞) else 0)) ≤ s.card := by
    calc
      _ ≤ ∑ _n ∈ s, (1 : ℝ≥0∞) := Finset.sum_le_sum fun n hn => by
        split_ifs <;> simp
      _ = s.card := by simp
  have hlt : (∑ n ∈ s, (if ω n = x then (1 : ℝ≥0∞) else 0)) < ⊤ :=
    lt_of_le_of_lt hbound (ENNReal.natCast_lt_top s.card)
  have htop : (∑ n ∈ s, (if ω n = x then (1 : ℝ≥0∞) else 0)) = ⊤ := by
    have hcount := hω
    change (∑' n : ℕ, if ω n = x then (1 : ℝ≥0∞) else 0) = ⊤ at hcount
    rw [hsum] at hcount
    exact hcount
  exact (ne_of_lt hlt) htop

/-- Starting from a recurrent state, the positive-time visit count is
infinite almost surely, provided the successive-return strong-Markov
calculation is available. -/
theorem recurrent_start_has_infinite_visit_count_ae
    {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E]
    [Countable E] [DecidableEq E]
    (P : E → Measure (ℕ → E))
    (T : E → (ℕ → E) → Option ℕ)
    (x : E) (hProb : IsProbabilityMeasure (P x))
    (hReturn : ProSto.Markov.SuccessiveReturnMarkovContract P T x)
    (hRecurrent : ProSto.Markov.returnProbability P T x x = 1) :
    ∀ᵐ ω ∂(P x), ω ∈ ProSto.Markov.pathInfiniteVisitsSet x := by
  have hVisits : P x (ProSto.Markov.pathInfiniteVisitsSet x) = 1 :=
    ProSto.Markov.probability_infiniteReturns_eq_one_of_rho_eq_one
      P T x hProb hReturn hRecurrent
  have hBad : P x (ProSto.Markov.pathInfiniteVisitsSet x)ᶜ = 0 := by
    rw [measure_compl (ProSto.Markov.pathInfiniteVisitsSet_measurable x)
      (by simp [hVisits])]
    rw [hProb.measure_univ, hVisits]
    simp
  filter_upwards [ae_iff.mpr hBad] with ω hω
  exact hω

/-- Source consequence: under the same recurrent-start assumptions, infinitely
many returns contribute the same positive reciprocal rate, so the reciprocal
rate series is not summable almost surely. -/
theorem reciprocal_rates_not_summable_ae_of_recurrent_start
    {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E]
    [Countable E] [DecidableEq E]
    (P : E → Measure (ℕ → E))
    (T : E → (ℕ → E) → Option ℕ)
    (x : E) (hProb : IsProbabilityMeasure (P x))
    (hReturn : ProSto.Markov.SuccessiveReturnMarkovContract P T x)
    (hRecurrent : ProSto.Markov.returnProbability P T x x = 1)
    (rate : E → ℝ) (hRatePos : ∀ z, 0 < rate z) :
    ∀ᵐ ω ∂(P x), ¬ Summable (fun n => (rate (ω n))⁻¹) := by
  filter_upwards [recurrent_start_has_infinite_visit_count_ae P T x hProb
    hReturn hRecurrent] with ω hVisits
  exact reciprocal_rates_not_summable_of_infinite_visits rate ω x
    (hRatePos x) (infiniteVisitSet_of_pathInfiniteVisits x ω hVisits)

end ProSto.Poisson
