import Mathlib

/-!
# Repeated visits force divergence of reciprocal rates

Source: `ch-poisson.tex`, proof of `nonexpl`, lines 1548–1555. On the event
that the embedded chain visits its initial state infinitely often, the course
uses the positive contribution `1 / λ(Z₀)` at each such visit. This file
formalizes only that deterministic pathwise step.
-/

namespace ProSto.Poisson

open Filter
open scoped Topology

/-- If a state is visited infinitely often and its rate is positive, then the
series of reciprocal rates along the path is not summable. The proof follows
the source by contradicting the necessary convergence of summable terms to
zero at the repeated visits. -/
theorem reciprocal_rates_not_summable_of_infinite_visits
    {E : Type*} (rate : E → ℝ) (states : ℕ → E) (z₀ : E)
    (hRatePos : 0 < rate z₀)
    (hVisits : Set.Infinite {n : ℕ | states n = z₀}) :
    ¬ Summable (fun n => (rate (states n))⁻¹) := by
  intro hSummable
  have hTermsTendstoZero :
      Tendsto (fun n => (rate (states n))⁻¹) atTop (𝓝 0) :=
    hSummable.tendsto_atTop_zero
  have hRepeatedValuePos : 0 < (rate z₀)⁻¹ := inv_pos.mpr hRatePos
  have hEventuallySmall :=
    (tendsto_order.1 hTermsTendstoZero).2 ((rate z₀)⁻¹) hRepeatedValuePos
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hEventuallySmall
  obtain ⟨n, hnVisit, hnN⟩ := hVisits.exists_gt N
  have hSmall := hN n (Nat.le_of_lt hnN)
  rw [hnVisit] at hSmall
  exact (lt_irrefl ((rate z₀)⁻¹)) hSmall

end ProSto.Poisson
