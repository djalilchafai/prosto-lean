import Mathlib

/-!
# Bounded jump rates force divergence of reciprocal rates

Source: `ch-poisson.tex`, proof of `nonexpl`, lines 1540–1555. The course's
direct estimate is `1 / λ(Zₙ) ≥ 1 / C` when `λ ≤ C`; hence the reciprocal-rate
series cannot converge. This module formalizes only that deterministic
substep, not the stochastic non-explosion theorem.
-/

namespace ProSto.Poisson

open Filter
open scoped Topology

/-- If the jump rates are bounded above by a positive constant, the source's
termwise lower bound makes the reciprocal-rate series diverge along every
sequence of states. -/
theorem reciprocal_jump_rates_not_summable_of_bounded
    {E : Type*} (rate : E → ℝ) (states : ℕ → E) (C : ℝ)
    (hC : 0 < C) (hRatePos : ∀ z, 0 < rate z)
    (hRateBound : ∀ z, rate z ≤ C) :
    ¬ Summable (fun n => (rate (states n))⁻¹) := by
  intro hSummable
  have hLower : ∀ n, 1 / C ≤ (rate (states n))⁻¹ := by
    intro n
    simpa [one_div] using
      (one_div_le_one_div_of_le (hRatePos (states n)) (hRateBound (states n)))
  have hTermsTendstoZero :
      Tendsto (fun n => (rate (states n))⁻¹) atTop (𝓝 0) :=
    hSummable.tendsto_atTop_zero
  have hEventuallySmall :=
    (tendsto_order.1 hTermsTendstoZero).2 (1 / C) (one_div_pos.mpr hC)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hEventuallySmall
  have hStrict := hN N le_rfl
  have hAtN := hLower N
  linarith

end ProSto.Poisson
