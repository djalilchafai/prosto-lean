import ProSto.Poisson.PpsCharacterizationInitialMarginal
import ProSto.Poisson.PpsCharacterizationOdeRightEndpoint

/-!
# Assemble the source quotient-to-Poisson-marginal argument

Source: `ch-poisson.tex:899–914`. This module composes the already separated
uniform quotient, probability-bound, initial-start, right-endpoint, derivative,
and integrating-factor steps. The increment-law identities and uniform
multi-jump remainder remain explicit upstream inputs.
-/

open MeasureTheory
open Filter
open scoped ENNReal
open scoped Topology

namespace ProSto.Poisson

/-- From the source's uniform right quotients and start condition, derive the
Poisson formula for every one-time marginal. The process-to-event-marginal
identity and probability bounds are stated explicitly; the increment laws
used to establish the quotients are still upstream premises. -/
theorem pps_marginals_formula_of_uniform_right_quotients
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (N : ℝ → Ω → ℕ) (p : ℝ → ℕ → ℝ) (rate : ℝ)
    (hStart : N 0 =ᵐ[μ] fun _ => 0)
    (hMarginal : ∀ t m, p t m = (μ {ω | N t ω = m}).toReal)
    (hRightZero : ∀ η : ℝ, 0 < η →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        ∀ s : ℝ, 0 ≤ s →
          |(p (s + ε) 0 - p s 0) / ε - (-rate * p s 0)| < η)
    (hRightPositive : ∀ m : ℕ, 0 < m → ∀ η : ℝ, 0 < η →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        ∀ s : ℝ, 0 ≤ s →
          |(p (s + ε) m - p s m) / ε -
            (-rate * p s m + rate * p s (m - 1))| < η) :
    ∀ m : ℕ, ∀ t : ℝ, 0 ≤ t →
      p t m = Real.exp (-rate * t) * (rate * t) ^ m / (m.factorial : ℝ) := by
  have hInitial := pps_initial_marginal_of_ae_start μ N p hStart
    (fun m => hMarginal 0 m)
  have hProbability : ∀ t, 0 ≤ t → ∀ m, 0 ≤ p t m ∧ p t m ≤ 1 := by
    intro t ht m
    rw [hMarginal t m]
    constructor
    · exact ENNReal.toReal_nonneg
    · exact ENNReal.toReal_le_of_le_ofReal zero_le_one
        (ENNReal.ofReal_one.symm ▸ MeasureTheory.prob_le_one)
  have hRightMarginal : ∀ m : ℕ, ∀ η : ℝ, 0 < η →
      ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
        ∀ s : ℝ, 0 ≤ s →
          |(p (s + ε) m - p s m) / ε -
            (if m = 0 then -rate * p s 0
             else -rate * p s m + rate * p s (m - 1))| < η := by
    intro m
    cases m with
    | zero =>
        intro η hη
        simpa using hRightZero η hη
    | succ m =>
        intro η hη
        have hm : 0 < m + 1 := by omega
        simpa [hm] using hRightPositive (m + 1) hm η hη
  have hEndpoint : ∀ m : ℕ,
      Tendsto (fun t : ℝ => p t m) (𝓝[>] (0 : ℝ)) (𝓝 (p 0 m)) := by
    intro m
    have hRightDrift : ∀ η : ℝ, 0 < η →
        ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
          ∀ s : ℝ, 0 ≤ s →
            |(p (s + ε) m - p s m) / ε -
              (if m = 0 then -rate * p s 0
               else -rate * p s m + rate * p s (m - 1))| < η :=
      hRightMarginal m
    exact pps_marginal_tendsto_zero_of_right_quotient
      (fun t => p t m)
      (fun s => if m = 0 then -rate * p s 0
        else -rate * p s m + rate * p s (m - 1)) hRightDrift
  have hDerivativeZero : ∀ t : ℝ, 0 < t →
      HasDerivAt (fun s => p s 0) (-rate * p t 0) t := by
    intro t ht
    exact pps_zero_count_hasDerivAt_from_probability rate p t ht
      hProbability hRightZero hRightPositive
  have hDerivativeSucc : ∀ m : ℕ, ∀ t : ℝ, 0 < t →
      HasDerivAt (fun s => p s (m + 1))
        (-rate * p t (m + 1) + rate * p t m) t := by
    intro m t ht
    have hm : 0 < m + 1 := by omega
    simpa [Nat.succ_sub_one] using
      pps_positive_count_hasDerivAt_from_probability rate (m + 1) hm p t ht
        hProbability hRightZero hRightPositive
  exact pps_all_marginals_ode_solution_right rate p hInitial hEndpoint
    hDerivativeZero hDerivativeSucc

end ProSto.Poisson
