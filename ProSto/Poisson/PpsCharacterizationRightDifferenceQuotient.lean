import Mathlib

/-!
# Uniform right-difference quotient in the proof of `pps-carac`

Source: `ch-poisson.tex:899–910`, implication (iv)⇒(iii). The finite
convolution is grouped into its zero-jump term, one-jump term, and the
remaining multi-jump contribution. Substituting the two first-order
expansions and the uniform multi-jump remainder gives the displayed right
difference quotient with a uniform `o(1)` error. The convolution identity,
probability bounds and multi-jump remainder are explicit interfaces; this
module performs the source's calculation and does not solve the resulting
ODE.
-/

open Filter
open scoped Topology

namespace ProSto.Poisson

/-- Uniform right-difference quotient calculated from the source convolution.
The `convolutionSplit` premise is the finite convolution with its `k=0`,
`k=1`, and `k≥2` terms collected. `remainderSmall` is the uniform estimate
for that collected multi-jump contribution divided by ε. -/
theorem pps_uniform_right_difference_quotient
    (rate : ℝ) (m : ℕ) (hm : 0 < m)
    (p : ℝ → ℕ → ℝ) (qZero qOne : ℝ → ℝ)
    (zeroError oneError : ℝ → ℝ) (multiRemainder : ℝ → ℝ → ℝ)
    (hProbability : ∀ t j, 0 ≤ p t j ∧ p t j ≤ 1)
    (hZeroExpansion :
      (fun ε : ℝ => zeroError ε) =o[𝓝[>] (0 : ℝ)] fun ε => ε)
    (hOneExpansion :
      (fun ε : ℝ => oneError ε) =o[𝓝[>] (0 : ℝ)] fun ε => ε)
    (hQZero : ∀ ε, qZero ε = 1 - rate * ε + zeroError ε)
    (hQOne : ∀ ε, qOne ε = rate * ε + oneError ε)
    (convolutionSplit : 1 ≤ m → ∀ t ε,
      p (t + ε) m = qZero ε * p t m + qOne ε * p t (m - 1) +
        multiRemainder t ε)
    (remainderSmall : ∀ η : ℝ, 0 < η →
      ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
        ∀ t : ℝ, |multiRemainder t ε / ε| < η) :
    ∀ η : ℝ, 0 < η →
      ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
        ∀ t : ℝ,
          |((p (t + ε) m - p t m) / ε) -
            (-rate * p t m + rate * p t (m - 1))| < η := by
  intro η hη
  have hThird : 0 < η / 3 := by linarith
  have hZeroSmall : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      |zeroError ε| / |ε| < η / 3 := by
    filter_upwards [hZeroExpansion.tendsto_div_nhds_zero.eventually
      (Metric.ball_mem_nhds 0 hThird)] with ε hε
    simpa [Real.dist_eq] using hε
  have hOneSmall : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      |oneError ε| / |ε| < η / 3 := by
    filter_upwards [hOneExpansion.tendsto_div_nhds_zero.eventually
      (Metric.ball_mem_nhds 0 hThird)] with ε hε
    simpa [Real.dist_eq] using hε
  filter_upwards [hZeroSmall, hOneSmall, remainderSmall (η / 3) hThird,
      self_mem_nhdsWithin] with ε hZeroSmallε hOneSmallε hRemainderSmall hε
  change 0 < ε at hε
  intro t
  have hP0 := hProbability t m
  have hP1 := hProbability t (m - 1)
  have hAlg :
      ((p (t + ε) m - p t m) / ε) -
          (-rate * p t m + rate * p t (m - 1)) =
        p t m * (zeroError ε / ε) +
          p t (m - 1) * (oneError ε / ε) + multiRemainder t ε / ε := by
    have hmOne : 1 ≤ m := by omega
    rw [convolutionSplit hmOne t ε, hQZero ε, hQOne ε]
    field_simp [ne_of_gt hε]
    ring_nf
  have hZeroTerm : |p t m * (zeroError ε / ε)| < η / 3 := by
    have hpabs : |p t m| ≤ 1 := by simpa [abs_of_nonneg hP0.1] using hP0.2
    calc
      |p t m * (zeroError ε / ε)| =
          |p t m| * (|zeroError ε| / |ε|) := by rw [abs_mul, abs_div]
      _ ≤ 1 * (|zeroError ε| / |ε|) :=
        mul_le_mul_of_nonneg_right hpabs (div_nonneg (abs_nonneg _) (abs_nonneg _))
      _ < η / 3 := by simpa
  have hOneTerm : |p t (m - 1) * (oneError ε / ε)| < η / 3 := by
    have hpabs : |p t (m - 1)| ≤ 1 := by simpa [abs_of_nonneg hP1.1] using hP1.2
    calc
      |p t (m - 1) * (oneError ε / ε)| =
          |p t (m - 1)| * (|oneError ε| / |ε|) := by rw [abs_mul, abs_div]
      _ ≤ 1 * (|oneError ε| / |ε|) :=
        mul_le_mul_of_nonneg_right hpabs (div_nonneg (abs_nonneg _) (abs_nonneg _))
      _ < η / 3 := by simpa
  calc
    |((p (t + ε) m - p t m) / ε) -
        (-rate * p t m + rate * p t (m - 1))|
        = |p t m * (zeroError ε / ε) +
          p t (m - 1) * (oneError ε / ε) + multiRemainder t ε / ε| := by rw [hAlg]
    _ ≤ |p t m * (zeroError ε / ε)| +
        |p t (m - 1) * (oneError ε / ε)| +
        |multiRemainder t ε / ε| := by
          calc
            _ ≤ |p t m * (zeroError ε / ε) +
              p t (m - 1) * (oneError ε / ε)| + |multiRemainder t ε / ε| :=
                abs_add_le _ _
            _ ≤ |p t m * (zeroError ε / ε)| +
              |p t (m - 1) * (oneError ε / ε)| +
              |multiRemainder t ε / ε| := by
                calc
                  _ = |multiRemainder t ε / ε| +
                      |p t m * (zeroError ε / ε) +
                        p t (m - 1) * (oneError ε / ε)| := by ring
                  _ ≤ |multiRemainder t ε / ε| +
                      (|p t m * (zeroError ε / ε)| +
                        |p t (m - 1) * (oneError ε / ε)|) := by
                    simpa [add_comm, add_left_comm, add_assoc] using
                      (add_le_add_left
                        (abs_add_le (p t m * (zeroError ε / ε))
                          (p t (m - 1) * (oneError ε / ε)))
                        |multiRemainder t ε / ε|)
                  _ = _ := by ring
    _ < η := by linarith [hZeroTerm, hOneTerm, hRemainderSmall t]

end ProSto.Poisson
