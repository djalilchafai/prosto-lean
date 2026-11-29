import Mathlib

/-!
# Source-domain uniform right quotients with time-dependent remainders

Source: `ch-poisson.tex:899–910`, implication (iv)⇒(iii). Property (iv)
controls the zero- and one-jump probabilities uniformly in the base time; it
does not assert that these probabilities are exactly independent of that
time. This module keeps the errors time-dependent and proves the uniform
quotient on `t≥0`, `ε>0` from the grouped convolution and uniform multi-jump
bound.
-/

open Filter
open scoped Topology

namespace ProSto.Poisson

/-- The source quotient for a positive count, with the short-time errors
allowed to depend on the base time as required by the uniform hypothesis in
`pps-carac` (iv). `groupedConvolution` and `multiJumpSmall` are the remaining
finite-convolution and tail interfaces. -/
theorem pps_source_uniform_right_quotient_positive
    (rate : ℝ) (m : ℕ) (_hm : 0 < m) (p : ℝ → ℕ → ℝ)
    (qZero qOne zeroError oneError multiRemainder : ℝ → ℝ → ℝ)
    (hProbability : ∀ t : ℝ, 0 ≤ t → ∀ j,
      0 ≤ p t j ∧ p t j ≤ 1)
    (hQZero : ∀ t ε, qZero t ε = 1 - rate * ε + zeroError t ε)
    (hQOne : ∀ t ε, qOne t ε = rate * ε + oneError t ε)
    (hZeroUniform : ∀ η : ℝ, 0 < η →
      ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
        ∀ t : ℝ, 0 ≤ t → |zeroError t ε / ε| < η)
    (hOneUniform : ∀ η : ℝ, 0 < η →
      ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
        ∀ t : ℝ, 0 ≤ t → |oneError t ε / ε| < η)
    (groupedConvolution : ∀ t ε : ℝ, 0 ≤ t → 0 < ε →
      p (t + ε) m = qZero t ε * p t m + qOne t ε * p t (m - 1) +
        multiRemainder t ε)
    (multiJumpSmall : ∀ η : ℝ, 0 < η →
      ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
        ∀ t : ℝ, 0 ≤ t → |multiRemainder t ε / ε| < η) :
    ∀ η : ℝ, 0 < η →
      ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
        ∀ t : ℝ, 0 ≤ t →
          |((p (t + ε) m - p t m) / ε) -
            (-rate * p t m + rate * p t (m - 1))| < η := by
  intro η hη
  have hThird : 0 < η / 3 := by linarith
  filter_upwards [hZeroUniform (η / 3) hThird,
      hOneUniform (η / 3) hThird,
      multiJumpSmall (η / 3) hThird, self_mem_nhdsWithin] with ε hZero hOne hMulti hε
  have hεpos : 0 < ε := by simpa using hε
  intro t ht
  have hP0 := hProbability t ht m
  have hP1 := hProbability t ht (m - 1)
  have hAlg :
      ((p (t + ε) m - p t m) / ε) -
          (-rate * p t m + rate * p t (m - 1)) =
        p t m * (zeroError t ε / ε) +
          p t (m - 1) * (oneError t ε / ε) +
          multiRemainder t ε / ε := by
    rw [groupedConvolution t ε ht hεpos, hQZero t ε, hQOne t ε]
    field_simp [ne_of_gt hεpos]
    ring_nf
  have hZeroTerm : |p t m * (zeroError t ε / ε)| < η / 3 := by
    have hpabs : |p t m| ≤ 1 := by
      simpa [abs_of_nonneg hP0.1] using hP0.2
    calc
      |p t m * (zeroError t ε / ε)| =
          |p t m| * |zeroError t ε / ε| := by rw [abs_mul]
      _ ≤ 1 * |zeroError t ε / ε| :=
        mul_le_mul_of_nonneg_right hpabs (abs_nonneg _)
      _ < η / 3 := by simpa using hZero t ht
  have hOneTerm : |p t (m - 1) * (oneError t ε / ε)| < η / 3 := by
    have hpabs : |p t (m - 1)| ≤ 1 := by
      simpa [abs_of_nonneg hP1.1] using hP1.2
    calc
      |p t (m - 1) * (oneError t ε / ε)| =
          |p t (m - 1)| * |oneError t ε / ε| := by rw [abs_mul]
      _ ≤ 1 * |oneError t ε / ε| :=
        mul_le_mul_of_nonneg_right hpabs (abs_nonneg _)
      _ < η / 3 := by simpa using hOne t ht
  calc
    |((p (t + ε) m - p t m) / ε) -
        (-rate * p t m + rate * p t (m - 1))| =
        |p t m * (zeroError t ε / ε) +
          p t (m - 1) * (oneError t ε / ε) +
          multiRemainder t ε / ε| := by rw [hAlg]
    _ ≤ |p t m * (zeroError t ε / ε)| +
        |p t (m - 1) * (oneError t ε / ε)| +
        |multiRemainder t ε / ε| := by
          calc
            _ ≤ |p t m * (zeroError t ε / ε) +
                p t (m - 1) * (oneError t ε / ε)| +
                |multiRemainder t ε / ε| := abs_add_le _ _
            _ ≤ _ := by
              calc
                _ = |multiRemainder t ε / ε| +
                    |p t m * (zeroError t ε / ε) +
                      p t (m - 1) * (oneError t ε / ε)| := by ring
                _ ≤ |multiRemainder t ε / ε| +
                    (|p t m * (zeroError t ε / ε)| +
                      |p t (m - 1) * (oneError t ε / ε)|) := by
                  gcongr
                  exact abs_add_le _ _
                _ = _ := by ring
    _ < η := by linarith [hZeroTerm, hOneTerm, hMulti t ht]

/-- The zero-count quotient uses only the zero-increment term of the source
convolution; its short-time expansion may likewise depend on t. -/
theorem pps_source_uniform_right_quotient_zero
    (rate : ℝ) (p : ℝ → ℕ → ℝ) (qZero zeroError : ℝ → ℝ → ℝ)
    (hProbability : ∀ t : ℝ, 0 ≤ t → 0 ≤ p t 0 ∧ p t 0 ≤ 1)
    (hQZero : ∀ t ε, qZero t ε = 1 - rate * ε + zeroError t ε)
    (hZeroUniform : ∀ η : ℝ, 0 < η →
      ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
        ∀ t : ℝ, 0 ≤ t → |zeroError t ε / ε| < η)
    (zeroConvolution : ∀ t ε : ℝ, 0 ≤ t → 0 < ε →
      p (t + ε) 0 = qZero t ε * p t 0) :
    ∀ η : ℝ, 0 < η →
      ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
        ∀ t : ℝ, 0 ≤ t →
          |((p (t + ε) 0 - p t 0) / ε) - (-rate * p t 0)| < η := by
  intro η hη
  have hHalf : 0 < η / 2 := by linarith
  filter_upwards [hZeroUniform (η / 2) hHalf, self_mem_nhdsWithin] with ε hSmall hε
  have hεpos : 0 < ε := by simpa using hε
  intro t ht
  have hp := hProbability t ht
  have hAlg :
      ((p (t + ε) 0 - p t 0) / ε) - (-rate * p t 0) =
        p t 0 * (zeroError t ε / ε) := by
    rw [zeroConvolution t ε ht hεpos, hQZero t ε]
    field_simp [ne_of_gt hεpos]
    ring
  have hAbs :
      |p t 0 * (zeroError t ε / ε)| =
        |p t 0| * |zeroError t ε / ε| := by rw [abs_mul]
  have hpAbs : |p t 0| ≤ 1 := by simpa [abs_of_nonneg hp.1] using hp.2
  rw [hAlg, hAbs]
  calc
    |p t 0| * |zeroError t ε / ε| ≤
        1 * |zeroError t ε / ε| :=
          mul_le_mul_of_nonneg_right hpAbs (abs_nonneg _)
    _ < η / 2 := by simpa using hSmall t ht
    _ < η := by linarith

end ProSto.Poisson
