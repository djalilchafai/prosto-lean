import ProSto.Gaussian.SourceGaussianARModel

/-! At the critical parameter `θ = 1`, the Gaussian autoregression is exactly
the random walk obtained by summing its Gaussian innovations. This is the
algebraic source component preceding the Donsker scaling-limit assertion. -/

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace ProSto.Gaussian

theorem sourceGaussianAR_critical_eq_initial_add_innovation_sum
    (d : ℕ) (y₀ : SourceGaussianARState d) (n : ℕ)
    (ω : SourceGaussianARPath d) :
    sourceGaussianARProcess d 1 y₀ n ω =
      y₀ + ∑ k ∈ Finset.range n, sourceGaussianARInnovation d k ω := by
  induction n with
  | zero => simp [sourceGaussianARProcess]
  | succ n ih =>
      rw [sourceGaussianARProcess_recurrence, ih, Finset.sum_range_succ]
      simp [add_assoc, add_comm, add_left_comm]

theorem sourceGaussianAR_critical_increment_eq_innovation
    (d : ℕ) (y₀ : SourceGaussianARState d) (n : ℕ)
    (ω : SourceGaussianARPath d) :
    sourceGaussianARProcess d 1 y₀ (n + 1) ω -
      sourceGaussianARProcess d 1 y₀ n ω =
      sourceGaussianARInnovation d n ω := by
  rw [sourceGaussianARProcess_recurrence]
  simp

end ProSto.Gaussian
