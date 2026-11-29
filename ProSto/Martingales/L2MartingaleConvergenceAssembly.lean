import Mathlib.Topology.Algebra.InfiniteSum.Real
import ProSto.Martingales.L2MartingaleIncrementVariance

/-!
# Bounded second moments imply summable martingale-increment energies

Source: `ch-martingales.tex`, theorem `martborL2`, lines 1634–1639.

This module formalizes the step from orthogonal tail-variance identities and a
uniform second-moment bound to summability of increment energies. The
conditional-expectation proof of the tail-variance identity is supplied by
the companion orthogonality module; this file keeps that identity as an
explicit interface so the Hilbert-space estimate can be audited separately.
-/

open Filter
open scoped BigOperators Topology

namespace ProSto.Martingales

/-- The energy of the increment from time `k` to time `k+1`. -/
def martingaleIncrementEnergy {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (M : ℕ → H) (k : ℕ) : ℝ :=
  @inner ℝ H _ (M (k + 1) - M k) (M (k + 1) - M k)

/-- The source's variance identity at the initial time and a uniform bound on
`‖Mₙ‖²` imply summability of the energies of the one-step increments. -/
theorem summable_martingaleIncrementEnergy_of_uniform_secondMoment
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (M : ℕ → H) (C : ℝ)
    (hMoment : ∀ n, ‖M n‖ ^ 2 ≤ C)
    (hVariance : ∀ n m,
      @inner ℝ H _ (M (n + m) - M n) (M (n + m) - M n) =
        ∑ k ∈ Finset.Ico n (n + m), martingaleIncrementEnergy M k) :
    Summable (martingaleIncrementEnergy M) := by
  have hEnergyNonneg (k : ℕ) : 0 ≤ martingaleIncrementEnergy M k := by
    simp only [martingaleIncrementEnergy]
    exact real_inner_self_nonneg
  apply summable_of_sum_range_le hEnergyNonneg
  intro n
  have hInitialVariance := hVariance 0 n
  have hInitialIdentity :
      (∑ k ∈ Finset.range n, martingaleIncrementEnergy M k) =
        @inner ℝ H _ (M n - M 0) (M n - M 0) := by
    simpa [martingaleIncrementEnergy, Nat.Ico_zero_eq_range] using
      hInitialVariance.symm
  have hNormBound : ‖M n - M 0‖ ^ 2 ≤ 4 * C := by
    have hn : 0 ≤ ‖M n‖ := norm_nonneg _
    have h0 : 0 ≤ ‖M 0‖ := norm_nonneg _
    have htri : ‖M n - M 0‖ ≤ ‖M n‖ + ‖M 0‖ := norm_sub_le _ _
    have hsquares : (‖M n‖ + ‖M 0‖) ^ 2 ≤
        2 * ‖M n‖ ^ 2 + 2 * ‖M 0‖ ^ 2 := by nlinarith [sq_nonneg (‖M n‖ - ‖M 0‖)]
    calc
      ‖M n - M 0‖ ^ 2 ≤ (‖M n‖ + ‖M 0‖) ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 htri
      _ ≤ 2 * ‖M n‖ ^ 2 + 2 * ‖M 0‖ ^ 2 := hsquares
      _ ≤ 4 * C := by nlinarith [hMoment n, hMoment 0]
  have hRangeBound :
      (∑ k ∈ Finset.range n, martingaleIncrementEnergy M k) ≤ 4 * C := by
    rw [hInitialIdentity, real_inner_self_eq_norm_sq]
    exact hNormBound
  exact hRangeBound

/-- Assemble the source's uniform second-moment bound, tail-variance identity,
and Hilbert-space completeness to obtain convergence in `L²`. -/
theorem exists_limit_of_uniform_secondMoment_and_tailVariance
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (M : ℕ → H) (C : ℝ)
    (hMoment : ∀ n, ‖M n‖ ^ 2 ≤ C)
    (hVariance : ∀ n m,
      @inner ℝ H _ (M (n + m) - M n) (M (n + m) - M n) =
        ∑ k ∈ Finset.Ico n (n + m), martingaleIncrementEnergy M k) :
    ∃ Mlim : H, Tendsto M atTop (𝓝 Mlim) := by
  apply exists_l2_limit_of_summable_increment_variances M
    (martingaleIncrementEnergy M) ?_ ?_ hVariance
  · exact fun k => by
      simp only [martingaleIncrementEnergy]
      exact real_inner_self_nonneg
  · exact summable_martingaleIncrementEnergy_of_uniform_secondMoment
      M C hMoment hVariance

end ProSto.Martingales
