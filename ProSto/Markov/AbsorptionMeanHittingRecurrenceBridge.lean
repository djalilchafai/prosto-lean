import ProSto.Markov.AbsorptionMeanHittingPathSpace

/-!
# Summing finite hitting-time tails

Source: `ch-markov.tex:1238–1280`, item (ii). This extension attempts the
finite identity between the sum of survival probabilities and the mean-hit
recurrence. It is deliberately separate from the integrated path-space module
until the sum/transition-row interchange is audited.
-/

open MeasureTheory ProbabilityTheory
open Filter Topology
open Classical
open scoped ENNReal

namespace ProSto.Markov

variable {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E] [Countable E]

/-- Complementary transition-row mass, proved by subtracting bounded
integrals under the probability row measure. This avoids formal subtraction
of a potentially infinite sum. -/
theorem transitionRow_tsum_complement
    (K : E → E → ℝ≥0∞) (hrow : ∀ x, ∑' y, K x y = 1)
    (x : E) (f : E → ℝ≥0∞) (hf : ∀ y, f y ≤ 1) :
    ∑' y, K x y * (1 - f y) = 1 - ∑' y, K x y * f y := by
  let μ := transitionRowMeasure K x
  have hμ : IsProbabilityMeasure μ := transitionRowMeasure_isProbability K hrow x
  letI := hμ
  have hIntegral (g : E → ℝ≥0∞) :
      ∫⁻ y, g y ∂μ = ∑' y, K x y * g y := by
    simp [μ, transitionRowMeasure, MeasureTheory.lintegral_sum_measure]
  have hqBound : ∫⁻ y, f y ∂μ ≤ 1 := by
    calc
      ∫⁻ y, f y ∂μ ≤ ∫⁻ y, (1 : E → ℝ≥0∞) y ∂μ :=
        lintegral_mono fun y => hf y
      _ = 1 := by simp
  have hqFinite : (∫⁻ y, f y ∂μ) ≠ ∞ := ne_top_of_le_ne_top (by simp) hqBound
  have hSub := lintegral_sub (measurable_of_countable f) hqFinite
    (Filter.Eventually.of_forall hf)
  have hConst : ∫⁻ y, (1 : E → ℝ≥0∞) y ∂μ = 1 := by simp
  calc
    ∑' y, K x y * (1 - f y) = ∫⁻ y, 1 - f y ∂μ := (hIntegral _).symm
    _ = (∫⁻ y, (1 : E → ℝ≥0∞) y ∂μ) - ∫⁻ y, f y ∂μ := hSub
    _ = 1 - ∑' y, K x y * f y := by
      rw [hConst, hIntegral f]

/-- Off the target, finite survival probabilities satisfy a first-step
recurrence. It is obtained from the hit-probability recurrence by complementing
inside the probability transition row, not by reusing the mean recurrence. -/
theorem meanHittingSurvival_step
    (K : E → E → ℝ≥0∞) (hrow : ∀ x, ∑' y, K x y = 1)
    (F : Set E) (n : ℕ) (x : E) (hx : x ∉ F) :
    1 - finiteHittingRecurrence K F (n + 1) x =
      ∑' y, K x y * (1 - finiteHittingRecurrence K F n y) := by
  rw [finiteHittingRecurrence_step K F n x hx]
  exact (transitionRow_tsum_complement K hrow x
    (finiteHittingRecurrence K F n)
    (fun y => finiteHittingRecurrence_le_one K F hrow n y)).symm

/-- Finite sums commute with the transition-row `tsum`; this is the algebraic
exchange needed to sum the one-step survival recurrence over time. -/
theorem sum_tsum_transition_comm
    (K : E → E → ℝ≥0∞) (x : E) (n : ℕ) (f : ℕ → E → ℝ≥0∞) :
    ∑ k ∈ Finset.range n, ∑' y, K x y * f k y =
      ∑' y, K x y * (∑ k ∈ Finset.range n, f k y) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih, ← ENNReal.tsum_add]
      apply tsum_congr
      intro y
      rw [Finset.sum_range_succ]
      simp [mul_add]

/-- The finite sum of source hit-probability tails. -/
noncomputable def finiteHittingSurvivalSum
    (K : E → E → ℝ≥0∞) (F : Set E) (n : ℕ) (x : E) : ℝ≥0∞ :=
  ∑ k ∈ Finset.range n, (1 - finiteHittingRecurrence K F k x)

/-- The expected truncated path hitting time equals the finite mean
recurrence. This proof sums the complementary hit-probability recurrence under
the transition row; it does not identify the hit recurrence with the mean
recurrence. -/
theorem finiteHittingSurvivalSum_eq_finiteMeanHittingRecurrence
    (K : E → E → ℝ≥0∞) (hrow : ∀ x, ∑' y, K x y = 1)
    (F : Set E) :
    ∀ n x, finiteHittingSurvivalSum K F n x =
      finiteMeanHittingRecurrence K F n x := by
  intro n
  induction n with
  | zero => intro x; simp [finiteHittingSurvivalSum, finiteMeanHittingRecurrence]
  | succ n ih =>
      intro x
      by_cases hx : x ∈ F
      · have hhit : ∀ k, finiteHittingRecurrence K F k x = 1 :=
          fun k => finiteHittingRecurrence_onTarget K F k x hx
        simp [finiteHittingSurvivalSum, finiteMeanHittingRecurrence, hx,
          finiteMeanHittingRecurrence_onTarget, hhit]
      · rw [finiteHittingSurvivalSum, Finset.sum_range_succ']
        have hzero : finiteHittingRecurrence K F 0 x = 0 := by
          simp [finiteHittingRecurrence_atZero, hx]
        rw [hzero]
        rw [show (1 : ℝ≥0∞) - 0 = 1 by norm_num]
        rw [add_comm _ (1 : ℝ≥0∞)]
        rw [finiteMeanHittingRecurrence_step K F n x hx]
        congr 1
        calc
          (∑ k ∈ Finset.range n,
              (1 - finiteHittingRecurrence K F (k + 1) x)) =
              ∑ k ∈ Finset.range n,
                ∑' y, K x y * (1 - finiteHittingRecurrence K F k y) := by
            apply Finset.sum_congr rfl
            intro k hk
            exact meanHittingSurvival_step K hrow F k x hx
          _ = ∑' y, K x y *
              (∑ k ∈ Finset.range n, (1 - finiteHittingRecurrence K F k y)) :=
            sum_tsum_transition_comm K x n
              (fun k y => 1 - finiteHittingRecurrence K F k y)
          _ = ∑' y, K x y * finiteMeanHittingRecurrence K F n y := by
            apply tsum_congr
            intro y
            change K x y * finiteHittingSurvivalSum K F n y = _
            rw [ih y]

end ProSto.Markov
