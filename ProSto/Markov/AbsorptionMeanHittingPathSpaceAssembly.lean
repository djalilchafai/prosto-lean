import ProSto.Markov.AbsorptionMeanHittingRecurrenceBridge

/-!
# Identify the minimal mean recurrence with the path-space expectation

Source: `ch-markov.tex:1238–1280`, item (ii). The finite bridge identifies
each expected truncation `Eˣ[min(T_F,n)]` with the source mean recurrence at
horizon `n`. Monotone convergence on path space and the increasing supremum
of the finite recurrences therefore have the same limit.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace ProSto.Markov

variable {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E] [Countable E]

/-- The finite mean recurrence values converge to the path-space expectation
of the hitting time. -/
theorem finiteMeanHittingRecurrence_tendsto_pathExpectation
    (K : E → E → ℝ≥0∞) (hrow : ∀ x, ∑' y, K x y = 1)
    (F : Set E) (hF : MeasurableSet F) (x : E) :
    Tendsto (fun n => finiteMeanHittingRecurrence K F n x) atTop
      (𝓝 (∫⁻ ω, pathHittingTime F ω ∂homogeneousMarkovPathMeasure K hrow x)) := by
  have hPath := lintegral_pathHittingTime_tendsto_truncations K hrow F hF x
  apply hPath.congr'
  filter_upwards with n
  calc
    (∫⁻ ω, pathHittingTimeTruncated n F ω
      ∂homogeneousMarkovPathMeasure K hrow x) =
        finiteHittingSurvivalSum K F n x :=
      lintegral_pathHittingTimeTruncated_eq_survivalSum K hrow F hF x n
    _ = finiteMeanHittingRecurrence K F n x :=
      finiteHittingSurvivalSum_eq_finiteMeanHittingRecurrence K hrow F n x

/-- The least solution furnished by finite substitutions is exactly the
path-space expected hitting time, by uniqueness of the MCT and `iSup` limits. -/
theorem meanHittingRecurrenceLimit_eq_pathExpectation
    (K : E → E → ℝ≥0∞) (hrow : ∀ x, ∑' y, K x y = 1)
    (F : Set E) (hF : MeasurableSet F) (x : E) :
    meanHittingRecurrenceLimit K F x =
      ∫⁻ ω, pathHittingTime F ω ∂homogeneousMarkovPathMeasure K hrow x := by
  have hRecMono : Monotone (fun n => finiteMeanHittingRecurrence K F n x) := by
    exact finiteMeanHittingRecurrence_monotone K F x
  have hRecLimit : Tendsto (fun n => finiteMeanHittingRecurrence K F n x) atTop
      (𝓝 (meanHittingRecurrenceLimit K F x)) := by
    rw [meanHittingRecurrenceLimit]
    exact tendsto_atTop_iSup hRecMono
  exact tendsto_nhds_unique hRecLimit
    (finiteMeanHittingRecurrence_tendsto_pathExpectation K hrow F hF x)

/-- The path-space expected hitting time obeys the source boundary equation,
the first-step equation, and minimality among nonnegative solutions. -/
theorem pathMeanHittingTime_minimalSolution
    (K : E → E → ℝ≥0∞) (hrow : ∀ x, ∑' y, K x y = 1)
    (F : Set E) (hF : MeasurableSet F) :
    (∀ x ∈ F,
      (∫⁻ ω, pathHittingTime F ω ∂homogeneousMarkovPathMeasure K hrow x) = 0) ∧
    (∀ x ∉ F,
      (∫⁻ ω, pathHittingTime F ω ∂homogeneousMarkovPathMeasure K hrow x) =
        1 + ∑' y, K x y *
          (∫⁻ ω, pathHittingTime F ω ∂homogeneousMarkovPathMeasure K hrow y)) ∧
    (∀ m : E → ℝ≥0∞,
      (∀ x ∈ F, m x = 0) →
      (∀ x, x ∉ F → m x = 1 + ∑' y, K x y * m y) →
      ∀ x, (∫⁻ ω, pathHittingTime F ω ∂homogeneousMarkovPathMeasure K hrow x) ≤ m x) := by
  obtain ⟨hFboundary, hStep, hMinimal⟩ :=
    meanHittingRecurrenceLimit_minimalSolution K hrow F
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rw [← meanHittingRecurrenceLimit_eq_pathExpectation K hrow F hF x]
    exact hFboundary x hx
  · intro x hx
    rw [← meanHittingRecurrenceLimit_eq_pathExpectation K hrow F hF x]
    rw [hStep x hx]
    congr 1
    apply tsum_congr
    intro y
    rw [← meanHittingRecurrenceLimit_eq_pathExpectation K hrow F hF y]
  · intro m hmF hmStep x
    rw [← meanHittingRecurrenceLimit_eq_pathExpectation K hrow F hF x]
    exact hMinimal m hmF hmStep x

end ProSto.Markov
