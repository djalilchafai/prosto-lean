import ProSto.Markov.AbsorptionFiniteMeanHittingRecurrence
import ProSto.Markov.AbsorptionIonescuTulceaPathLaw
import Mathlib.MeasureTheory.Measure.Continuity

/-!
# Limit of the finite-horizon mean-hitting recurrence

Source: `ch-markov.tex:1238–1280`, item (ii), which says to use the same
finite substitutions and increasing-limit argument as for hitting
probabilities. This module proves that the supremum of the finite-horizon
mean recurrences solves the source boundary-value system and is its least
nonnegative solution.

It does not yet identify this supremum with the path-space expectation
`Eˣ[T_F]`; that probabilistic bridge remains explicit.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace ProSto.Markov

variable {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E] [Countable E]

/-- The finite-horizon mean recurrence increases with the horizon. -/
theorem finiteMeanHittingRecurrence_le_succ
    (K : E → E → ℝ≥0∞) (F : Set E) (n : ℕ) :
    ∀ x, finiteMeanHittingRecurrence K F n x ≤
      finiteMeanHittingRecurrence K F (n + 1) x := by
  induction n with
  | zero =>
      intro x
      by_cases hx : x ∈ F
      · simp [finiteMeanHittingRecurrence_onTarget K F, hx]
      · simp [finiteMeanHittingRecurrence, hx]
  | succ n ih =>
      intro x
      by_cases hx : x ∈ F
      · simp [finiteMeanHittingRecurrence_onTarget K F, hx]
      · rw [finiteMeanHittingRecurrence_step K F n x hx,
          finiteMeanHittingRecurrence_step K F (n + 1) x hx]
        have hsum :
            (∑' y, K x y * finiteMeanHittingRecurrence K F n y) ≤
              ∑' y, K x y * finiteMeanHittingRecurrence K F (n + 1) y :=
          ENNReal.tsum_le_tsum fun y =>
            mul_le_mul_of_nonneg_left (ih y) (by positivity)
        simpa [add_comm] using add_le_add_left hsum (1 : ℝ≥0∞)

/-- The finite-horizon mean recurrence increases with the horizon. -/
theorem finiteMeanHittingRecurrence_monotone
    (K : E → E → ℝ≥0∞) (F : Set E) :
    ∀ x, Monotone (fun n => finiteMeanHittingRecurrence K F n x) := by
  intro x
  exact monotone_nat_of_le_succ fun n => finiteMeanHittingRecurrence_le_succ K F n x

/-- Increasing-horizon limit of the source mean-hitting recurrence. -/
noncomputable def meanHittingRecurrenceLimit
    (K : E → E → ℝ≥0∞) (F : Set E) (x : E) : ℝ≥0∞ :=
  ⨆ n, finiteMeanHittingRecurrence K F n x

/-- The limiting recurrence is zero on the target. -/
theorem meanHittingRecurrenceLimit_onTarget
    (K : E → E → ℝ≥0∞) (F : Set E) (x : E) (hx : x ∈ F) :
    meanHittingRecurrenceLimit K F x = 0 := by
  simp [meanHittingRecurrenceLimit,
    finiteMeanHittingRecurrence_onTarget K F, hx]

/-- Off the target, the increasing-horizon limit satisfies the source's
first-step equation. This is monotone convergence against the transition row. -/
theorem meanHittingRecurrenceLimit_step
    (K : E → E → ℝ≥0∞) (_hrow : ∀ x, ∑' y, K x y = 1)
    (F : Set E) (x : E) (hx : x ∉ F) :
    meanHittingRecurrenceLimit K F x =
      1 + ∑' y, K x y * meanHittingRecurrenceLimit K F y := by
  classical
  let p : ℕ → E → ℝ≥0∞ := fun n y => finiteMeanHittingRecurrence K F n y
  let μ := transitionRowMeasure K x
  have hmono (y : E) : Monotone (fun n => p n y) :=
    finiteMeanHittingRecurrence_monotone K F y
  have hpoint (y : E) : Tendsto (fun n => p n y) atTop
      (𝓝 (meanHittingRecurrenceLimit K F y)) := by
    rw [meanHittingRecurrenceLimit]
    exact tendsto_atTop_iSup (hmono y)
  have hMCT : Tendsto (fun n => ∫⁻ y, p n y ∂μ) atTop
      (𝓝 (∫⁻ y, meanHittingRecurrenceLimit K F y ∂μ)) := by
    apply lintegral_tendsto_of_tendsto_of_monotone
    · intro n
      exact (measurable_of_countable (p n)).aemeasurable
    · exact Filter.Eventually.of_forall fun y => hmono y
    · exact Filter.Eventually.of_forall fun y => hpoint y
  have hIntegralRow (n : ℕ) :
      ∫⁻ y, p n y ∂μ = ∑' y, K x y * p n y := by
    simp [μ, transitionRowMeasure, p, MeasureTheory.lintegral_sum_measure]
  have hFiniteStep (n : ℕ) :
      p (n + 1) x = 1 + (∫⁻ y, p n y ∂μ) := by
    rw [hIntegralRow]
    change finiteMeanHittingRecurrence K F (n + 1) x = _
    exact finiteMeanHittingRecurrence_step K F n x hx
  have hAtX : Tendsto (fun n => p n x) atTop
      (𝓝 (meanHittingRecurrenceLimit K F x)) := hpoint x
  have hShift := hAtX.comp (tendsto_add_atTop_nat 1)
  have hIntegralTendsto : Tendsto
      (fun n => 1 + ∫⁻ y, p n y ∂μ) atTop
      (𝓝 (1 + ∫⁻ y, meanHittingRecurrenceLimit K F y ∂μ)) :=
    tendsto_const_nhds.add hMCT
  have hShiftEq := hIntegralTendsto.congr'
    (Filter.Eventually.of_forall fun n => (hFiniteStep n).symm)
  have hEq := tendsto_nhds_unique hShift hShiftEq
  have hRowIntegral :
      ∫⁻ y, meanHittingRecurrenceLimit K F y ∂μ =
        ∑' y, K x y * meanHittingRecurrenceLimit K F y := by
    simp [μ, transitionRowMeasure, MeasureTheory.lintegral_sum_measure]
  calc
    meanHittingRecurrenceLimit K F x =
        1 + ∫⁻ y, meanHittingRecurrenceLimit K F y ∂μ := hEq
    _ = 1 + ∑' y, K x y * meanHittingRecurrenceLimit K F y := by
          rw [hRowIntegral]

/-- Finite substitutions pass to the limit to show that this limiting
recurrence is no larger than any nonnegative solution of the source system. -/
theorem meanHittingRecurrenceLimit_le_solution
    (K : E → E → ℝ≥0∞) (F : Set E) (m : E → ℝ≥0∞)
    (hmF : ∀ x ∈ F, m x = 0)
    (hmStep : ∀ x, x ∉ F → m x = 1 + ∑' y, K x y * m y) :
    ∀ x, meanHittingRecurrenceLimit K F x ≤ m x := by
  intro x
  apply iSup_le
  intro n
  exact finiteMeanHittingRecurrence_le_solution K F m hmF hmStep n x

/-- The limit of the finite-horizon mean recurrence is the minimal
nonnegative solution of the source boundary-value system. -/
theorem meanHittingRecurrenceLimit_minimalSolution
    (K : E → E → ℝ≥0∞) (hrow : ∀ x, ∑' y, K x y = 1)
    (F : Set E) :
    (∀ x, x ∈ F → meanHittingRecurrenceLimit K F x = 0) ∧
    (∀ x, x ∉ F →
      meanHittingRecurrenceLimit K F x =
        1 + ∑' y, K x y * meanHittingRecurrenceLimit K F y) ∧
    (∀ m : E → ℝ≥0∞,
      (∀ x, x ∈ F → m x = 0) →
      (∀ x, x ∉ F → m x = 1 + ∑' y, K x y * m y) →
      ∀ x, meanHittingRecurrenceLimit K F x ≤ m x) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    exact meanHittingRecurrenceLimit_onTarget K F x hx
  · intro x hx
    exact meanHittingRecurrenceLimit_step K hrow F x hx
  · intro m hmF hmStep x
    exact meanHittingRecurrenceLimit_le_solution K F m hmF hmStep x

end ProSto.Markov
