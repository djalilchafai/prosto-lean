import ProSto.Markov.AbsorptionHittingLimit

/-!
# Harmonic equation for the eventual hitting probability

Source: `ch-markov.tex:1260–1266`. The finite-horizon first-step equation is
passed to the increasing limit using monotone convergence against the transition
row. This derives the one-step equation for the actual path-space hitting
probability, which was an explicit interface in the preceding minimality
module.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace ProSto.Markov

variable {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E] [Countable E]

/-- The actual probability, under the homogeneous path law, of eventually
visiting `F` from `x`. -/
noncomputable def eventualHittingProbability
    (K : E → E → ℝ≥0∞) (hrow : ∀ x, ∑' y, K x y = 1)
    (F : Set E) (x : E) : ℝ≥0∞ :=
  homogeneousMarkovPathMeasure K hrow x (everHitSet F)

/-- Finite-horizon hitting probabilities increase with the horizon, because
the corresponding path events increase. -/
theorem finiteHittingRecurrence_monotone
    (K : E → E → ℝ≥0∞) (hrow : ∀ x, ∑' y, K x y = 1)
    (F : Set E) (hF : MeasurableSet F) (x : E) :
    Monotone (fun n => finiteHittingRecurrence K F n x) := by
  intro n m hnm
  calc
    finiteHittingRecurrence K F n x =
        homogeneousMarkovPathMeasure K hrow x (pathHitSet n F) :=
      (homogeneousMarkovPathMeasure_hitEvent_eq_finiteHittingRecurrence
        K hrow F hF x n).symm
    _ ≤ homogeneousMarkovPathMeasure K hrow x (pathHitSet m F) :=
      measure_mono (pathHitSet_mono F hnm)
    _ = finiteHittingRecurrence K F m x :=
      homogeneousMarkovPathMeasure_hitEvent_eq_finiteHittingRecurrence
        K hrow F hF x m

/-- On the target set, the eventual hitting probability is one. -/
theorem eventualHittingProbability_onTarget
    (K : E → E → ℝ≥0∞) (hrow : ∀ x, ∑' y, K x y = 1)
    (F : Set E) (hF : MeasurableSet F) (x : E) (hx : x ∈ F) :
    eventualHittingProbability K hrow F x = 1 := by
  rw [eventualHittingProbability,
    homogeneousMarkovPathMeasure_everHit_eq_iSup_finiteHittingRecurrence
      K hrow F hF x]
  simp [finiteHittingRecurrence_onTarget K F, hx]

/-- Off the target, the actual eventual hitting probability satisfies the
source's one-step harmonic equation. The proof takes limits in the finite
first-step recurrence by monotone convergence under the transition-row
measure. -/
theorem eventualHittingProbability_step
    (K : E → E → ℝ≥0∞) (hrow : ∀ x, ∑' y, K x y = 1)
    (F : Set E) (hF : MeasurableSet F) (x : E) (hx : x ∉ F) :
    eventualHittingProbability K hrow F x =
      ∑' y, K x y * eventualHittingProbability K hrow F y := by
  let p : ℕ → E → ℝ≥0∞ := fun n y => finiteHittingRecurrence K F n y
  let μ := transitionRowMeasure K x
  have hmono (y : E) : Monotone (fun n => p n y) := by
    exact finiteHittingRecurrence_monotone K hrow F hF y
  have hpoint (y : E) : Tendsto (fun n => p n y) atTop
      (𝓝 (eventualHittingProbability K hrow F y)) := by
    rw [eventualHittingProbability,
      homogeneousMarkovPathMeasure_everHit_eq_iSup_finiteHittingRecurrence
        K hrow F hF y]
    exact tendsto_atTop_iSup (hmono y)
  have hMCT : Tendsto (fun n => ∫⁻ y, p n y ∂μ) atTop
      (𝓝 (∫⁻ y, eventualHittingProbability K hrow F y ∂μ)) := by
    apply lintegral_tendsto_of_tendsto_of_monotone
    · intro n
      exact (measurable_of_countable (p n)).aemeasurable
    · exact Filter.Eventually.of_forall fun y => hmono y
    · exact Filter.Eventually.of_forall fun y => hpoint y
  have hIntegralRow (n : ℕ) :
      ∫⁻ y, p n y ∂μ = ∑' y, K x y * p n y := by
    simp [μ, transitionRowMeasure, p, MeasureTheory.lintegral_sum_measure]
  have hFiniteStep (n : ℕ) :
      (∫⁻ y, p n y ∂μ) = p (n + 1) x := by
    rw [hIntegralRow]
    exact (finiteHittingRecurrence_step K F n x hx).symm
  have hAtX : Tendsto (fun n => p n x) atTop
      (𝓝 (eventualHittingProbability K hrow F x)) := hpoint x
  have hShift := hAtX.comp (tendsto_add_atTop_nat 1)
  have hIntegralTendsto := hMCT.congr'
    (Filter.Eventually.of_forall fun n => hFiniteStep n)
  calc
    eventualHittingProbability K hrow F x =
        ∫⁻ y, eventualHittingProbability K hrow F y ∂μ :=
      tendsto_nhds_unique hShift hIntegralTendsto
    _ = ∑' y, K x y * eventualHittingProbability K hrow F y := by
      simp [μ, transitionRowMeasure, MeasureTheory.lintegral_sum_measure]

/-- Assembly of the source's result `abs` (i): the eventual hitting
probability is the minimal nonnegative solution of the boundary-value system.
The proof uses the boundary and one-step equations just derived, then applies
the finite-horizon substitution bound and the increasing-horizon limit. -/
theorem eventualHittingProbability_minimal_solution
    (K : E → E → ℝ≥0∞) (hrow : ∀ x, ∑' y, K x y = 1)
    (F : Set E) (hF : MeasurableSet F) :
    (∀ x, x ∈ F → eventualHittingProbability K hrow F x = 1) ∧
    (∀ x, x ∉ F →
      eventualHittingProbability K hrow F x =
        ∑' y, K x y * eventualHittingProbability K hrow F y) ∧
    (∀ a : E → ℝ≥0∞,
      (∀ x, x ∈ F → a x = 1) →
      (∀ x, x ∉ F → a x = ∑' y, K x y * a y) →
      ∀ x, eventualHittingProbability K hrow F x ≤ a x) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    exact eventualHittingProbability_onTarget K hrow F hF x hx
  · intro x hx
    exact eventualHittingProbability_step K hrow F hF x hx
  · intro a haF haStep x
    exact homogeneousMarkovPathMeasure_everHit_le_solution
      K hrow F hF x a haF haStep

end ProSto.Markov
