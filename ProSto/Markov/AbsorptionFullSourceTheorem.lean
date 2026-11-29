import ProSto.Markov.AbsorptionSourceBoundarySystem
import ProSto.Markov.AbsorptionSourcePathLaw

/-!
# Full source absorption theorem

Source: `ch-markov.tex:abs`. The source vectors are defined with the actual
least entrance time under P^x. Their primitive chain interpretation on any
original probability space is proved by trajectory-law uniqueness, rather
than imposed as a premise of the first-step calculation.
-/
open MeasureTheory Classical
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
universe u v
variable {E : Type u} [MeasurableSpace E] [MeasurableSingletonClass E] [Countable E]

/-- All numbered source clauses, including the generator reformulations. -/
structure SourceAbsorptionConclusions (K : E → E → ℝ≥0∞)
    (hrow : ∀ x, ∑' y, K x y = 1) (F : Set E) : Prop where
  probability_le_one : ∀ x, sourceFirstHitProbability K hrow F x ≤ 1
  probability_boundary : ∀ x ∈ F, sourceFirstHitProbability K hrow F x = 1
  probability_step : ∀ x ∉ F, sourceFirstHitProbability K hrow F x =
    ∑' y, K x y * sourceFirstHitProbability K hrow F y
  probability_minimal : ∀ a : E → ℝ≥0∞, (∀ x ∈ F, a x = 1) →
    (∀ x ∉ F, a x = ∑' y, K x y * a y) →
    ∀ x, sourceFirstHitProbability K hrow F x ≤ a x
  mean_boundary : ∀ x ∈ F, sourceFirstHitMean K hrow F x = 0
  mean_step : ∀ x ∉ F, sourceFirstHitMean K hrow F x =
    1 + ∑' y, K x y * sourceFirstHitMean K hrow F y
  mean_minimal : ∀ m : E → ℝ≥0∞, (∀ x ∈ F, m x = 0) →
    (∀ x ∉ F, m x = 1 + ∑' y, K x y * m y) →
    ∀ x, sourceFirstHitMean K hrow F x ≤ m x
  closed_probability : (∀ x ∈ F, ∀ y ∉ F, K x y = 0) →
    ∀ x, (∑' y, K x y * sourceFirstHitProbability K hrow F y) =
      sourceFirstHitProbability K hrow F x
  closed_mean : (∀ x ∈ F, ∀ y ∉ F, K x y = 0) →
    ∀ x, (if x ∈ F then 0 else 1) +
      (∑' y, K x y * sourceFirstHitMean K hrow F y) = sourceFirstHitMean K hrow F x
  closed_probability_generator : (∀ x ∈ F, ∀ y ∉ F, K x y = 0) →
    ∀ x, (∑' y, (K x y).toReal * (sourceFirstHitProbability K hrow F y).toReal) -
      (sourceFirstHitProbability K hrow F x).toReal = 0
  closed_mean_generator : (∀ x ∈ F, ∀ y ∉ F, K x y = 0) →
    ∀ x, sourceFirstHitMean K hrow F x ≠ ⊤ →
      (∑' y, (K x y).toReal * (sourceFirstHitMean K hrow F y).toReal) -
        (sourceFirstHitMean K hrow F x).toReal = -(if x ∈ F then 0 else 1 : ℝ)

/-- The complete source result from stochastic rows and an arbitrary target;
no supplied hitting recurrence, first-step identity or minimality contract. -/
theorem absorption_full_source_theorem (K : E → E → ℝ≥0∞)
    (hrow : ∀ x, ∑' y, K x y = 1) (F : Set E) :
    SourceAbsorptionConclusions K hrow F := by
  obtain ⟨haF, haS, haM, hmF, hmS, hmM⟩ := sourceAbsorption_minimal_systems K hrow F
  exact {
    probability_le_one := fun x => prob_le_one
    probability_boundary := haF
    probability_step := haS
    probability_minimal := haM
    mean_boundary := hmF
    mean_step := hmS
    mean_minimal := hmM
    closed_probability := fun hc => (sourceAbsorption_closed_systems K hrow F hc).1
    closed_mean := fun hc => (sourceAbsorption_closed_systems K hrow F hc).2
    closed_probability_generator := fun hc => (sourceAbsorption_closed_generators K hrow F hc).1
    closed_mean_generator := fun hc => (sourceAbsorption_closed_generators K hrow F hc).2 }

/-- Interpret the same vectors on every original source chain started at x.
Both the finite-hit event and the genuine extended first-hit expectation are
transported; the result does not condition on a possibly null starting atom. -/
theorem absorption_source_process_values {Ω : Type v} [MeasurableSpace Ω]
    (S : SourceMarkovProcess Ω E) (K : E → E → ℝ≥0∞)
    (hrow : ∀ x, ∑' y, K x y = 1) (F : Set E) (x : E)
    (hν : S.initialLaw = constructCmPointInitialLaw x) (hK : S.transition = K) :
    S.measure {ω | sourcePathFirstHit F (S.trajectory ω) < ⊤} =
      sourceFirstHitProbability K hrow F x ∧
    (∫⁻ ω, ENat.toENNReal (sourcePathFirstHit F (S.trajectory ω)) ∂S.measure) =
      sourceFirstHitMean K hrow F x := by
  have hmap := sourceMarkovProcess_map_eq_homogeneousMarkovPathMeasure S K hrow x hν hK
  have hF : MeasurableSet F := Set.to_countable F |>.measurableSet
  have hevent : MeasurableSet {ω : ℕ → E | sourcePathFirstHit F ω < ⊤} := by
    rw [← everHitSet_eq_firstHit_finite]
    change MeasurableSet {ω : ℕ → E | ∃ n, ω n ∈ F}
    simp only [show {ω : ℕ → E | ∃ n, ω n ∈ F} =
      ⋃ n, {ω | ω n ∈ F} by ext ω; simp]
    exact MeasurableSet.iUnion fun n => hF.preimage (measurable_pi_apply n)
  constructor
  · rw [sourceFirstHitProbability, ← hmap, Measure.map_apply S.measurable_trajectory hevent]
    rfl
  · rw [sourceFirstHitMean, ← hmap,
      lintegral_map (measurable_sourcePathFirstHit_value F hF) S.measurable_trajectory]

end ProSto.Markov
