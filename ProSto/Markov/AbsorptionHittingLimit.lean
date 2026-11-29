import ProSto.Markov.AbsorptionFirstStepMixture
import Mathlib.MeasureTheory.Measure.Continuity

/-!
# Increasing-horizon limit for finite-state-space hitting events

Source: `ch-markov.tex:1277–1280`. The proof identifies the event of ever
hitting `F` with the increasing union of the events `{T_F ≤ n}`, then uses
continuity of measure from below. The finite-horizon probabilities have
already been identified with the source first-step recurrence.
-/

open MeasureTheory
open scoped ENNReal

namespace ProSto.Markov

variable {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E] [Countable E]

/-- Paths that visit the target set at some finite time. -/
def everHitSet (F : Set E) : Set (ℕ → E) :=
  {ω | ∃ k, ω k ∈ F}

omit [MeasurableSpace E] [MeasurableSingletonClass E] [Countable E] in
/-- The finite hitting events form an increasing sequence. -/
theorem pathHitSet_mono (F : Set E) : Monotone (fun n => pathHitSet n F) := by
  intro n m hnm ω hω
  change ∃ k, k ≤ n ∧ ω k ∈ F at hω
  change ∃ k, k ≤ m ∧ ω k ∈ F
  rcases hω with ⟨k, hk, hFk⟩
  exact ⟨k, le_trans hk hnm, hFk⟩

omit [MeasurableSpace E] [MeasurableSingletonClass E] [Countable E] in
/-- The ever-hit event is precisely the union of all finite-horizon hit
events. -/
theorem everHitSet_eq_iUnion (F : Set E) :
    everHitSet F = ⋃ n, pathHitSet n F := by
  ext ω
  constructor
  · change (∃ k, ω k ∈ F) → ω ∈ ⋃ n, pathHitSet n F
    rintro ⟨k, hk⟩
    simp only [Set.mem_iUnion]
    refine ⟨k, ?_⟩
    change ∃ j, j ≤ k ∧ ω j ∈ F
    exact ⟨k, le_rfl, hk⟩
  · change (ω ∈ ⋃ n, pathHitSet n F) → ∃ k, ω k ∈ F
    simp only [Set.mem_iUnion]
    rintro ⟨n, hn⟩
    change ∃ k, k ≤ n ∧ ω k ∈ F at hn
    obtain ⟨k, _hkn, hk⟩ := hn
    exact ⟨k, hk⟩

/-- The path-law probability of ever hitting `F` is the supremum of the
source's finite-horizon recurrence values. This is the increasing-limit step
used in the minimality proof of `abs`. -/
theorem homogeneousMarkovPathMeasure_everHit_eq_iSup_finiteHittingRecurrence
    (K : E → E → ℝ≥0∞) (hrow : ∀ x, ∑' y, K x y = 1)
    (F : Set E) (hF : MeasurableSet F) (x : E) :
    homogeneousMarkovPathMeasure K hrow x (everHitSet F) =
      ⨆ n, finiteHittingRecurrence K F n x := by
  rw [everHitSet_eq_iUnion]
  rw [(pathHitSet_mono F).measure_iUnion]
  congr 1
  funext n
  exact homogeneousMarkovPathMeasure_hitEvent_eq_finiteHittingRecurrence
    K hrow F hF x n

/-- Repeated substitution at every finite horizon gives the source's
minimality comparison for the actual eventual hitting probability. -/
theorem homogeneousMarkovPathMeasure_everHit_le_solution
    (K : E → E → ℝ≥0∞) (hrow : ∀ x, ∑' y, K x y = 1)
    (F : Set E) (hF : MeasurableSet F) (x : E) (a : E → ℝ≥0∞)
    (haF : ∀ y ∈ F, a y = 1)
    (haStep : ∀ y, y ∉ F → a y = ∑' z, K y z * a z) :
    homogeneousMarkovPathMeasure K hrow x (everHitSet F) ≤ a x := by
  rw [homogeneousMarkovPathMeasure_everHit_eq_iSup_finiteHittingRecurrence
    K hrow F hF x]
  apply iSup_le
  intro n
  exact finiteHittingRecurrence_le_solution K F a haF haStep n x

end ProSto.Markov
