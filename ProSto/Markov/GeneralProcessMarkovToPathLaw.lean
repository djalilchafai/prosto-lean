import ProSto.Markov.SourceMarkovPathLawToConstructCm

/-!
# From a process-space Markov condition to its trajectory law

Source: `ch-markov.tex:105–127, 191–214`. The earlier bridge starts with the
Markov conditional-probability rule on path space. Here we transfer that rule
from an arbitrary probability space to the image law of the measurable path
map. The resulting path law is then identified with `construct-cm` by the
previously audited path-space theorem. No path-law identity is assumed.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace ProSto.Markov

variable {Ω : Type*} [MeasurableSpace Ω]
variable {E : Type*} [Countable E] [MeasurableSpace E]
  [MeasurableSingletonClass E]

/-- Measurability of a finite path cylinder in the product path space. -/
private theorem measurableSet_pathHistoryCylinder_local
    (n : ℕ) (a : Fin (n + 1) → E) :
    MeasurableSet (pathHistoryCylinder n a) := by
  rw [show pathHistoryCylinder n a =
      ⋂ i : Fin (n + 1), (fun ω : ℕ → E => ω i.val) ⁻¹' {a i} by
        ext ω
        simp [pathHistoryCylinder]]
  exact MeasurableSet.iInter fun i =>
    (measurableSet_singleton (a i)).preimage
      (show Measurable (fun ω : ℕ → E => ω i.val) from measurable_pi_apply i.val)

/-- Measurability of a one-step extension of a finite history. -/
private theorem measurableSet_sourceHistoryNextEvent_local
    (n : ℕ) (a : Fin (n + 1) → E) (y : E) :
    MeasurableSet (sourceHistoryNextEvent n a y) := by
  unfold sourceHistoryNextEvent
  exact (measurableSet_pathHistoryCylinder_local n a).inter
    ((measurableSet_singleton y).preimage
      (measurable_pi_apply (n + 1)))

/-- The process-space finite-history event is the pullback of its path
cylinder. -/
private theorem processHistory_preimage_eq
    (X : Ω → ℕ → E) (n : ℕ) (a : Fin (n + 1) → E) :
    X ⁻¹' pathHistoryCylinder n a =
      {ω | ∀ i : Fin (n + 1), X ω i.val = a i} := by
  ext ω
  rfl

/-- The process-space joint history/next-state event is the pullback of the
path-space one-step cylinder. -/
private theorem processHistoryNext_preimage_eq
    (X : Ω → ℕ → E) (n : ℕ) (a : Fin (n + 1) → E) (y : E) :
    X ⁻¹' sourceHistoryNextEvent n a y =
      {ω | (∀ i : Fin (n + 1), X ω i.val = a i) ∧
        X ω (n + 1) = y} := by
  ext ω
  rfl

/-- A measurable process satisfying the source's positive-history conditional
transition rule has the canonical path law. The initial distribution and
stochastic transition rows are explicit data; `hMarkov` is the course's
finite-history conditional probability, stated only on positive-mass
histories as in its convention. -/
theorem generalProcess_map_eq_constructCm_of_markovCondition
    (X : Ω → ℕ → E) (hX : Measurable X)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : E → ℝ≥0∞) (hν : ∑' x, ν x = 1)
    (P : E → E → ℝ≥0∞) (hP : ∀ x, ∑' y, P x y = 1)
    (hInitial : ∀ x, μ {ω | X ω 0 = x} = ν x)
    (hMarkov : ∀ (n : ℕ) (a : Fin (n + 1) → E) (y : E),
      μ {ω | ∀ i : Fin (n + 1), X ω i.val = a i} ≠ 0 →
        μ {ω | (∀ i : Fin (n + 1), X ω i.val = a i) ∧
              X ω (n + 1) = y} /
          μ {ω | ∀ i : Fin (n + 1), X ω i.val = a i} =
            P (a (Fin.last n)) y) (default : E) :
    Measure.map X μ =
      ProSto.Poisson.nonExplosionConstructCmPathLaw ν hν P hP default := by
  classical
  let pathLaw : Measure (ℕ → E) := Measure.map X μ
  haveI : IsProbabilityMeasure pathLaw := by
    dsimp [pathLaw]
    infer_instance
  let L : SourceHomogeneousMarkovPathLaw (E := E) := {
    measure := pathLaw
    probability := inferInstance
    initialLaw := ν
    initialLaw_sum := hν
    transition := P
    transition_row_sum := hP
    initial_atom := by
      intro x
      have hEval : Measurable (fun z : ℕ → E => z 0) := measurable_pi_apply 0
      have hSet : MeasurableSet {z : ℕ → E | z 0 = x} :=
        (measurableSet_singleton x).preimage hEval
      calc
        pathLaw {z | z 0 = x} = μ {ω | X ω 0 = x} := by
          dsimp [pathLaw]
          rw [Measure.map_apply hX hSet]
          rfl
        _ = ν x := hInitial x
    markov_conditional := by
      intro n a y hPositive
      have hHistory : MeasurableSet (pathHistoryCylinder n a) :=
        measurableSet_pathHistoryCylinder_local n a
      have hNext : MeasurableSet (sourceHistoryNextEvent n a y) :=
        measurableSet_sourceHistoryNextEvent_local n a y
      have hμHistory : pathLaw (pathHistoryCylinder n a) =
          μ {ω | ∀ i : Fin (n + 1), X ω i.val = a i} := by
        dsimp [pathLaw]
        rw [Measure.map_apply hX hHistory, processHistory_preimage_eq]
      have hμNext : pathLaw (sourceHistoryNextEvent n a y) =
          μ {ω | (∀ i : Fin (n + 1), X ω i.val = a i) ∧
            X ω (n + 1) = y} := by
        dsimp [pathLaw]
        rw [Measure.map_apply hX hNext, processHistoryNext_preimage_eq]
      rw [hμNext, hμHistory]
      exact hMarkov n a y (by simpa [hμHistory] using hPositive)
  }
  have hEq := sourceMarkovPathLaw_eq_constructCm L default
  simpa [L, pathLaw] using hEq

end ProSto.Markov
