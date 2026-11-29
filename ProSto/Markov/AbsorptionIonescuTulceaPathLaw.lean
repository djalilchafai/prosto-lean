import Mathlib.Probability.Kernel.IonescuTulcea.Traj

/-!
# Ionescu–Tulcea trajectory law for a countable Markov kernel

Source: `ch-markov.tex`, Markov-chain definition and cylinder chaining formula,
lines 105–127. For a countable discrete state space and a stochastic matrix
`K`, this module turns each row of `K` into a Markov kernel and uses Mathlib's
Ionescu–Tulcea construction to obtain the law on infinite trajectories.

This establishes the path-space measure input that was missing from earlier
Markov submodules. The source-facing hitting-event recurrence is developed in
a separate module.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ProSto.Markov

variable {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E] [Countable E]

/-- A countable row of transition masses, represented as a measure on states. -/
noncomputable def transitionRowMeasure (K : E → E → ℝ≥0∞) (x : E) : Measure E :=
  Measure.sum fun y => K x y • Measure.dirac y

omit [MeasurableSingletonClass E] [Countable E] in
theorem transitionRowMeasure_univ (K : E → E → ℝ≥0∞) (x : E) :
    transitionRowMeasure K x Set.univ = ∑' y, K x y := by
  simp [transitionRowMeasure]

omit [MeasurableSingletonClass E] [Countable E] in
theorem transitionRowMeasure_isProbability
    (K : E → E → ℝ≥0∞) (hrow : ∀ x, ∑' y, K x y = 1) (x : E) :
    IsProbabilityMeasure (transitionRowMeasure K x) := by
  constructor
  rw [transitionRowMeasure_univ, hrow]

/-- The transition kernel at time `n`, depending on a history only through its
last state, as in the homogeneous-chain definition in the notes. -/
noncomputable def homogeneousStepKernel (K : E → E → ℝ≥0∞) (n : ℕ) :
    Kernel (Π _i : Finset.Iic n, E) E :=
  Kernel.ofFunOfCountable fun h =>
    transitionRowMeasure K (h ⟨n, Finset.mem_Iic.mpr le_rfl⟩)

theorem homogeneousStepKernel_isMarkov
    (K : E → E → ℝ≥0∞) (hrow : ∀ x, ∑' y, K x y = 1) (n : ℕ) :
    IsMarkovKernel (homogeneousStepKernel K n) := by
  constructor
  intro h
  exact transitionRowMeasure_isProbability K hrow
    (h ⟨n, Finset.mem_Iic.mpr le_rfl⟩)

/-- The Ionescu–Tulcea trajectory law started from the point mass at `x`. -/
noncomputable def homogeneousMarkovPathMeasure
    (K : E → E → ℝ≥0∞) (hrow : ∀ x, ∑' y, K x y = 1) (x : E) :
    Measure (ℕ → E) := by
  let : ∀ n, IsMarkovKernel (homogeneousStepKernel K n) :=
    fun n => homogeneousStepKernel_isMarkov K hrow n
  exact Kernel.trajMeasure (Measure.dirac x) (homogeneousStepKernel K)

instance homogeneousMarkovPathMeasure_isProbability
    (K : E → E → ℝ≥0∞) (hrow : ∀ x, ∑' y, K x y = 1) (x : E) :
    IsProbabilityMeasure (homogeneousMarkovPathMeasure K hrow x) := by
  unfold homogeneousMarkovPathMeasure
  let : ∀ n, IsMarkovKernel (homogeneousStepKernel K n) :=
    fun n => homogeneousStepKernel_isMarkov K hrow n
  infer_instance

end ProSto.Markov
