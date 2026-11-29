import ProSto.Markov.SourceKernelLawMeasures
import Mathlib.Probability.ConditionalProbability

/-! Conditional n-step transitions of the given Markov chain at its starting
state (`ch-markov.tex`, lines 308–314). -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ProSto.Markov

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
  [Countable E] [MeasurableSingletonClass E] [DecidableEq E]

/-- Assign each starting state the probability row of the n-th power.
These rows are defined also for states of zero initial mass. -/
noncomputable def iteratedTransitionKernel (S : SourceMarkovProcess Ω E) (n : ℕ) : Kernel E E :=
  Kernel.ofFunOfCountable (transitionRowMeasure (countableKernelPower S.transition n))

instance iteratedTransitionKernel_isMarkov (S : SourceMarkovProcess Ω E) (n : ℕ) : IsMarkovKernel (iteratedTransitionKernel S n) :=
  ⟨transitionRowMeasure_isProbability _ (sourceKernelPower_row_sum _ S.transition_row_sum n)⟩

theorem iteratedTransitionKernel_singleton (S : SourceMarkovProcess Ω E) (n : ℕ) (x y : E) :
    iteratedTransitionKernel S n x {y} = countableKernelPower S.transition n x y :=
  source_transitionRowMeasure_singleton _ _ _

/-- On every occupied starting state the n-step kernel gives the actual
event-conditional probability of the later observation. -/
theorem source_conditional_transition_singleton (S : SourceMarkovProcess Ω E) (n : ℕ)
    (x y : E) (hx : S.initialLaw x ≠ 0) :
    S.measure[{ω | S.trajectory ω n = y} | {ω | S.trajectory ω 0 = x}] =
      iteratedTransitionKernel S n x {y} := by
  have hm : MeasurableSet {ω | S.trajectory ω 0 = x} :=
    (measurableSet_singleton x).preimage (sourceMarkovProcess_coordinate_measurable S 0)
  rw [cond_apply hm, iteratedTransitionKernel_singleton]
  rw [mul_comm, ← div_eq_mul_inv]
  exact sourceMarkovProcess_conditional_transition_power S n x y hx

/-- The whole conditional law at time n is the sum of the Dirac masses
weighted by the n-step transition probabilities. -/
theorem source_conditional_transition_law (S : SourceMarkovProcess Ω E) (n : ℕ)
    (x : E) (hx : S.initialLaw x ≠ 0) :
    (S.measure[|{ω | S.trajectory ω 0 = x}]).map (fun ω => S.trajectory ω n) =
      Measure.sum (fun y : E => countableKernelPower S.transition n x y • Measure.dirac y) := by
  apply Measure.ext_of_singleton
  intro y
  rw [Measure.map_apply (sourceMarkovProcess_coordinate_measurable S n) (measurableSet_singleton y)]
  change S.measure[{ω | S.trajectory ω n = y} | {ω | S.trajectory ω 0 = x}] =
    iteratedTransitionKernel S n x {y}
  exact source_conditional_transition_singleton S n x y hx

/-- At zero steps the kernel is the identity on states, and at one step
its singleton masses recover the original transition matrix. -/
theorem iteratedTransitionKernel_zero_one (S : SourceMarkovProcess Ω E) (x y : E) :
    iteratedTransitionKernel S 1 x {y} = S.transition x y ∧
    iteratedTransitionKernel S 0 x {y} = if x = y then 1 else 0 := by
  simp [iteratedTransitionKernel_singleton, countableKernelPower, countableKernelComp, ite_mul]

end ProSto.Markov
