import Mathlib.Probability.Kernel.Basic
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.LinearAlgebra.Matrix.Notation

/-! The two-state transition matrix in `ch-markov.tex`, lines 253–275. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ProSto.Markov

/-- The matrix of the two-state chain, with directed switching probabilities
p₀ from state zero and p₁ from state one. -/
noncomputable def twoStateTransitionMatrix (p₀ p₁ : ℝ≥0∞) : Matrix (Fin 2) (Fin 2) ℝ≥0∞ :=
  !![1 - p₀, p₀; p₁, 1 - p₁]

private theorem row_sum (p₀ p₁ : ℝ≥0∞) (h₀ : p₀ ≤ 1) (h₁ : p₁ ≤ 1) (i : Fin 2) :
    ∑ j, twoStateTransitionMatrix p₀ p₁ i j = 1 := by
  rw [Fin.sum_univ_two]
  fin_cases i
  · exact tsub_add_cancel_of_le h₀
  · exact add_tsub_cancel_of_le h₁

/-- Each pair of switching probabilities in the unit interval defines a
Markov kernel whose row measures have the displayed singleton masses. -/
theorem exists_twoState_transition_kernel (p₀ p₁ : ℝ≥0∞) (h₀ : p₀ ≤ 1) (h₁ : p₁ ≤ 1) :
    ∃ K : Kernel (Fin 2) (Fin 2), IsMarkovKernel K ∧
      ∀ i j, K i {j} = twoStateTransitionMatrix p₀ p₁ i j := by
  let row (i : Fin 2) : PMF (Fin 2) :=
    PMF.ofFintype (twoStateTransitionMatrix p₀ p₁ i) (row_sum p₀ p₁ h₀ h₁ i)
  refine ⟨Kernel.ofFunOfCountable (fun i => (row i).toMeasure), ⟨fun i => ?_⟩, ?_⟩
  · exact inferInstanceAs (IsProbabilityMeasure (row i).toMeasure)
  · intro i j
    exact (row i).toMeasure_apply_singleton j (measurableSet_singleton j)

/-- Every transition kernel on two states has the displayed matrix. Its
off-diagonal entries determine the two holding probabilities. -/
theorem twoState_transition_kernel_matrix (K : Kernel (Fin 2) (Fin 2)) [IsMarkovKernel K] :
    (fun i j : Fin 2 => K i {j}) = twoStateTransitionMatrix (K 0 {1}) (K 1 {0}) := by
  have c₀ : ({0} : Set (Fin 2)) = {1}ᶜ := by ext i; fin_cases i <;> simp
  have c₁ : ({1} : Set (Fin 2)) = {0}ᶜ := by ext i; fin_cases i <;> simp
  funext i j
  fin_cases i <;> fin_cases j
  · change K 0 {0} = 1 - K 0 {1}
    rw [c₀, prob_compl_eq_one_sub (measurableSet_singleton _)]
  · rfl
  · rfl
  · change K 1 {1} = 1 - K 1 {0}
    rw [c₁, prob_compl_eq_one_sub (measurableSet_singleton _)]

/-- The chance of switching out of either state is one minus its holding
probability. -/
theorem twoState_transition_switching (K : Kernel (Fin 2) (Fin 2)) [IsMarkovKernel K] :
    K 0 {1} = 1 - K 0 {0} ∧ K 1 {0} = 1 - K 1 {1} := by
  have c₀ : ({0} : Set (Fin 2)) = {1}ᶜ := by ext i; fin_cases i <;> simp
  have c₁ : ({1} : Set (Fin 2)) = {0}ᶜ := by ext i; fin_cases i <;> simp
  exact ⟨c₁ ▸ prob_compl_eq_one_sub (measurableSet_singleton _),
    c₀ ▸ prob_compl_eq_one_sub (measurableSet_singleton _)⟩

end ProSto.Markov
