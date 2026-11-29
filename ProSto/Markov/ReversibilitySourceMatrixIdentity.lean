import ProSto.Markov.ReversibleFinitePathWeights
import Mathlib.LinearAlgebra.Matrix.Diagonal

/-! Source `revfonc`, equivalence of detailed balance and DP=PᵀD.
For a countable matrix, multiplication means the actual entrywise infinite
sum. Diagonal factors reduce each entry to a single summand, with no finite
state-space or positive-mass hypothesis. -/
open scoped ENNReal
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace ProSto.Markov

def sourceCountableMatrixProduct {E : Type*}
    (A B : Matrix E E ℝ≥0∞) : Matrix E E ℝ≥0∞ :=
  fun x y => ∑' z, A x z * B z y

theorem sourceCountableMatrixProduct_diagonal_left {E : Type*} [DecidableEq E]
    (μ : E → ℝ≥0∞) (K : Matrix E E ℝ≥0∞) (x y : E) :
    sourceCountableMatrixProduct (Matrix.diagonal μ) K x y = μ x * K x y := by
  unfold sourceCountableMatrixProduct
  rw [tsum_eq_single x]
  · simp
  · intro z hz
    simp [Matrix.diagonal, Ne.symm hz]

theorem sourceCountableMatrixProduct_diagonal_right {E : Type*} [DecidableEq E]
    (μ : E → ℝ≥0∞) (K : Matrix E E ℝ≥0∞) (x y : E) :
    sourceCountableMatrixProduct K.transpose (Matrix.diagonal μ) x y = μ y * K y x := by
  unfold sourceCountableMatrixProduct
  rw [tsum_eq_single y]
  · simp [mul_comm]
  · intro z hz
    simp [Matrix.diagonal, hz]

theorem sourceDetailedBalance_iff_matrix_identity {E : Type*} [DecidableEq E]
    (μ : E → ℝ≥0∞) (K : Matrix E E ℝ≥0∞) :
    SourceDetailedBalance μ K ↔
      sourceCountableMatrixProduct (Matrix.diagonal μ) K =
        sourceCountableMatrixProduct K.transpose (Matrix.diagonal μ) := by
  constructor
  · intro h
    funext x y
    simpa only [sourceCountableMatrixProduct_diagonal_left,
      sourceCountableMatrixProduct_diagonal_right] using h x y
  · intro h x y
    have he := congrFun (congrFun h x) y
    simpa only [sourceCountableMatrixProduct_diagonal_left,
      sourceCountableMatrixProduct_diagonal_right] using he

end ProSto.Markov
