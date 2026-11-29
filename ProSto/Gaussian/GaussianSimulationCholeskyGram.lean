import ProSto.Gaussian.AffineCanonicalLaw
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

/-! exovg.tex:70–72. A lower-triangular, nonnegative-diagonal Gram factor
is constructed from the rows of any real square matrix. Degenerate rows are
handled by the full orthonormal-basis extension in Gram–Schmidt. -/
open MeasureTheory ProbabilityTheory InnerProductSpace
noncomputable section
namespace ProSto.Gaussian

def gaussianSimulationGramRows {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (i : Fin d) : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (A i)

def gaussianSimulationGramBasis {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) :=
  gramSchmidtOrthonormalBasis (by simp) (gaussianSimulationGramRows A)

def gaussianSimulationGramCoefficients {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  fun i j => (gaussianSimulationGramBasis A).repr (gaussianSimulationGramRows A i) j

def gaussianSimulationGramLower {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  fun i j => gaussianSimulationGramCoefficients A i j *
    (if gaussianSimulationGramCoefficients A j j < 0 then -1 else 1)

theorem gaussianSimulationGramCoefficients_lower {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) (hij : i < j) :
    gaussianSimulationGramCoefficients A i j = 0 := by
  exact gramSchmidtOrthonormalBasis_inv_triangular' (by simp)
    (gaussianSimulationGramRows A) hij

theorem gaussianSimulationGramCoefficients_mul_transpose {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) :
    gaussianSimulationGramCoefficients A * (gaussianSimulationGramCoefficients A).transpose =
      A * A.transpose := by
  ext i j
  have hi := (gaussianSimulationGramBasis A).repr.inner_map_map
    (gaussianSimulationGramRows A i) (gaussianSimulationGramRows A j)
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial, gaussianSimulationGramCoefficients,
    gaussianSimulationGramRows, WithLp.ofLp_toLp, mul_comm] using hi

theorem gaussianSimulationGramLower_properties {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) :
    (∀ i j : Fin d, i < j → gaussianSimulationGramLower A i j = 0) ∧
    (∀ i : Fin d, 0 ≤ gaussianSimulationGramLower A i i) ∧
    gaussianSimulationGramLower A * (gaussianSimulationGramLower A).transpose = A * A.transpose := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    simp [gaussianSimulationGramLower, gaussianSimulationGramCoefficients_lower A i j hij]
  · intro i
    by_cases hi : gaussianSimulationGramCoefficients A i i < 0
    · simp [gaussianSimulationGramLower, hi, le_of_lt hi]
    · simp [gaussianSimulationGramLower, hi, le_of_not_gt hi]
  · rw [← gaussianSimulationGramCoefficients_mul_transpose A]
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, gaussianSimulationGramLower]
    apply Finset.sum_congr rfl
    intro k _
    split_ifs <;> ring

end ProSto.Gaussian
