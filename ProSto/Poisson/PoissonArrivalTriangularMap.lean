import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! Source `stato` (i): the actual triangular change of variables from waits
to arrival times. Its determinant is proved to be one, so its actual finite-
dimensional Lebesgue map is measure preserving. -/
open MeasureTheory Matrix
noncomputable section
namespace ProSto.Poisson

def poissonArrivalTriangularMatrix (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  fun i j => if j ≤ i then 1 else 0

theorem poissonArrivalTriangularMatrix_det (m : ℕ) :
    (poissonArrivalTriangularMatrix m).det = 1 := by
  have hl : (poissonArrivalTriangularMatrix m).IsLowerTriangular := by
    intro i j hij
    have h : i < j := hij
    simp [poissonArrivalTriangularMatrix, not_le.mpr h]
  rw [Matrix.det_of_isLowerTriangular _ hl]
  simp [poissonArrivalTriangularMatrix]

def poissonArrivalTriangularEquiv (m : ℕ) : (Fin m → ℝ) ≃L[ℝ] (Fin m → ℝ) :=
  (Matrix.toLinearEquiv (Pi.basisFun ℝ (Fin m)) (poissonArrivalTriangularMatrix m)
    (by rw [poissonArrivalTriangularMatrix_det]; exact isUnit_one)).toContinuousLinearEquiv

theorem poissonArrivalTriangularEquiv_apply (m : ℕ) (w : Fin m → ℝ) (i : Fin m) :
    poissonArrivalTriangularEquiv m w i = ∑ j : Fin m, if j ≤ i then w j else 0 := by
  change (Matrix.toLin (Pi.basisFun ℝ (Fin m)) (Pi.basisFun ℝ (Fin m))
    (poissonArrivalTriangularMatrix m) w) i = _
  rw [Matrix.toLin_eq_toLin']
  simp [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, poissonArrivalTriangularMatrix, ite_mul]

/-- The determinant-one triangular source substitution preserves Lebesgue measure. -/
theorem poissonArrivalTriangularEquiv_preserves_volume (m : ℕ) :
    MeasurePreserving (poissonArrivalTriangularEquiv m) volume volume := by
  refine ⟨(poissonArrivalTriangularEquiv m).continuous.measurable, ?_⟩
  have hm := Real.map_matrix_volume_pi_eq_smul_volume_pi
    (M := poissonArrivalTriangularMatrix m) (by rw [poissonArrivalTriangularMatrix_det]; norm_num)
  rw [poissonArrivalTriangularMatrix_det] at hm
  change Measure.map (Matrix.toLin (Pi.basisFun ℝ (Fin m)) (Pi.basisFun ℝ (Fin m))
    (poissonArrivalTriangularMatrix m)) volume = volume
  rw [Matrix.toLin_eq_toLin', Matrix.toLin'_apply']
  simpa only [abs_one, inv_one, ENNReal.ofReal_one, one_smul] using hm

end ProSto.Poisson
