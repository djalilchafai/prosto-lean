import ProSto.Gaussian.GaussianSimulationCholeskyGram
import Mathlib.Probability.HasLaw

/-! exovg.tex:70–72. Apply a covariance factor to finitely many independent
actual scalar standard normals. The vector input law is derived from scalar
laws and independence, rather than assumed. -/
open MeasureTheory ProbabilityTheory
open scoped MatrixOrder
noncomputable section
namespace ProSto.Gaussian

def gaussianSimulationDraw {d : ℕ} (m : EuclideanSpace ℝ (Fin d))
    (A : Matrix (Fin d) (Fin d) ℝ) (z : Fin d → ℝ) : EuclideanSpace ℝ (Fin d) :=
  m + matrixEuclideanMap A (WithLp.toLp 2 z)

theorem gaussianSimulationDraw_coordinate {d : ℕ} (m : EuclideanSpace ℝ (Fin d))
    (A : Matrix (Fin d) (Fin d) ℝ) (z : Fin d → ℝ) (i : Fin d) :
    gaussianSimulationDraw m A z i = m i + ∑ j, A i j * z j := by
  change m i + (matrixEuclideanMap A (WithLp.toLp 2 z)).ofLp i = _
  rw [matrixEuclideanMap_apply_ofLp]
  rfl

theorem gaussianSimulation_scalar_input_vector_law
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {d : ℕ}
    (Z : Fin d → Ω → ℝ) (hind : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) (gaussianReal 0 1) P) :
    HasLaw (fun ω => WithLp.toLp 2 (fun i => Z i ω))
      (multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ)) P := by
  have hraw := hind.hasLaw_pi hZ
  have ht : HasLaw (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d))
      (stdGaussian (EuclideanSpace ℝ (Fin d))) (Measure.pi (fun _ : Fin d => gaussianReal 0 1)) :=
    ⟨by fun_prop, map_pi_eq_stdGaussian⟩
  rw [multivariateGaussian_zero_one]
  exact ht.comp hraw

theorem gaussianSimulationDraw_hasLaw
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {d : ℕ}
    (Z : Fin d → Ω → ℝ) (hind : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) (gaussianReal 0 1) P)
    (m : EuclideanSpace ℝ (Fin d)) (A : Matrix (Fin d) (Fin d) ℝ) :
    HasLaw (fun ω => gaussianSimulationDraw m A (fun i => Z i ω))
      (multivariateGaussian m (A * A.transpose)) P := by
  let G : Ω → EuclideanSpace ℝ (Fin d) := fun ω => WithLp.toLp 2 (fun i => Z i ω)
  have hG := gaussianSimulation_scalar_input_vector_law P Z hind hZ
  have he := vgcov_affine_canonical_law G (fun _ => 0) 1 Matrix.PosSemidef.one hG A m
  have hz : WithLp.toLp 2 (fun _ : Fin d => (0 : ℝ)) = (0 : EuclideanSpace ℝ (Fin d)) := rfl
  simp only [hz, map_zero, add_zero, Matrix.mul_one] at he
  refine ⟨?_, he⟩
  exact (show Measurable (fun x : EuclideanSpace ℝ (Fin d) => m + matrixEuclideanMap A x) by
    fun_prop).comp_aemeasurable hG.aemeasurable

end ProSto.Gaussian
