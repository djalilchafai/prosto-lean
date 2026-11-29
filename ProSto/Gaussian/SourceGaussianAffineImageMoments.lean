import ProSto.Gaussian.VgcovSourceIndependence

/-! The affine Gaussian image law and its moments, in the original probability
space, for `ch-gaussiennes.tex` lines 165–167. -/

open MeasureTheory ProbabilityTheory

namespace ProSto.Gaussian

/-- Applying a rectangular matrix and a translation gives the stated Gaussian
law. Its mean and each entry of its covariance are the actual integrals and
covariances of the transformed observations on the given probability space. -/
theorem gaussian_affine_image_law_mean_covariance
    {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {P : Measure Ω} (X : Ω → EuclideanSpace ℝ ι)
    (m : EuclideanSpace ℝ ι) (K : Matrix ι ι ℝ) (hK : K.PosSemidef)
    (hX : HasLaw X (multivariateGaussian m K) P)
    (b : EuclideanSpace ℝ κ) (A : Matrix κ ι ℝ) :
    let Y := fun ω => b + matrixEuclideanMap A (X ω)
    let mean := b + matrixEuclideanMap A m
    let C := A * K * A.transpose
    HasLaw Y (multivariateGaussian mean C) P ∧ (∫ ω, Y ω ∂P) = mean ∧
      ∀ i j, covariance (fun ω => Y ω i) (fun ω => Y ω j) P = C i j := by
  let Y := fun ω => b + matrixEuclideanMap A (X ω)
  let C := A * K * A.transpose
  have hC : C.PosSemidef := by
    simpa only [C, Matrix.conjTranspose_eq_transpose_of_trivial] using hK.mul_mul_conjTranspose_same A
  have hY : HasLaw Y (multivariateGaussian (b + matrixEuclideanMap A m) C) P := by
    refine ⟨?_, vgcov_affine_canonical_law X m.ofLp K hK hX A b⟩
    exact (show Measurable (fun x => b + matrixEuclideanMap A x) by fun_prop).comp_aemeasurable
      hX.aemeasurable
  exact ⟨hY, hY.integral_eq.trans integral_id_multivariateGaussian,
    canonicalGaussian_coordinate_covariance Y _ C hC hY⟩

end ProSto.Gaussian
