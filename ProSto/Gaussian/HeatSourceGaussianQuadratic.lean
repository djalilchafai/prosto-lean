import ProSto.Gaussian.HeatSourceScaling
import Mathlib.MeasureTheory.Function.L2Space

/-! Gaussian quadratic moments for the actual heat-semigroup generator.
Source: the infinitesimal-generator sentence in ch-gaussiennes.tex:476.
The trace is computed in the actual canonical orthonormal basis. -/
open MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section
namespace ProSto.Gaussian

abbrev HeatGeneratorSpace (n : ℕ) := EuclideanSpace ℝ (Fin n)

theorem sourceHeatGaussian_norm_sq_integrable (n : ℕ) :
    Integrable (fun z : HeatGeneratorSpace n => ‖z‖^2) (stdGaussian _) := by
  exact (memLp_two_iff_integrable_sq_norm (f := id) (by fun_prop)).mp
    IsGaussian.memLp_two_id

theorem sourceHeatGaussian_coordinate_product (n : ℕ) (i j : Fin n) :
    (∫ z : HeatGeneratorSpace n,
      inner ℝ ((EuclideanSpace.basisFun (Fin n) ℝ) i) z *
      inner ℝ ((EuclideanSpace.basisFun (Fin n) ℝ) j) z ∂stdGaussian _) =
        if i=j then 1 else 0 := by
  have h := covarianceBilin_apply (μ := stdGaussian (HeatGeneratorSpace n))
    IsGaussian.memLp_two_id ((EuclideanSpace.basisFun (Fin n) ℝ) i)
      ((EuclideanSpace.basisFun (Fin n) ℝ) j)
  rw [covarianceBilin_stdGaussian] at h
  change inner ℝ ((EuclideanSpace.basisFun (Fin n) ℝ) i)
    ((EuclideanSpace.basisFun (Fin n) ℝ) j) = _ at h
  have hh : (∫ z : HeatGeneratorSpace n,
      inner ℝ ((EuclideanSpace.basisFun (Fin n) ℝ) i) z *
      inner ℝ ((EuclideanSpace.basisFun (Fin n) ℝ) j) z ∂stdGaussian _) =
      inner ℝ ((EuclideanSpace.basisFun (Fin n) ℝ) i)
        ((EuclideanSpace.basisFun (Fin n) ℝ) j) := by
    simpa only [id_eq,integral_id_stdGaussian,sub_zero] using h.symm
  exact hh.trans ((EuclideanSpace.basisFun (Fin n) ℝ).inner_eq_ite i j)

theorem sourceHeatGaussian_quadratic_integrable (n : ℕ)
    (B : HeatGeneratorSpace n →L[ℝ] HeatGeneratorSpace n →L[ℝ] ℝ) :
    Integrable (fun z => B z z) (stdGaussian _) := by
  apply ((sourceHeatGaussian_norm_sq_integrable n).const_mul ‖B‖).mono'
    (B.continuous.clm_apply continuous_id).aestronglyMeasurable
  filter_upwards [] with z
  calc ‖B z z‖ ≤ ‖B z‖ * ‖z‖ := (B z).le_opNorm z
       _ ≤ (‖B‖*‖z‖)*‖z‖ := mul_le_mul_of_nonneg_right (B.le_opNorm z) (norm_nonneg _)
       _ = ‖B‖*‖z‖^2 := by ring

theorem sourceHeatGaussian_quadratic_integral (n : ℕ)
    (B : HeatGeneratorSpace n →L[ℝ] HeatGeneratorSpace n →L[ℝ] ℝ) :
    (∫ z, B z z ∂stdGaussian (HeatGeneratorSpace n)) =
      ∑ i : Fin n, B ((EuclideanSpace.basisFun (Fin n) ℝ) i)
        ((EuclideanSpace.basisFun (Fin n) ℝ) i) := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hm : MemLp (id : HeatGeneratorSpace n → HeatGeneratorSpace n) 2 (stdGaussian _) :=
    IsGaussian.memLp_two_id
  have hi (i j : Fin n) : Integrable (fun z =>
      (inner ℝ (b i) z * inner ℝ (b j) z)*B (b j) (b i)) (stdGaussian _) :=
    ((hm.const_inner (b i)).integrable_mul (hm.const_inner (b j))).mul_const _
  have he (z : HeatGeneratorSpace n) : B z z =
      ∑ i : Fin n, ∑ j : Fin n,
        (inner ℝ (b i) z * inner ℝ (b j) z)*B (b j) (b i) := by
    calc B z z = B (∑ i,inner ℝ (b i) z • b i) (∑ j,inner ℝ (b j) z • b j) := by
           rw [b.sum_repr' z]
         _ = _ := by
           simp only [map_sum,map_smul,ContinuousLinearMap.sum_apply,
             ContinuousLinearMap.smul_apply,smul_eq_mul]
           simp_rw [Finset.mul_sum]
           congr 1
           ext i
           congr 1
           ext j
           ring
  calc
    (∫ z, B z z ∂stdGaussian (HeatGeneratorSpace n)) =
        ∫ z, ∑ i : Fin n, ∑ j : Fin n,
          (inner ℝ (b i) z * inner ℝ (b j) z)*B (b j) (b i) ∂stdGaussian _ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall he
    _ = _ := by
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
      simp_rw [integral_finsetSum _ (fun j _ => hi _ j),integral_mul_const]
      dsimp only [b]
      simp_rw [sourceHeatGaussian_coordinate_product]
      simp

end ProSto.Gaussian
