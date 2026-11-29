import ProSto.Gaussian.SourceVectorCovarianceMatrixMoments
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion

/-! The coordinate gradient and Hessian in French lines 70–74 for arbitrary
square-integrable random vectors, including noncentered vectors. -/
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace
noncomputable section
namespace ProSto.Gaussian

/-- The characteristic function of the original random vector is C² under
the second-moment assumption. Its actual gradient gives the mean, and its
negative Hessian equals the raw second-moment matrix K+mmᵀ. -/
theorem source_characteristic_mean_gradient_covariance_hessian
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {n : ℕ} (X : Ω → EuclideanSpace ℝ (Fin n)) (hX : MemLp X 2 P) :
    let φ := charFun (P.map X)
    let m := ∫ ω, X ω ∂P
    let b := EuclideanSpace.basisFun (Fin n) ℝ
    (∀ t, φ t = ∫ ω, Complex.exp (↑(inner ℝ (X ω) t) * Complex.I) ∂P) ∧
      ContDiff ℝ 2 φ ∧
      (∀ i, (m i : ℂ) = -Complex.I * fderiv ℝ φ 0 (b i)) ∧
      (∀ i j, covariance (fun ω => X ω i) (fun ω => X ω j) P + m i * m j =
        ∫ ω, X ω i * X ω j ∂P) ∧
      ∀ i j, ((∫ ω, X ω i * X ω j ∂P : ℝ) : ℂ) = -iteratedFDeriv ℝ 2 φ 0 ![b i,b j] := by
  let μ := P.map X
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hm := hX.aestronglyMeasurable.aemeasurable
  have hμ : MemLp id 2 μ := (memLp_map_measure_iff aestronglyMeasurable_id hm).mpr hX
  have hμ1 : MemLp id 1 μ := hμ.mono_exponent (by norm_num)
  have hb (z : EuclideanSpace ℝ (Fin n)) (i : Fin n) : inner ℝ z (b i) = z i := by
    simp [b,EuclideanSpace.basisFun_apply,EuclideanSpace.inner_single_right]
  refine ⟨?_,contDiff_charFun (n := 2) hμ,?_,?_,?_⟩
  · intro t
    rw [charFun_apply,integral_map hm (by fun_prop)]
  · intro i
    have hd := iteratedFDeriv_charFun (μ := μ) (t := 0) (n := 1) (by simpa using hμ1) (fun _ => b i)
    simp only [iteratedFDeriv_one_apply,Fin.prod_univ_one,hb,inner_zero_right,
      Complex.ofReal_zero,zero_mul,Complex.exp_zero,mul_one,pow_one,integral_complex_ofReal] at hd
    rw [hd,source_vector_mean_coordinate P X (hX.integrable (by norm_num))]
    change _ = -Complex.I * (Complex.I * ↑(∫ z : EuclideanSpace ℝ (Fin n), z i ∂P.map X))
    rw [integral_map hm (by fun_prop)]
    simp [← mul_assoc]
  · intro i j
    have hxi : MemLp (fun ω => X ω i) 2 P := hX.continuousLinearMap_comp (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    have hxj : MemLp (fun ω => X ω j) 2 P := hX.continuousLinearMap_comp (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    rw [source_vector_mean_coordinate P X (hX.integrable (by norm_num)) i,
      source_vector_mean_coordinate P X (hX.integrable (by norm_num)) j,covariance_eq_sub hxi hxj]
    simp only [Pi.mul_apply,sub_add_cancel]
  · intro i j
    have hd := iteratedFDeriv_charFun (μ := μ) (t := 0) (n := 2) hμ ![b i,b j]
    simp [Fin.prod_univ_two,hb,-Complex.ofReal_mul,integral_complex_ofReal] at hd
    rw [hd]
    change _ = -(-((∫ z : EuclideanSpace ℝ (Fin n), z i * z j ∂P.map X : ℝ) : ℂ))
    rw [integral_map hm (by fun_prop)]
    simp

end ProSto.Gaussian
