import ProSto.Gaussian.CramerGaussianExponentialMoments

/-! Consequences of the primitive independent Gaussian-sum assumptions.
These include factorization on the entire complex plane and the complete
zero-variance boundary.  The positive-variance decomposition is not asserted.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

namespace ProSto.Gaussian

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {X Y : Ω → ℝ}

theorem cramerGaussian_complexMGF_factorization
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hXY : IndepFun X Y P) (z : ℂ) :
    complexMGF (fun ω ↦ X ω + Y ω) P z =
      complexMGF X P z * complexMGF Y P z := by
  have hE := hXY.comp
    (show Measurable (fun x : ℝ ↦ Complex.exp (z * x)) by fun_prop)
    (show Measurable (fun y : ℝ ↦ Complex.exp (z * y)) by fun_prop)
  simp only [complexMGF, Complex.ofReal_add, mul_add, Complex.exp_add]
  exact hE.integral_fun_mul_eq_mul_integral
    (by fun_prop) (by fun_prop)

theorem cramerGaussian_complexMGF_product
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hXY : IndepFun X Y P)
    (hS : HasGaussianLaw (fun ω ↦ X ω + Y ω) P) (z : ℂ) :
    complexMGF X P z * complexMGF Y P z =
      Complex.exp (z * (∫ ω, X ω + Y ω ∂P) +
        (Var[fun ω ↦ X ω + Y ω; P]).toNNReal * z ^ 2 / 2) := by
  rw [← cramerGaussian_complexMGF_factorization hX hY hXY z]
  exact complexMGF_gaussianReal (cramerGaussian_sum_hasLaw hS) z

theorem cramerGaussian_complexMGF_ne_zero
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hXY : IndepFun X Y P)
    (hS : HasGaussianLaw (fun ω ↦ X ω + Y ω) P) (z : ℂ) :
    complexMGF X P z ≠ 0 ∧ complexMGF Y P z ≠ 0 := by
  apply mul_ne_zero_iff.mp
  rw [cramerGaussian_complexMGF_product hX hY hXY hS z]
  exact Complex.exp_ne_zero _

theorem cramerGaussian_variance_split
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hXY : IndepFun X Y P)
    (hS : HasGaussianLaw (fun ω ↦ X ω + Y ω) P) :
    Var[fun ω ↦ X ω + Y ω; P] = Var[X; P] + Var[Y; P] := by
  obtain ⟨hL, hR⟩ := cramerGaussian_summands_memLp hX hY hXY hS 2
  exact hXY.variance_fun_add hL hR

theorem cramerGaussian_zero_variance_decomposition
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hXY : IndepFun X Y P)
    (hS : HasGaussianLaw (fun ω ↦ X ω + Y ω) P)
    (hV : Var[fun ω ↦ X ω + Y ω; P] = 0) :
    HasGaussianLaw X P ∧ HasGaussianLaw Y P := by
  obtain ⟨hL, hR⟩ := cramerGaussian_summands_memLp hX hY hXY hS 2
  have hv := cramerGaussian_variance_split hX hY hXY hS
  have hVL : Var[X; P] = 0 := by linarith [variance_nonneg X P, variance_nonneg Y P]
  have hVR : Var[Y; P] = 0 := by linarith [variance_nonneg X P, variance_nonneg Y P]
  have hconst (c : ℝ) : HasGaussianLaw (fun _ : Ω ↦ c) P := by
    refine ⟨measurable_const.aemeasurable, ?_⟩
    simpa using (inferInstance : IsGaussian (Measure.dirac c))
  have hXL : X =ᵐ[P] fun _ ↦ ∫ ω, X ω ∂P := ae_eq_integral_of_variance_eq_zero hL hVL
  have hYR : Y =ᵐ[P] fun _ ↦ ∫ ω, Y ω ∂P := ae_eq_integral_of_variance_eq_zero hR hVR
  exact ⟨(hconst _).congr hXL.symm, (hconst _).congr hYR.symm⟩

end ProSto.Gaussian
