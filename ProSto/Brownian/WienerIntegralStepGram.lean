import ProSto.Brownian.WienerIntegralTimeHilbert
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Analysis.Normed.Operator.Extend

/-! The actual source step-integral finite sum and its norm identity.
Equality of Brownian and time-indicator Gram matrices proves that the result
is independent of the finite decomposition of the integrand. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal InnerProductSpace
set_option autoImplicit false
noncomputable section
namespace ProSto.Brownian

abbrev SourceWienerStepCoefficients := ℝ≥0 →₀ ℝ

def sourceWienerStepIntegrand : SourceWienerStepCoefficients →ₗ[ℝ] SourceWienerHilbert :=
  Finsupp.linearCombination ℝ sourceWienerTimeVector

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P)

def sourceWienerStepIntegralRaw : SourceWienerStepCoefficients →ₗ[ℝ] Lp ℝ 2 P :=
  Finsupp.linearCombination ℝ (sourceWienerBrownianLp P B hB)

private theorem linearCombination_inner_of_gram
    {ι V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (v : ι → V) (w : ι → W) (h : ∀ i j,inner ℝ (v i) (v j) = inner ℝ (w i) (w j))
    (a b : ι →₀ ℝ) :
    inner ℝ (Finsupp.linearCombination ℝ v a) (Finsupp.linearCombination ℝ v b) =
      inner ℝ (Finsupp.linearCombination ℝ w a) (Finsupp.linearCombination ℝ w b) := by
  simp only [Finsupp.linearCombination_apply,Finsupp.sum,sum_inner,inner_sum,
    real_inner_smul_left,real_inner_smul_right]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [h j i]

theorem sourceWienerStepIntegralRaw_inner (a b : SourceWienerStepCoefficients) :
    inner ℝ (sourceWienerStepIntegralRaw P B hB a) (sourceWienerStepIntegralRaw P B hB b) =
      inner ℝ (sourceWienerStepIntegrand a) (sourceWienerStepIntegrand b) := by
  apply linearCombination_inner_of_gram
  intro s t
  rw [sourceWienerBrownianLp_inner,sourceWienerTimeVector_inner]

theorem sourceWienerStepIntegralRaw_norm (a : SourceWienerStepCoefficients) :
    ‖sourceWienerStepIntegralRaw P B hB a‖ = ‖sourceWienerStepIntegrand a‖ := by
  have he := sourceWienerStepIntegralRaw_inner P B hB a a
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at he
  nlinarith [norm_nonneg (sourceWienerStepIntegralRaw P B hB a),norm_nonneg (sourceWienerStepIntegrand a)]

/-- Actual decomposition-independence: no quotient compatibility contract is
assumed when defining the source finite Brownian increment sum. -/
theorem sourceWienerStepIntegralRaw_independent_of_decomposition
    (a b : SourceWienerStepCoefficients) (h : sourceWienerStepIntegrand a = sourceWienerStepIntegrand b) :
    sourceWienerStepIntegralRaw P B hB a = sourceWienerStepIntegralRaw P B hB b := by
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  have he := sourceWienerStepIntegralRaw_norm P B hB (a-b)
  rw [map_sub,map_sub,h,sub_self,norm_zero] at he
  exact he

/-- The genuine continuous linear map on the step subspace, constructed by
factoring the actual finite-sum map through its time-indicator image. -/
def sourceWienerStepIntegral : sourceWienerStepIntegrand.range →L[ℝ] Lp ℝ 2 P :=
  (sourceWienerStepIntegralRaw P B hB).compLeftInverse sourceWienerStepIntegrand

theorem sourceWienerStepIntegral_apply (a : SourceWienerStepCoefficients) :
    sourceWienerStepIntegral P B hB ⟨sourceWienerStepIntegrand a,LinearMap.mem_range_self _ a⟩ =
      sourceWienerStepIntegralRaw P B hB a := by
  exact LinearMap.compLeftInverse_apply_of_bdd _ _
    ⟨1,fun a => by rw [sourceWienerStepIntegralRaw_norm]; simp⟩ _ _ rfl

end ProSto.Brownian
