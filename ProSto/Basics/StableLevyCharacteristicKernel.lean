import ProSto.Basics.StableLevyJumpIntegrability
import Mathlib.Analysis.Complex.Exponential

/-! The compensated Fourier integrand for the actual asymmetric jump
measure. Compensation uses the canonical cutoff at one; this also keeps
the alpha-one centering visible. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology ENNReal
noncomputable section
namespace ProSto.Basics

def stableLevyCharacteristicKernel (t x : ℝ) : ℂ :=
  Complex.exp ((t*x : ℝ)*Complex.I) - 1 -
    (if |x| ≤ 1 then (t*x : ℝ)*Complex.I else 0)

theorem stableLevyCharacteristicKernel_measurable (t : ℝ) :
    Measurable (stableLevyCharacteristicKernel t) := by
  unfold stableLevyCharacteristicKernel
  apply Measurable.sub
  · fun_prop
  · apply Measurable.ite (by measurability) <;> fun_prop

theorem stableLevyCharacteristicKernel_bound (t x : ℝ) :
    ‖stableLevyCharacteristicKernel t x‖ ≤
      (t^2*Real.exp |t|+2)*min 1 (x^2) := by
  have hz : ‖((t*x : ℝ) : ℂ)*Complex.I‖ = |t| * |x| := by
    simp [Complex.norm_mul,abs_mul]
  by_cases hx : |x| ≤ 1
  · have hs : x^2 ≤ 1 := by nlinarith [sq_abs x,abs_nonneg x]
    rw [min_eq_right hs,stableLevyCharacteristicKernel,ite_eq_left hx]
    have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (((t*x : ℝ) : ℂ)*Complex.I) 2
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,
      Nat.factorial_zero,Nat.cast_one,div_one,pow_one,Nat.factorial_one] at h
    have he : Complex.exp (((t*x : ℝ) : ℂ)*Complex.I)-1-((t*x : ℝ) : ℂ)*Complex.I =
        Complex.exp (((t*x : ℝ) : ℂ)*Complex.I)-(1+((t*x : ℝ) : ℂ)*Complex.I) := by ring
    rw [he]
    rw [hz] at h
    apply h.trans
    have hex : Real.exp (|t| * |x|) ≤ Real.exp |t| := by
      apply Real.exp_le_exp.mpr
      nlinarith [abs_nonneg t]
    calc
      (|t| * |x|)^2*Real.exp (|t| * |x|) ≤ (|t| * |x|)^2*Real.exp |t| := by gcongr
      _ ≤ (t^2*Real.exp |t|+2)*x^2 := by rw [mul_pow,sq_abs,sq_abs]; nlinarith [sq_nonneg x]
  · have hs : 1 ≤ x^2 := by nlinarith [sq_abs x,abs_nonneg x,lt_of_not_ge hx]
    rw [min_eq_left hs,stableLevyCharacteristicKernel,ite_eq_right hx,sub_zero,mul_one]
    have he : ‖Complex.exp (((t*x : ℝ) : ℂ)*Complex.I)‖ = 1 := by
      rw [Complex.norm_exp]; simp
    calc
      _ ≤ ‖Complex.exp (((t*x : ℝ) : ℂ)*Complex.I)‖+‖(1 : ℂ)‖ := norm_sub_le _ _
      _ ≤ t^2*Real.exp |t|+2 := by
        rw [he,norm_one]
        nlinarith [mul_nonneg (sq_nonneg t) (Real.exp_pos |t|).le]

theorem stableLevyCharacteristicKernel_integrable (α p t : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Integrable (stableLevyCharacteristicKernel t) (stableLevyJumpMeasure α p) := by
  have hi : Integrable (fun x : ℝ => min 1 (x^2)) (stableLevyJumpMeasure α p) := by
    refine ⟨(by fun_prop),?_⟩
    apply (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (fun x =>
      le_min (by norm_num) (sq_nonneg x)))).mpr
    exact stableLevyJumpMeasure_levy_integrability α p hα hα2 hp0 hp1
  exact (hi.const_mul (t^2*Real.exp |t|+2)).mono'
    (stableLevyCharacteristicKernel_measurable t).aestronglyMeasurable
    (Filter.Eventually.of_forall (stableLevyCharacteristicKernel_bound t))

def stableLevyCharacteristicExponent (α p t : ℝ) : ℂ :=
  ∫ x, stableLevyCharacteristicKernel t x ∂stableLevyJumpMeasure α p

theorem stableLevyCharacteristicExponent_zero (α p : ℝ) :
    stableLevyCharacteristicExponent α p 0 = 0 := by
  simp [stableLevyCharacteristicExponent,stableLevyCharacteristicKernel]

end ProSto.Basics
