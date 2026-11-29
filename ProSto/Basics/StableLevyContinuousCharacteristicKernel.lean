import ProSto.Basics.StableLevyCompensationDrift
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! A bounded continuous compensated Fourier kernel, with its actual
small-jump bound and integrable exponent. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace ProSto.Basics

def stableLevyContinuousCharacteristicKernel (t x : ℝ) : ℂ :=
  Complex.exp ((t*x : ℝ)*Complex.I)-1-
    ((t*stableLevyContinuousTruncation x : ℝ) : ℂ)*Complex.I

theorem stableLevyContinuousCharacteristicKernel_continuous (t : ℝ) :
    Continuous (stableLevyContinuousCharacteristicKernel t) := by
  unfold stableLevyContinuousCharacteristicKernel stableLevyContinuousTruncation stableLevyContinuousCutoff
  fun_prop

theorem stableLevyContinuousCharacteristicKernel_coarse (t x : ℝ) :
    ‖stableLevyContinuousCharacteristicKernel t x‖ ≤ 2+|t| := by
  have he : ‖Complex.exp (((t*x : ℝ) : ℂ)*Complex.I)‖ = 1 := by
    rw [Complex.norm_exp]; simp
  have hlin : ‖((t*stableLevyContinuousTruncation x : ℝ) : ℂ)*Complex.I‖ ≤ |t| := by
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg t) (stableLevyContinuousTruncation_abs_le_one x)
  unfold stableLevyContinuousCharacteristicKernel
  have hh := norm_sub_le
    (Complex.exp (((t*x : ℝ) : ℂ)*Complex.I)-1)
    (((t*stableLevyContinuousTruncation x : ℝ) : ℂ)*Complex.I)
  have hh' := norm_sub_le (Complex.exp (((t*x : ℝ) : ℂ)*Complex.I)) (1 : ℂ)
  rw [he,norm_one] at hh'
  linarith

def stableLevyContinuousCharacteristicTest (t : ℝ) : ℝ →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (stableLevyContinuousCharacteristicKernel t)
    (stableLevyContinuousCharacteristicKernel_continuous t) (2+|t|)
    (stableLevyContinuousCharacteristicKernel_coarse t)

theorem stableLevyContinuousCharacteristicKernel_compensation (t x : ℝ) :
    stableLevyContinuousCharacteristicKernel t x = stableLevyCharacteristicKernel t x+
      ((t : ℂ)*Complex.I)*(stableLevyCompensationDifference x : ℂ) := by
  unfold stableLevyContinuousCharacteristicKernel stableLevyCharacteristicKernel
    stableLevyCompensationDifference stableDomainTruncate
  split_ifs <;> push_cast <;> ring

theorem stableLevyContinuousCharacteristicKernel_square_bound (t x : ℝ) :
    ‖stableLevyContinuousCharacteristicKernel t x‖ ≤
      (t^2*Real.exp |t|+2+8*|t|)*min 1 (x^2) := by
  rw [stableLevyContinuousCharacteristicKernel_compensation]
  have hh := norm_add_le (stableLevyCharacteristicKernel t x)
    (((t : ℂ)*Complex.I)*(stableLevyCompensationDifference x : ℂ))
  have hd : ‖((t : ℂ)*Complex.I)*(stableLevyCompensationDifference x : ℂ)‖ ≤
      |t| * (8*min 1 (x^2)) := by
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one]
    exact mul_le_mul_of_nonneg_left (stableLevyCompensationDifference_square_bound x) (abs_nonneg t)
  nlinarith [stableLevyCharacteristicKernel_bound t x]

theorem stableLevyContinuousCharacteristicKernel_integrable (α p t : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Integrable (stableLevyContinuousCharacteristicKernel t) (stableLevyJumpMeasure α p) := by
  have hh := (stableLevyCharacteristicKernel_integrable α p t hα hα2 hp0 hp1).add
    ((stableLevyCompensationDifference_integrable α p hα hα2 hp0 hp1).ofReal.const_mul
      ((t : ℂ)*Complex.I))
  exact hh.congr (Eventually.of_forall (fun x =>
    (stableLevyContinuousCharacteristicKernel_compensation t x).symm))

def stableLevyContinuousCharacteristicExponent (α p t : ℝ) : ℂ :=
  ∫ x, stableLevyContinuousCharacteristicKernel t x ∂stableLevyJumpMeasure α p

theorem stableLevyContinuousCharacteristicExponent_compensation (α p t : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    stableLevyContinuousCharacteristicExponent α p t = stableLevyCharacteristicExponent α p t+
      ((t : ℂ)*Complex.I)*(stableLevyCompensationDrift α p : ℂ) := by
  have he := funext (stableLevyContinuousCharacteristicKernel_compensation t)
  rw [stableLevyContinuousCharacteristicExponent,he]
  rw [integral_add (f := stableLevyCharacteristicKernel t)
      (g := fun x : ℝ => ((t : ℂ)*Complex.I)*(stableLevyCompensationDifference x : ℂ))
      (stableLevyCharacteristicKernel_integrable α p t hα hα2 hp0 hp1)
      ((stableLevyCompensationDifference_integrable α p hα hα2 hp0 hp1).ofReal.const_mul _),
    integral_const_mul,integral_complex_ofReal]
  rfl

end ProSto.Basics
