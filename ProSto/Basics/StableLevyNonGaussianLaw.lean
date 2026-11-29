import ProSto.Basics.StableLevyNondegenerateExponent
import ProSto.Basics.StableLevyContinuousExponentLaw
import Mathlib.Probability.Distributions.Gaussian.CharFun

/-! The constructed stable-domain law is genuinely non-Gaussian for
alpha below two, including degenerate-Gaussian boundary totalizations. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

theorem stableLevy_exponent_real_scaling (α p c t : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hc : 0 < c) :
    (stableLevyContinuousCharacteristicExponent α p (c*t)).re =
      c^α*(stableLevyContinuousCharacteristicExponent α p t).re := by
  have hh := congrArg Complex.re (stableLevy_exponent_scaling α p c t hα hα2 hp0 hp1 hc)
  simpa only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.add_re,
    Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,zero_sub,add_zero] using hh.symm

theorem stableLevyContinuousExponentLaw_not_gaussian (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (m : ℝ) (v : ℝ≥0) :
    (stableLevyContinuousExponentLaw α p hα hα2 hp0 hp1 : Measure ℝ) ≠ gaussianReal m v := by
  intro hEq
  have hG (t : ℝ) : ‖charFun (gaussianReal m v) t‖ = Real.exp (-(v : ℝ)*t^2/2) := by
    rw [charFun_gaussianReal,Complex.norm_exp]
    congr 1
    simp [pow_two,Complex.mul_re]
    ring
  have hpsi (t : ℝ) : (stableLevyContinuousCharacteristicExponent α p t).re =
      -(v : ℝ)*t^2/2 := by
    apply Real.exp_injective
    rw [← Complex.norm_exp,← stableLevyContinuousExponentLaw_characteristic α p t hα hα2 hp0 hp1,
      hEq,hG]
  have hrel : (stableLevyContinuousCharacteristicExponent α p 2).re =
      4*(stableLevyContinuousCharacteristicExponent α p 1).re := by
    rw [hpsi 2,hpsi 1]
    ring
  have hscale := stableLevy_exponent_real_scaling α p 2 1 hα hα2 hp0 hp1 (by norm_num)
  rw [mul_one] at hscale
  have hneg := stableLevyContinuousCharacteristicExponent_real_one_neg α p hα hα2 hp0 hp1
  have hpow : (2 : ℝ)^α < 4 := by
    have hh := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hα2
    norm_num [Real.rpow_two] at hh
    exact hh
  nlinarith [mul_pos (sub_pos.mpr hpow) (neg_pos.mpr hneg)]

end ProSto.Basics
