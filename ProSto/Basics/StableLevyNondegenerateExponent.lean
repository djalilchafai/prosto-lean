import ProSto.Basics.StableLevyScalingDrift
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Strict negativity of the real exponent at one, derived from the
actual nonzero jump mass. This rules out a degenerate limiting law. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology ENNReal
noncomputable section
namespace ProSto.Basics

theorem stableLevyContinuousCharacteristicKernel_real_one (x : ℝ) :
    (stableLevyContinuousCharacteristicKernel 1 x).re = Real.cos x-1 := by
  simp [stableLevyContinuousCharacteristicKernel,Complex.exp_ofReal_mul_I_re]

theorem stableLevyContinuousCharacteristicExponent_real_one_neg (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (stableLevyContinuousCharacteristicExponent α p 1).re < 0 := by
  let ν := stableLevyJumpMeasure α p
  let f : ℝ → ℝ := fun x => 1-Real.cos x
  have hK := stableLevyContinuousCharacteristicKernel_integrable α p 1 hα hα2 hp0 hp1
  have hf : f = fun x => -(stableLevyContinuousCharacteristicKernel 1 x).re := by
    funext x
    rw [stableLevyContinuousCharacteristicKernel_real_one]
    dsimp [f]
    ring
  have hi : Integrable f ν := by
    rw [hf]
    exact hK.re.neg
  have hnn (x : ℝ) : 0 ≤ f x := sub_nonneg.mpr (Real.cos_le_one x)
  let A := {x : ℝ | Real.pi/2 < |x|} \ {x : ℝ | Real.pi < |x|}
  have hr : 0 < Real.pi/2 := by positivity
  have hrs : Real.pi/2 < Real.pi := by linarith [Real.pi_pos]
  have hsub : {x : ℝ | Real.pi < |x|} ⊆ {x : ℝ | Real.pi/2 < |x|} := by
    intro x hx
    exact hrs.trans hx
  have hA : 0 < ν A := by
    change 0 < stableLevyJumpMeasure α p ({x : ℝ | Real.pi/2 < |x|} \ {x : ℝ | Real.pi < |x|})
    rw [measure_sdiff hsub (by measurability)
      (by rw [stableLevyJumpMeasure_absolute_tail α p Real.pi hα hp0 hp1 Real.pi_pos]; finiteness)]
    rw [stableLevyJumpMeasure_absolute_tail α p (Real.pi/2) hα hp0 hp1 hr,
      stableLevyJumpMeasure_absolute_tail α p Real.pi hα hp0 hp1 Real.pi_pos]
    apply tsub_pos_iff_lt.mpr
    exact (ENNReal.ofReal_lt_ofReal_iff (rpow_pos_of_pos hr (-α))).mpr
      (Real.rpow_lt_rpow_of_neg hr hrs (neg_neg_of_pos hα))
  have hsupp : A ⊆ Function.support f := by
    intro x hx
    have hx0 : Real.pi/2 < |x| := hx.1
    have hx1 : |x| ≤ Real.pi := le_of_not_gt hx.2
    have hc := Real.cos_neg_of_pi_div_two_lt_of_lt hx0
      (by linarith [Real.pi_pos] : |x| < Real.pi+Real.pi/2)
    rw [Real.cos_abs] at hc
    change f x ≠ 0
    dsimp [f]
    linarith
  have hpos := (integral_pos_iff_support_of_nonneg hnn hi).mpr (hA.trans_le (measure_mono hsupp))
  rw [hf,integral_neg] at hpos
  change 0 < -(∫ x, RCLike.re (stableLevyContinuousCharacteristicKernel 1 x) ∂ν) at hpos
  have hK' : Integrable (stableLevyContinuousCharacteristicKernel 1) ν := hK
  rw [integral_re hK'] at hpos
  change 0 < -(stableLevyContinuousCharacteristicExponent α p 1).re at hpos
  linarith

end ProSto.Basics
