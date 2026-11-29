import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic

/-! Active `tlcmart`: the conditional-characteristic-function remainder.
The estimates are proved for the actual exponential, not posited as an
interface. The harmless small-jump constant exp(|t|) allows a direct use of
the exponential-series Taylor remainder, with delta<=1. -/
open scoped ComplexOrder
set_option autoImplicit false
noncomputable section
namespace ProSto.Martingales

def martingaleCltCharacteristicRemainder (t x : ℝ) : ℂ :=
  Complex.exp ((t*x : ℝ)*Complex.I) -
    (1 + (t*x : ℝ)*Complex.I - ((t^2/2*x^2 : ℝ) : ℂ))

theorem martingaleClt_exp_quadratic_remainder (z : ℂ) :
    ‖Complex.exp z-(1+z+z^2/2)‖ ≤ ‖z‖^3 * Real.exp ‖z‖ := by
  convert Complex.norm_exp_sub_sum_le_norm_mul_exp z 3 using 1
  norm_num [Finset.sum_range_succ]

theorem martingaleClt_characteristic_taylor (t x : ℝ) :
    ‖martingaleCltCharacteristicRemainder t x‖ ≤
      (|t| * |x|)^3 * Real.exp (|t| * |x|) := by
  have h := martingaleClt_exp_quadratic_remainder ((t*x : ℝ)*Complex.I)
  have he : (1 + ((t*x : ℝ) : ℂ)*Complex.I + (((t*x : ℝ) : ℂ)*Complex.I)^2/2) =
      (1 + (t*x : ℝ)*Complex.I - ((t^2/2*x^2 : ℝ) : ℂ)) := by
    push_cast
    ring_nf
    simp [Complex.I_sq]
    ring
  rw [he] at h
  simpa [martingaleCltCharacteristicRemainder,Complex.norm_mul,abs_mul] using h

theorem martingaleClt_characteristic_small_remainder (t x δ : ℝ)
    (hδ : 0 ≤ δ) (hδone : δ ≤ 1) (hx : |x| ≤ δ) :
    ‖martingaleCltCharacteristicRemainder t x‖ ≤
      (|t|^3 * Real.exp |t|) * δ * x^2 := by
  have hxone : |x| ≤ 1 := hx.trans hδone
  have hexp : Real.exp (|t| * |x|) ≤ Real.exp |t| := by
    apply Real.exp_le_exp.mpr
    nlinarith [abs_nonneg t]
  have hcube : |x|^3 ≤ δ*x^2 := by
    have h := mul_le_mul_of_nonneg_right hx (sq_nonneg x)
    nlinarith [sq_abs x]
  apply (martingaleClt_characteristic_taylor t x).trans
  rw [mul_pow]
  calc
    |t|^3 * |x|^3 * Real.exp (|t| * |x|) ≤
        |t|^3 * (δ*x^2) * Real.exp |t| := by
      gcongr
    _ = _ := by ring

theorem martingaleClt_characteristic_coarse_remainder (t x : ℝ) :
    ‖martingaleCltCharacteristicRemainder t x‖ ≤ 2+|t| * |x|+(t^2/2)*x^2 := by
  have he : ‖Complex.exp ((t*x : ℝ)*Complex.I)‖ = 1 := by
    rw [Complex.norm_exp]
    simp
  have hq : ‖((t^2/2*x^2 : ℝ) : ℂ)‖ = (t^2/2)*x^2 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  calc
    _ ≤ ‖Complex.exp ((t*x : ℝ)*Complex.I)‖ +
        ‖1 + (t*x : ℝ)*Complex.I - ((t^2/2*x^2 : ℝ) : ℂ)‖ := norm_sub_le _ _
    _ ≤ 1 + (‖(1 : ℂ)‖ + ‖(t*x : ℝ)*Complex.I‖ + ‖((t^2/2*x^2 : ℝ) : ℂ)‖) := by
      rw [he]
      exact add_le_add le_rfl ((norm_sub_le
        (1 + ((t*x : ℝ) : ℂ)*Complex.I) ((t^2/2*x^2 : ℝ) : ℂ)).trans
        (add_le_add (norm_add_le (1 : ℂ) (((t*x : ℝ) : ℂ)*Complex.I)) le_rfl))
    _ = _ := by simp [hq,Complex.norm_mul,abs_mul]; ring

theorem martingaleClt_characteristic_large_remainder (t x δ : ℝ)
    (hδ : 0 < δ) (hx : δ < |x|) :
    ‖martingaleCltCharacteristicRemainder t x‖ ≤
      (2/δ^2+|t|/δ+t^2/2)*x^2 := by
  have hsq : δ^2 ≤ x^2 := by nlinarith [sq_abs x,abs_nonneg x]
  have hrat : 1 ≤ x^2/δ^2 := (le_div_iff₀ (sq_pos_of_pos hδ)).mpr (by simpa)
  have htwo : (2 : ℝ) ≤ (2/δ^2)*x^2 := by
    have h := mul_le_mul_of_nonneg_left hrat (by norm_num : (0 : ℝ) ≤ 2)
    convert h using 1 <;> ring
  have habs : |x| ≤ x^2/δ := by
    apply (le_div_iff₀ hδ).mpr
    have h := mul_le_mul_of_nonneg_left hx.le (abs_nonneg x)
    nlinarith [sq_abs x]
  have hlin : |t| * |x| ≤ (|t|/δ)*x^2 := by
    convert mul_le_mul_of_nonneg_left habs (abs_nonneg t) using 1 <;> ring
  apply (martingaleClt_characteristic_coarse_remainder t x).trans
  nlinarith

/-- The actual two-scale bound feeding the conditional Lindeberg sum. -/
theorem martingaleClt_characteristic_remainder_bound (t x δ : ℝ)
    (hδ : 0 < δ) (hδone : δ ≤ 1) :
    ‖martingaleCltCharacteristicRemainder t x‖ ≤
      (|t|^3 * Real.exp |t|)*δ*x^2 +
        (2/δ^2+|t|/δ+t^2/2)*(if δ < |x| then x^2 else 0) := by
  by_cases hx : δ < |x|
  · rw [ite_eq_left hx]
    exact (martingaleClt_characteristic_large_remainder t x δ hδ hx).trans
      (le_add_of_nonneg_left (by positivity))
  · rw [ite_eq_right hx,mul_zero,add_zero]
    exact martingaleClt_characteristic_small_remainder t x δ hδ.le hδone (le_of_not_gt hx)

end ProSto.Martingales
