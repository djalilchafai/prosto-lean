import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-! A converse-moment prerequisite: bounded nonnegative sine approximants
force the corresponding actual even moment to exist, by Fatou's lemma.
The bounds must still be derived from local polynomial characteristic data
before this can contribute to the full Marcinkiewicz characterization.
-/

open MeasureTheory Filter
open scoped Topology ENNReal

noncomputable section
namespace ProSto.Gaussian

def marcinkiewiczGaussianSineApprox (n : ℕ) (x : ℝ) : ℝ :=
  ((n : ℝ) + 1) * Real.sin (x / ((n : ℝ) + 1))

theorem marcinkiewiczGaussianSineApprox_tendsto (x : ℝ) :
    Tendsto (fun n ↦ marcinkiewiczGaussianSineApprox n x) atTop (𝓝 x) := by
  have hd : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun n : ℕ ↦ x / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hd
  have hs := (Real.continuous_sinc.continuousAt.tendsto.comp ht).const_mul x
  simp only [Real.sinc_zero, mul_one] at hs
  apply hs.congr'
  filter_upwards [] with n
  dsimp [marcinkiewiczGaussianSineApprox]
  by_cases hx : x = 0
  · simp [hx]
  · have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    rw [Real.sinc_of_ne_zero (div_ne_zero hx hn)]
    field_simp

theorem marcinkiewiczGaussian_even_moment_of_sine_bounds
    (μ : Measure ℝ) (k : ℕ) (C : ℝ≥0∞) (hC : C ≠ ∞)
    (hbound : ∀ n : ℕ,
      (∫⁻ x, ENNReal.ofReal (marcinkiewiczGaussianSineApprox n x ^ (2*k)) ∂μ) ≤ C) :
    Integrable (fun x : ℝ ↦ x ^ (2*k)) μ := by
  let F : ℕ → ℝ → ℝ≥0∞ := fun n x ↦
    ENNReal.ofReal (marcinkiewiczGaussianSineApprox n x ^ (2*k))
  have hlim (x : ℝ) : Tendsto (fun n ↦ F n x) atTop (𝓝 (ENNReal.ofReal (x ^ (2*k)))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((marcinkiewiczGaussianSineApprox_tendsto x).pow (2*k))
  have hmeas (n : ℕ) : Measurable (F n) := by
    dsimp [F, marcinkiewiczGaussianSineApprox]
    fun_prop
  have hfat : (∫⁻ x, ENNReal.ofReal (x ^ (2*k)) ∂μ) ≤ C := by
    calc
      _ = ∫⁻ x, liminf (fun n ↦ F n x) atTop ∂μ :=
        lintegral_congr (fun x ↦ (hlim x).liminf_eq.symm)
      _ ≤ liminf (fun n ↦ ∫⁻ x, F n x ∂μ) atTop := lintegral_liminf_le hmeas
      _ ≤ C := liminf_le_of_frequently_le' (Eventually.of_forall hbound).frequently
  refine ⟨by fun_prop, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  have hpos (x : ℝ) : 0 ≤ x ^ (2*k) := by rw [pow_mul]; positivity
  simpa only [Real.norm_eq_abs, abs_of_nonneg (hpos _)] using hfat.trans_lt (lt_top_iff_ne_top.mpr hC)

end ProSto.Gaussian
