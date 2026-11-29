import ProSto.Gaussian.MarcinkiewiczGaussianPositiveDifferenceKernel
import ProSto.Gaussian.MarcinkiewiczGaussianSineMomentFatou
import Mathlib.Analysis.Normed.Group.Bounded

/-! Moment recovery from genuine smooth local characteristic-function data.
No moment hypothesis on the probability measure is used by this stage.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

noncomputable section
namespace ProSto.Gaussian

theorem marcinkiewiczGaussian_difference_congr_on_radius
    (f g : ℝ → ℝ) (hs : List ℝ) (r : ℝ)
    (hfg : ∀ y, |y| ≤ r → f y = g y) (x : ℝ)
    (hx : |x| + (hs.map abs).sum ≤ r) :
    darmoisSkitovichIteratedDifference hs f x =
      darmoisSkitovichIteratedDifference hs g x := by
  induction hs generalizing x with
  | nil => exact hfg x (by simpa using hx)
  | cons h hs ih =>
    simp only [darmoisSkitovichIteratedDifference_cons, darmoisSkitovichDifference]
    rw [ih (x+h) (by
      simp only [List.map_cons, List.sum_cons] at hx
      linarith [abs_add_le x h]), ih x (by
      simp only [List.map_cons, List.sum_cons] at hx
      linarith [abs_nonneg h])]

theorem marcinkiewiczGaussian_even_moment_of_eventual_sine_bounds
    (μ : Measure ℝ) (k : ℕ) (C : ℝ≥0∞) (hC : C ≠ ∞)
    (hbound : ∀ᶠ n : ℕ in atTop,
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
      _ ≤ C := liminf_le_of_frequently_le' hbound.frequently
  refine ⟨by fun_prop, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  have hpos (x : ℝ) : 0 ≤ x ^ (2*k) := by rw [pow_mul]; positivity
  simpa only [Real.norm_eq_abs, abs_of_nonneg (hpos _)] using hfat.trans_lt (lt_top_iff_ne_top.mpr hC)

theorem marcinkiewiczGaussian_sine_kernel_identity (n k : ℕ) (x : ℝ) :
    marcinkiewiczGaussianSineApprox n x ^ (2*k) =
      ((((n : ℝ)+1)^2 / 4)^k) *
        marcinkiewiczGaussianPositiveKernel (2/((n : ℝ)+1)) x ^ k := by
  have hker : marcinkiewiczGaussianPositiveKernel (2/((n : ℝ)+1)) x =
      4 * Real.sin (x/((n : ℝ)+1)) ^ 2 := by
    unfold marcinkiewiczGaussianPositiveKernel
    rw [show (2/((n : ℝ)+1))*x = 2*(x/((n : ℝ)+1)) by ring, Real.cos_two_mul]
    nlinarith [Real.sin_sq_add_cos_sq (x/((n : ℝ)+1))]
  rw [hker, ← mul_pow]
  unfold marcinkiewiczGaussianSineApprox
  rw [pow_mul, mul_pow]
  congr 1
  ring

theorem marcinkiewiczGaussian_even_moments_of_local_smooth_charFun
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (F : ℕ → ℝ → ℝ)
    (hF : ∀ j x, HasDerivAt (F j) (F (j+1) x) x)
    (hFc : ∀ j, Continuous (F j))
    (hlocal : (fun t ↦ (charFun μ t).re) =ᶠ[𝓝 0] F 0) (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ (2*k)) μ := by
  obtain ⟨r, hr, heq⟩ := Metric.mem_nhds_iff.mp hlocal
  let δ := min 1 (r/2)
  have hδ : 0 < δ := lt_min (by norm_num) (half_pos hr)
  have hfg (y : ℝ) (hy : |y| ≤ δ) : (charFun μ y).re = F 0 y := by
    apply heq
    simp only [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact hy.trans_lt ((min_le_right 1 (r/2)).trans_lt (half_lt_self hr))
  obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc (-1 : ℝ) 1)).exists_bound_of_continuousOn
    (hFc (2*k)).continuousOn
  let h : ℕ → ℝ := fun n ↦ 2/((n : ℝ)+1)
  let A : ℕ → ℝ := fun n ↦ ((n : ℝ)+1)^2 / 4
  have hh (n : ℕ) : 0 < h n := by dsimp [h]; positivity
  have hlim : Tendsto (fun n ↦ 2*k*|h n|) atTop (𝓝 (0 : ℝ)) := by
    have h0 : Tendsto h atTop (𝓝 (0 : ℝ)) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
    simpa using h0.abs.const_mul (2*(k : ℝ))
  have hsmall : ∀ᶠ n : ℕ in atTop, 2*k*|h n| ≤ δ :=
    (hlim.eventually (gt_mem_nhds hδ)).mono fun _ hn ↦ hn.le
  apply marcinkiewiczGaussian_even_moment_of_eventual_sine_bounds μ k
    (ENNReal.ofReal C) ENNReal.ofReal_ne_top
  filter_upwards [hsmall] with n hn
  let hs := marcinkiewiczGaussianSymmetricSteps (h n) k
  have hsum : (hs.map abs).sum = 2*k*|h n| :=
    marcinkiewiczGaussianSymmetricSteps_sum (h n) k
  have heqD := marcinkiewiczGaussian_difference_congr_on_radius
    (fun t ↦ (charFun μ t).re) (F 0) hs δ hfg 0 (by simpa [hsum] using hn)
  have hDb := marcinkiewiczGaussian_iterated_difference_bound F hF hs 1 C
    (fun y hy ↦ by
      rw [show hs.length = 2*k from marcinkiewiczGaussianSymmetricSteps_length (h n) k]
      simpa only [Real.norm_eq_abs] using hC y (abs_le.mp hy))
    0 (by simpa [hsum] using hn.trans (min_le_left 1 (r/2)))
  rw [← heqD] at hDb
  have hI := marcinkiewiczGaussian_positive_difference_integral μ (h n) 0 k
  simp only [zero_mul, Real.cos_zero, one_mul] at hI
  have hDb' : |∫ x, marcinkiewiczGaussianPositiveKernel (h n) x ^ k ∂μ| ≤ C*|h n|^(2*k) := by
    simpa only [hs, hI, marcinkiewiczGaussianSymmetricSteps_prod, zero_add] using hDb
  have hIntK : Integrable (fun x ↦ marcinkiewiczGaussianPositiveKernel (h n) x ^ k) μ := by
    simpa only [zero_mul, Real.cos_zero, one_mul] using
      marcinkiewiczGaussianPositiveKernel_integrable μ (h n) 0 k
  have hIntA : Integrable (fun x ↦ marcinkiewiczGaussianSineApprox n x ^ (2*k)) μ := by
    apply (hIntK.const_mul (A n ^ k)).congr
    filter_upwards [] with x
    exact (marcinkiewiczGaussian_sine_kernel_identity n k x).symm
  have hIA : (∫ x, marcinkiewiczGaussianSineApprox n x ^ (2*k) ∂μ) =
      A n ^ k * ∫ x, marcinkiewiczGaussianPositiveKernel (h n) x ^ k ∂μ := by
    simp_rw [marcinkiewiczGaussian_sine_kernel_identity]
    exact integral_const_mul _ _
  have hcancel : A n ^ k * |h n| ^ (2*k) = 1 := by
    rw [abs_of_pos (hh n), pow_mul, ← mul_pow]
    have ha : A n * (h n)^2 = 1 := by
      dsimp [A, h]
      field_simp
      <;> ring
    rw [ha, one_pow]
  have hApos : 0 ≤ A n ^ k := by dsimp [A]; positivity
  have hReal : (∫ x, marcinkiewiczGaussianSineApprox n x ^ (2*k) ∂μ) ≤ C := by
    calc
      _ = A n ^ k * ∫ x, marcinkiewiczGaussianPositiveKernel (h n) x ^ k ∂μ := hIA
      _ ≤ A n ^ k * |∫ x, marcinkiewiczGaussianPositiveKernel (h n) x ^ k ∂μ| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) hApos
      _ ≤ A n ^ k * (C*|h n|^(2*k)) := mul_le_mul_of_nonneg_left hDb' hApos
      _ = C := by calc
        _ = C*(A n ^ k * |h n|^(2*k)) := by ring
        _ = C := by rw [hcancel, mul_one]
  rw [← ofReal_integral_eq_lintegral_ofReal hIntA (Eventually.of_forall fun x ↦ by
    change 0 ≤ marcinkiewiczGaussianSineApprox n x ^ (2*k)
    rw [pow_mul]; positivity)]
  exact ENNReal.ofReal_le_ofReal hReal

end ProSto.Gaussian
