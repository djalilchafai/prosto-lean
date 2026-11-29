import Mathlib.MeasureTheory.Measure.IntegralCharFun
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic

/-! Direct Fourier averaging prerequisites for excluding every continuous
stable target, without any restriction on the original sums' centering/scales. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal
noncomputable section
namespace ProSto.Basics

lemma stableUniversality_fourier_average_zero (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hp : Tendsto (fun t : ℝ => ‖charFun μ t‖) atTop (𝓝 0))
    (hn : Tendsto (fun t : ℝ => ‖charFun μ t‖) atBot (𝓝 0)) :
    Tendsto (fun n : ℕ => ∫ t in Ioc (-1 : ℝ) 1, charFun μ (((n : ℝ)+1)*t)) atTop (𝓝 0) := by
  have hl : ∀ᵐ t ∂(volume.restrict (Ioc (-1 : ℝ) 1)),
      Tendsto (fun n : ℕ => charFun μ (((n : ℝ)+1)*t)) atTop (𝓝 (0 : ℂ)) := by
    filter_upwards [show ∀ᵐ t : ℝ ∂(volume.restrict (Ioc (-1 : ℝ) 1)), t≠0 from by
      exact ae_restrict_of_ae (volume.ae_ne 0)] with t ht
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hnat : Tendsto (fun n : ℕ => (n : ℝ)+1) atTop atTop :=
      tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
    rcases lt_or_gt_of_ne ht with ht | ht
    · exact hn.comp (hnat.atTop_mul_const_of_neg ht)
    · exact hp.comp (hnat.atTop_mul_const ht)
  have h := tendsto_integral_of_dominated_convergence (fun _ : ℝ => (1 : ℝ))
    (fun n => (stronglyMeasurable_charFun.comp_measurable
      (by fun_prop : Measurable (fun t : ℝ => ((n : ℝ)+1)*t))).aestronglyMeasurable)
    (integrable_const 1) (fun n => Eventually.of_forall (fun t => norm_charFun_le_one _)) hl
  simpa only [integral_zero, Function.comp_def] using h

lemma stableUniversality_fourier_sinc_average (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ) :
    (∫ t in Ioc (-1 : ℝ) 1, charFun μ (((n : ℝ)+1)*t)) =
      2 * (∫ x, Real.sinc (((n : ℝ)+1)*x) ∂μ : ℝ) := by
  rw [←intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ)≤1),
    intervalIntegral.integral_comp_mul_left _ (by positivity : (n : ℝ)+1≠0)]
  simp only [mul_neg,mul_one]
  rw [integral_charFun_Icc (by positivity)]
  simp only [Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_add,Complex.ofReal_natCast,
    Complex.ofReal_one]
  field_simp

end ProSto.Basics
