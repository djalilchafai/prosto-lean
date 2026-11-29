import ProSto.Brownian.HittingLawRemarksGaussianCDFDerivative
import ProSto.Brownian.LevyCorrectedCDF

/-! The actual inverse-square survival has exponent minus one-half. The
normal-CDF derivative is proved from its density in the preceding stage. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
set_option autoImplicit false
namespace ProSto.Brownian

def hittingLawSurvival (a t : ℝ) : ℝ := (levyGaussianInverseLaw a).real (Ioi t)

theorem hittingLawSurvival_positive_formula (a t : ℝ) (ha : a≠0) (ht : 0<t) :
    hittingLawSurvival a t=2*(cdf (gaussianReal 0 1) (|a|/Real.sqrt t)-(1/2 : ℝ)) := by
  have hh := measureReal_add_measureReal_compl (μ := levyGaussianInverseLaw a) measurableSet_Iic (s := Iic t)
  simp only [compl_Iic,probReal_univ,← cdf_eq_real] at hh
  rw [levyGaussianInverseLaw_cdf_positive a t ha ht] at hh
  unfold hittingLawSurvival
  linarith

theorem hittingLawSurvival_tail (a : ℝ) (ha : a≠0) :
    Tendsto (fun t : ℝ => hittingLawSurvival a t*Real.sqrt t) atTop
      (𝓝 (2 * |a| *gaussianPDFReal 0 1 0)) := by
  have hr0 : Tendsto (fun t : ℝ => |a|/Real.sqrt t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
  have hr : Tendsto (fun t : ℝ => |a|/Real.sqrt t) atTop (𝓝[>] (0:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hr0,?_⟩
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    exact div_pos (abs_pos.mpr ha) (Real.sqrt_pos.mpr ht)
  have hq := hittingGaussian_cdf_hasDerivAt_zero.tendsto_slope_zero_right.comp hr
  have hh : Tendsto (fun t : ℝ => (2 * |a|)*
      ((|a|/Real.sqrt t)⁻¹*(cdf (gaussianReal 0 1) (|a|/Real.sqrt t)-(1/2 : ℝ))))
      atTop (𝓝 (2 * |a| *gaussianPDFReal 0 1 0)) := by
    simpa only [Function.comp_apply,zero_add,smul_eq_mul,levyGaussian_cdf_zero] using
      (tendsto_const_nhds.mul hq : Tendsto
        (fun t : ℝ => (2 * |a|)*((|a|/Real.sqrt t)⁻¹ •
          (cdf (gaussianReal 0 1) (0+|a|/Real.sqrt t)-cdf (gaussianReal 0 1) 0)))
        atTop (𝓝 ((2 * |a|)*gaussianPDFReal 0 1 0)))
  apply Filter.Tendsto.congr' (f₁ := fun t : ℝ => (2 * |a|)*
    ((|a|/Real.sqrt t)⁻¹*(cdf (gaussianReal 0 1) (|a|/Real.sqrt t)-(1/2 : ℝ)))) _ hh
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  rw [hittingLawSurvival_positive_formula a t ha ht]
  have habs : |a|≠0 := abs_ne_zero.mpr ha
  field_simp

end ProSto.Brownian
