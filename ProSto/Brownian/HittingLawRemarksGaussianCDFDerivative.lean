import ProSto.Brownian.LevyGaussianTailCDF

/-! Derived standard-normal CDF derivative needed for the actual hitting
survival asymptotic; no CDF or tail derivative premise is introduced. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
set_option autoImplicit false
namespace ProSto.Brownian

theorem hittingGaussian_cdf_eq_integral (t : ℝ) :
    cdf (gaussianReal 0 1) t = ∫ x in Iic t, gaussianPDFReal 0 1 x := by
  rw [cdf_eq_real,measureReal_def,gaussianReal_apply_eq_integral 0 (by norm_num)]
  exact ENNReal.toReal_ofReal (integral_nonneg fun x => gaussianPDFReal_nonneg 0 1 x)

theorem hittingGaussian_cdf_interval (t : ℝ) :
    cdf (gaussianReal 0 1) t = (1/2 : ℝ) + ∫ x in (0:ℝ)..t, gaussianPDFReal 0 1 x := by
  have hh := intervalIntegral.integral_Iic_sub_Iic
    ((integrable_gaussianPDFReal 0 1).integrableOn (s := Iic (0:ℝ)))
    ((integrable_gaussianPDFReal 0 1).integrableOn (s := Iic t))
  rw [← hittingGaussian_cdf_eq_integral,← hittingGaussian_cdf_eq_integral,levyGaussian_cdf_zero] at hh
  linarith

theorem hittingGaussian_cdf_hasDerivAt_zero :
    HasDerivAt (cdf (gaussianReal 0 1)) (gaussianPDFReal 0 1 0) 0 := by
  have hc : Continuous (gaussianPDFReal 0 1) := by unfold gaussianPDFReal;fun_prop
  have hh := intervalIntegral.integral_hasDerivAt_right
    (show IntervalIntegrable (gaussianPDFReal 0 1) volume (0:ℝ) 0 from by simp)
    (stronglyMeasurable_gaussianPDFReal 0 1).stronglyMeasurableAtFilter hc.continuousAt
  convert hh.const_add (1/2 : ℝ) using 1
  funext t
  exact hittingGaussian_cdf_interval t

theorem hittingGaussian_cdf_hasDerivAt (t : ℝ) :
    HasDerivAt (cdf (gaussianReal 0 1)) (gaussianPDFReal 0 1 t) t := by
  have hc : Continuous (gaussianPDFReal 0 1) := by unfold gaussianPDFReal;fun_prop
  have hh := intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable (0:ℝ) t)
    (stronglyMeasurable_gaussianPDFReal 0 1).stronglyMeasurableAtFilter hc.continuousAt
  convert hh.const_add (1/2 : ℝ) using 1
  funext s
  exact hittingGaussian_cdf_interval s

theorem hittingGaussian_cdf_strictMono : StrictMono (cdf (gaussianReal 0 1)) := by
  apply strictMono_of_deriv_pos
  intro t
  rw [(hittingGaussian_cdf_hasDerivAt t).deriv]
  exact gaussianPDFReal_pos 0 1 t (by norm_num)

end ProSto.Brownian
