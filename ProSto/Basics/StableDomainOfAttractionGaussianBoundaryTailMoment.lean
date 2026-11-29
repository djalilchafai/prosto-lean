import ProSto.Basics.StableDomainOfAttractionGaussianBoundaryMoments

/-! Actual support and tail first moment needed to control the
characteristic remainder of the infinite-variance boundary model. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology ENNReal
noncomputable section
namespace ProSto.Basics

theorem stableDomain_pareto_ae_one_le (α : ℝ) :
    ∀ᵐ x : ℝ ∂paretoMeasure 1 α, 1 ≤ x := by
  rw [ae_iff]
  simp only [not_le]
  change paretoMeasure 1 α (Iio 1) = 0
  rw [paretoMeasure,withDensity_apply _ measurableSet_Iio]
  apply setLIntegral_eq_zero measurableSet_Iio
  intro x hx
  change x < 1 at hx
  exact paretoPDF_of_lt hx

theorem stableDomain_critical_tail_first_moment (R : ℝ) (hR : 1 ≤ R) :
    (∫ x : ℝ in Ioi R, x ∂paretoMeasure 1 2) = 2/R := by
  have hf : Measurable (paretoPDF 1 (2 : ℝ)) :=
    ENNReal.measurable_ofReal.comp (measurable_paretoPDFReal 1 2)
  have hfinite : ∀ᵐ x ∂volume.restrict (Ioi R), paretoPDF 1 2 x < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [paretoMeasure,setIntegral_withDensity_eq_setIntegral_toReal_smul hf hfinite _ measurableSet_Ioi]
  calc
    _ = ∫ x : ℝ in Ioi R, 2*x^(-2 : ℝ) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      change R < x at hx
      change (paretoPDF 1 2 x).toReal • x = 2*x^(-2 : ℝ)
      rw [stableDomain_critical_density x (by linarith)]
      have hx0 : x ≠ 0 := by linarith
      simp only [smul_eq_mul]
      norm_num [rpow_neg_natCast,zpow_neg,zpow_natCast]
      field_simp
      <;> ring
    _ = _ := by
      rw [integral_const_mul,integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1)
        (show 0 < R by linarith)]
      norm_num [rpow_neg_one]
      ring

theorem stableDomain_critical_tail_probability (R : ℝ) (hR : 1 ≤ R) :
    (paretoMeasure 1 2).real (Ioi R) = 1/(R^2) := by
  have h := stableDomain_pareto_positive_tail 2 (by norm_num) R hR
  change (paretoMeasure 1 2).real (Ioi R) = R^(-2 : ℝ) at h
  rw [h]
  norm_num [rpow_neg_natCast,zpow_neg,zpow_natCast,one_div]

end ProSto.Basics
