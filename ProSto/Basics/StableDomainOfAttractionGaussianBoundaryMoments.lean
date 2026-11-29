import ProSto.Basics.StableDomainOfAttractionGaussianBoundaryLaw
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Actual truncated moments for the shape-two primitive law. Third and
second truncated moments are derived, with no higher original moment
assumption. These feed the Gaussian-boundary counterexample proof. -/
open MeasureTheory ProbabilityTheory Real Set Filter
noncomputable section
namespace ProSto.Basics

def stableDomainCriticalParetoMoment (k : ℕ) (R : ℝ) : ℝ :=
  ∫ x : ℝ in Icc 1 R, x^k ∂paretoMeasure 1 2

theorem stableDomain_critical_density (x : ℝ) (hx : 1 ≤ x) :
    (paretoPDF 1 2 x).toReal = 2/(x^3) := by
  rw [paretoPDF,ENNReal.toReal_ofReal (paretoPDFReal_nonneg (by norm_num) (by norm_num) x),
    paretoPDFReal,ite_eq_left hx]
  norm_num [rpow_neg_natCast,zpow_neg,zpow_natCast,div_eq_mul_inv]

theorem stableDomain_critical_moment_integral (k : ℕ) (R : ℝ) :
    stableDomainCriticalParetoMoment k R = ∫ x : ℝ in Icc 1 R, 2*x^k/(x^3) := by
  have hf : Measurable (paretoPDF 1 (2 : ℝ)) :=
    ENNReal.measurable_ofReal.comp (measurable_paretoPDFReal 1 2)
  have hfinite : ∀ᵐ x ∂volume.restrict (Icc (1 : ℝ) R), paretoPDF 1 2 x < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [stableDomainCriticalParetoMoment,paretoMeasure,
    setIntegral_withDensity_eq_setIntegral_toReal_smul hf hfinite _ measurableSet_Icc]
  apply setIntegral_congr_fun measurableSet_Icc
  intro x hx
  change (paretoPDF 1 2 x).toReal • x^k = 2*x^k/(x^3)
  rw [stableDomain_critical_density x hx.1]
  simp only [smul_eq_mul]
  ring

theorem stableDomain_critical_second_moment (R : ℝ) (hR : 1 ≤ R) :
    stableDomainCriticalParetoMoment 2 R = 2*log R := by
  rw [stableDomain_critical_moment_integral]
  calc
    _ = ∫ x : ℝ in Icc 1 R, 2*x⁻¹ := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro x hx
      have hx0 : x ≠ 0 := by linarith [hx.1]
      field_simp
      <;> ring
    _ = 2*(∫ x : ℝ in (1 : ℝ)..R, x⁻¹) := by
      rw [integral_const_mul,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hR]
    _ = _ := by rw [integral_inv_of_pos (by norm_num) (by linarith)]; simp

theorem stableDomain_critical_third_moment (R : ℝ) (hR : 1 ≤ R) :
    stableDomainCriticalParetoMoment 3 R = 2*(R-1) := by
  rw [stableDomain_critical_moment_integral]
  calc
    _ = ∫ _x : ℝ in Icc 1 R, (2 : ℝ) := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro x hx
      have hx0 : x ≠ 0 := by linarith [hx.1]
      field_simp
    _ = _ := by
      rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hR,
        intervalIntegral.integral_const]
      simp only [smul_eq_mul]
      ring

end ProSto.Basics
