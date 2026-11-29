import ProSto.Basics.StableDomainOfAttractionActualTails
import Mathlib.Probability.Distributions.Pareto

/-! Primitive actual Pareto-law tails, to supply nonvacuous tail-domain
models. No stable input law or target convergence is assumed. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology ENNReal
noncomputable section
namespace ProSto.Basics

theorem stableDomain_pareto_positive_tail (α : ℝ) (hα : 0 < α) (x : ℝ) (hx : 1 ≤ x) :
    stableDomainPositiveTail (paretoMeasure 1 α) x = x^(-α) := by
  have hpdf : 0 ≤ᵐ[volume.restrict (Ioi x)] paretoPDFReal 1 α :=
    Eventually.of_forall fun y => paretoPDFReal_nonneg (by norm_num) hα.le y
  have hm : AEStronglyMeasurable (paretoPDFReal 1 α) (volume.restrict (Ioi x)) := by fun_prop
  unfold stableDomainPositiveTail
  rw [measureReal_def,paretoMeasure,withDensity_apply _ measurableSet_Ioi]
  change (∫⁻ y in Ioi x, ENNReal.ofReal (paretoPDFReal 1 α y)).toReal = _
  rw [← integral_eq_lintegral_of_nonneg_ae hpdf hm]
  calc
    _ = ∫ y in Ioi x, α*y^(-(α+1)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro y hy
      change x < y at hy
      simp only [paretoPDFReal,ite_eq_left (show (1 : ℝ) ≤ y by linarith),one_rpow,mul_one]
    _ = α*(∫ y in Ioi x, y^(-(α+1))) := integral_const_mul _ _
    _ = x^(-α) := by
      rw [integral_Ioi_rpow_of_lt (show -(α+1) < -1 by linarith) (show 0 < x by linarith)]
      rw [show -(α+1)+1 = -α by ring]
      field_simp

theorem stableDomain_pareto_negative_tail (α : ℝ) (x : ℝ) (hx : 0 ≤ x) :
    stableDomainNegativeTail (paretoMeasure 1 α) x = 0 := by
  unfold stableDomainNegativeTail
  rw [measureReal_def,paretoMeasure,withDensity_apply _ measurableSet_Iio]
  have hz : ∫⁻ y in Iio (-x), paretoPDF 1 α y = 0 := by
    apply setLIntegral_eq_zero measurableSet_Iio
    intro y hy
    change y < -x at hy
    exact paretoPDF_of_lt (by linarith)
  rw [hz,ENNReal.toReal_zero]

theorem stableDomain_pareto_absolute_tail (α : ℝ) (hα : 0 < α) (x : ℝ) (hx : 1 ≤ x) :
    stableDomainAbsoluteTail (paretoMeasure 1 α) x = x^(-α) := by
  letI : IsProbabilityMeasure (paretoMeasure 1 α) := isProbabilityMeasure_paretoMeasure (by norm_num) hα
  rw [stableDomain_absolute_tail_split _ x (by linarith),stableDomain_pareto_positive_tail α hα x hx,
    stableDomain_pareto_negative_tail α x (by linarith),add_zero]

end ProSto.Basics
