import ProSto.Basics.StableDomainOfAttractionParetoSecondMoment
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Actual finite first moment of the primitive Pareto law when `α>1`.
This will in particular supply genuine centering for the critical
shape-two infinite-variance source counterexample. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology ENNReal
noncomputable section
namespace ProSto.Basics

theorem stableDomain_pareto_weighted_identity (α : ℝ) (hα : 0 < α) (x : ℝ) :
    x*(paretoPDF 1 α x).toReal = (Ici (1 : ℝ)).indicator (fun x => α*x^(-α)) x := by
  classical
  by_cases hx : 1 ≤ x
  · rw [Set.indicator_of_mem (show x ∈ Ici (1 : ℝ) from hx),paretoPDF,ENNReal.toReal_ofReal
      (paretoPDFReal_nonneg (by norm_num) hα.le x),paretoPDFReal,ite_eq_left hx,one_rpow,mul_one]
    have hx0 : 0 < x := by linarith
    rw [show x*(α*x^(-(α+1))) = α*(x^((1 : ℕ) : ℝ)*x^(-(α+1))) by simp; ring,
      ← rpow_add hx0]
    congr 1
    ring
  · rw [Set.indicator_of_notMem (show x ∉ Ici (1 : ℝ) from hx),paretoPDF,paretoPDFReal,ite_eq_right hx,ENNReal.ofReal_zero,
      ENNReal.toReal_zero,mul_zero]

theorem stableDomain_pareto_integrable_id (α : ℝ) (hα : 1 < α) :
    Integrable (id : ℝ → ℝ) (paretoMeasure 1 α) := by
  have hα0 : 0 < α := by linarith
  have hf : Measurable (paretoPDF 1 α) := ENNReal.measurable_ofReal.comp (measurable_paretoPDFReal 1 α)
  have hfinite : ∀ᵐ x ∂volume, paretoPDF 1 α x < ⊤ := Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [paretoMeasure,integrable_withDensity_iff hf hfinite]
  have hi : IntegrableOn (fun x : ℝ => α*x^(-α)) (Ioi 1) volume :=
    (integrableOn_Ioi_rpow_of_lt (show -α < -1 by linarith) (by norm_num : (0 : ℝ)<1)).const_mul _
  have hici : IntegrableOn (fun x : ℝ => α*x^(-α)) (Ici 1) volume := hi.congr_set_ae Ioi_ae_eq_Ici.symm
  have hh := (integrable_indicator_iff measurableSet_Ici).mpr hici
  convert hh using 1
  funext x
  exact stableDomain_pareto_weighted_identity α hα0 x

theorem stableDomain_pareto_integral_id (α : ℝ) (hα : 1 < α) :
    (∫ x : ℝ, x ∂paretoMeasure 1 α) = α/(α-1) := by
  have hα0 : 0 < α := by linarith
  have hf : Measurable (paretoPDF 1 α) := ENNReal.measurable_ofReal.comp (measurable_paretoPDFReal 1 α)
  have hfinite : ∀ᵐ x ∂volume, paretoPDF 1 α x < ⊤ := Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [paretoMeasure,integral_withDensity_eq_integral_toReal_smul hf hfinite]
  have he (x : ℝ) : (paretoPDF 1 α x).toReal • x =
      (Ici (1 : ℝ)).indicator (fun x => α*x^(-α)) x := by
    simpa only [smul_eq_mul,mul_comm] using stableDomain_pareto_weighted_identity α hα0 x
  simp_rw [he]
  rw [integral_indicator measurableSet_Ici,integral_Ici_eq_integral_Ioi,integral_const_mul,
    integral_Ioi_rpow_of_lt (show -α < -1 by linarith) (by norm_num : (0 : ℝ)<1)]
  simp only [one_rpow]
  rw [show -α+1 = -(α-1) by ring]
  simp only [neg_div_neg_eq]
  ring

end ProSto.Basics
