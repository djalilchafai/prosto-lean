import ProSto.Basics.StableDomainOfAttractionGaussianBoundaryIntegralSplit

/-! Quantitative characteristic remainder from the actual second and
third truncated moments and actual tail probability. No remainder or
Gaussian-domain contract is assumed. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
noncomputable section
namespace ProSto.Basics

theorem stableDomain_critical_cos_low_integral_bound (u R : ℝ) (hR : 1 ≤ R)
    (huR : |u| * R ≤ 1) :
    |∫ x in Icc 1 R, Real.cos (x*u)-1+(u^2/2)*x^2 ∂paretoMeasure 1 2| ≤
      (|u|^3*Real.exp 1)*stableDomainCriticalParetoMoment 3 R := by
  have hF : IntegrableOn (fun x : ℝ => Real.cos (x*u)-1+(u^2/2)*x^2) (Icc 1 R)
      (paretoMeasure 1 2) := (by fun_prop : Continuous _).integrableOn_Icc
  have hP : IntegrableOn (fun x : ℝ => (|u|^3*Real.exp 1)*x^3) (Icc 1 R)
      (paretoMeasure 1 2) := (by fun_prop : Continuous _).integrableOn_Icc
  have hbound : ∀ᵐ x ∂(paretoMeasure 1 2).restrict (Icc 1 R),
      ‖Real.cos (x*u)-1+(u^2/2)*x^2‖ ≤ (|u|^3*Real.exp 1)*x^3 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    simpa only [Real.norm_eq_abs] using stableDomain_critical_cos_low_pointwise u R x hx huR
  have hh := (norm_integral_le_integral_norm (fun x : ℝ => Real.cos (x*u)-1+(u^2/2)*x^2)).trans
    (integral_mono_ae hF.norm hP hbound)
  rw [integral_const_mul] at hh
  exact hh

theorem stableDomain_critical_cos_high_integral_bound (u R : ℝ) (hR : 1 ≤ R) :
    |∫ x in Ioi R, Real.cos (x*u)-1 ∂paretoMeasure 1 2| ≤ 2/(R^2) := by
  have hh := norm_integral_le_of_norm_le_const (μ := (paretoMeasure 1 2).restrict (Ioi R))
    (f := fun x : ℝ => Real.cos (x*u)-1) (C := (2 : ℝ))
    (Filter.Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using
      stableDomain_critical_cos_high_pointwise u x)
  have hm : ((paretoMeasure 1 2).restrict (Ioi R)).real univ = (paretoMeasure 1 2).real (Ioi R) := by
    simp only [measureReal_def,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter]
  rw [hm,stableDomain_critical_tail_probability R hR] at hh
  simpa only [Real.norm_eq_abs,mul_one_div] using hh

theorem stableDomain_critical_cos_remainder (u R : ℝ) (hR : 1 ≤ R)
    (huR : |u| * R ≤ 1) :
    |(∫ x : ℝ, Real.cos (x*u) ∂paretoMeasure 1 2)-1+u^2*Real.log R| ≤
      (|u|^3*Real.exp 1)*(2*(R-1))+2/(R^2) := by
  have hcos := stableDomain_critical_cos_integrable u
  have hF : Integrable (fun x : ℝ => Real.cos (x*u)-1) (paretoMeasure 1 2) :=
    hcos.sub (integrable_const 1)
  have hQ : IntegrableOn (fun x : ℝ => (u^2/2)*x^2) (Icc 1 R) (paretoMeasure 1 2) :=
    (by fun_prop : Continuous _).integrableOn_Icc
  have hwhole : (∫ x : ℝ, Real.cos (x*u)-1 ∂paretoMeasure 1 2) =
      (∫ x : ℝ, Real.cos (x*u) ∂paretoMeasure 1 2)-1 := by
    rw [integral_sub hcos (integrable_const 1)]
    simp
  have hsplit := stableDomain_critical_split_integral _ hF R
  rw [hwhole] at hsplit
  have hG : (∫ x in Icc 1 R, Real.cos (x*u)-1+(u^2/2)*x^2 ∂paretoMeasure 1 2) =
      (∫ x in Icc 1 R, Real.cos (x*u)-1 ∂paretoMeasure 1 2)+
        (u^2/2)*stableDomainCriticalParetoMoment 2 R := by
    rw [integral_add hF.integrableOn hQ,integral_const_mul]
    rfl
  have he : (∫ x : ℝ, Real.cos (x*u) ∂paretoMeasure 1 2)-1+u^2*Real.log R =
      (∫ x in Icc 1 R, Real.cos (x*u)-1+(u^2/2)*x^2 ∂paretoMeasure 1 2)+
        (∫ x in Ioi R, Real.cos (x*u)-1 ∂paretoMeasure 1 2) := by
    rw [stableDomain_critical_second_moment R hR] at hG
    linarith
  rw [he]
  apply (abs_add_le _ _).trans
  have hL := stableDomain_critical_cos_low_integral_bound u R hR huR
  have hH := stableDomain_critical_cos_high_integral_bound u R hR
  rw [stableDomain_critical_third_moment R hR] at hL
  exact add_le_add hL hH

end ProSto.Basics
