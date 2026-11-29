import ProSto.Basics.StableDomainOfAttractionGaussianBoundaryCharacteristic

/-! Actual integrability and support-based integral decompositions for
the Gaussian-boundary characteristic estimate. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
noncomputable section
namespace ProSto.Basics

instance stableDomainCriticalPareto_probability : IsProbabilityMeasure (paretoMeasure 1 (2 : ℝ)) :=
  isProbabilityMeasure_paretoMeasure (by norm_num) (by norm_num)

theorem stableDomain_critical_cos_integrable (u : ℝ) :
    Integrable (fun x : ℝ => Real.cos (x*u)) (paretoMeasure 1 2) := by
  apply (integrable_const (1 : ℝ)).mono (by fun_prop)
  filter_upwards [] with x
  simpa only [Real.norm_eq_abs,abs_one] using Real.abs_cos_le_one (x*u)

theorem stableDomain_critical_split_integral (f : ℝ → ℝ)
    (hf : Integrable f (paretoMeasure 1 2)) (R : ℝ) :
    (∫ x, f x ∂paretoMeasure 1 2) =
      (∫ x in Icc 1 R, f x ∂paretoMeasure 1 2)+(∫ x in Ioi R, f x ∂paretoMeasure 1 2) := by
  have hs : Iic R =ᵐ[paretoMeasure 1 2] Icc (1 : ℝ) R := by
    filter_upwards [stableDomain_pareto_ae_one_le 2] with x hx
    apply propext
    simp only [mem_Iic,mem_Icc]
    exact ⟨fun h => ⟨hx,h⟩,fun h => h.2⟩
  have he := integral_add_compl (μ := paretoMeasure 1 (2 : ℝ)) (s := Iic R) measurableSet_Iic hf
  rw [compl_Iic] at he
  have hm := Measure.restrict_congr_set hs
  change (∫ x, f x ∂(paretoMeasure 1 2).restrict (Iic R))+
    (∫ x in Ioi R, f x ∂paretoMeasure 1 2) = _ at he
  rw [hm] at he
  exact he.symm

theorem stableDomain_critical_cos_low_pointwise (u R x : ℝ)
    (hx : x ∈ Icc (1 : ℝ) R) (huR : |u| * R ≤ 1) :
    |Real.cos (x*u)-1+(u^2/2)*x^2| ≤ (|u|^3*Real.exp 1)*x^3 := by
  have hx0 : 0 < x := by linarith [hx.1]
  have hxu : |x*u| ≤ 1 := by
    rw [abs_mul,abs_of_pos hx0,mul_comm x |u|]
    exact (mul_le_mul_of_nonneg_left hx.2 (abs_nonneg u)).trans huR
  have h := stableDomain_cos_quadratic_remainder (x*u)
  have he : Real.cos (x*u)-1+(u^2/2)*x^2 = Real.cos (x*u)-(1-(x*u)^2/2) := by ring
  rw [he]
  apply h.trans
  calc
    _ ≤ |x*u|^3*Real.exp 1 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hxu) (by positivity)
    _ = _ := by rw [abs_mul,abs_of_pos hx0,mul_pow]; ring

theorem stableDomain_critical_cos_high_pointwise (u x : ℝ) : |Real.cos (x*u)-1| ≤ 2 := by
  have hh := abs_sub (Real.cos (x*u)) 1
  have hc := Real.abs_cos_le_one (x*u)
  norm_num only [abs_one] at hh
  linarith

end ProSto.Basics
