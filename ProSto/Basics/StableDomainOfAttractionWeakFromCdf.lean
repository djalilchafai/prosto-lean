import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-! Scalar weak-convergence assembly from actual interval/CDF masses.
These auxiliary hypotheses are to be derived from original tails in the
stable-domain construction, not final source assumptions. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
noncomputable section
namespace ProSto.Basics

theorem stableDomain_probability_weak_of_interval_masses
    (μ : ℕ → ProbabilityMeasure ℝ) (ν : ProbabilityMeasure ℝ)
    (h : ∀ l u : ℝ, l < u →
      Tendsto (fun n => (μ n : Measure ℝ) (Ioc l u)) atTop (𝓝 ((ν : Measure ℝ) (Ioc l u)))) :
    Tendsto μ atTop (𝓝 ν) := by
  apply (isPiSystem_Ioc (id : ℝ → ℝ) (id : ℝ → ℝ)).tendsto_probabilityMeasure_of_tendsto_of_mem
  · rintro s ⟨l,u,_,rfl⟩
    exact measurableSet_Ioc
  · intro U hU x hx
    obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hU x hx
    refine ⟨Ioc (x-ε/2) (x+ε/2),⟨x-ε/2,x+ε/2,by dsimp; linarith,rfl⟩,?_,?_⟩
    · exact Ioc_mem_nhds (by linarith) (by linarith)
    · intro y hy
      apply hball
      rw [Metric.mem_ball,Real.dist_eq]
      apply abs_lt.mpr
      constructor <;> linarith [hy.1,hy.2]
  · rintro s ⟨l,u,hlu,rfl⟩
    simpa only [id_eq,← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
      ENNReal.tendsto_coe] using h l u hlu

theorem stableDomain_probability_weak_of_cdf_real
    (μ : ℕ → ProbabilityMeasure ℝ) (ν : ProbabilityMeasure ℝ)
    (h : ∀ x : ℝ, Tendsto (fun n => (μ n : Measure ℝ).real (Iic x)) atTop
      (𝓝 ((ν : Measure ℝ).real (Iic x)))) : Tendsto μ atTop (𝓝 ν) := by
  apply stableDomain_probability_weak_of_interval_masses μ ν
  intro l u hlu
  have he (Q : ProbabilityMeasure ℝ) : (Q : Measure ℝ).real (Ioc l u) =
      (Q : Measure ℝ).real (Iic u)-(Q : Measure ℝ).real (Iic l) := by
    rw [← Iic_sdiff_Iic,measureReal_sdiff (Iic_subset_Iic.mpr hlu.le) measurableSet_Iic]
  have hh := (h u).sub (h l)
  have hreal : Tendsto (fun n => (μ n : Measure ℝ).real (Ioc l u)) atTop
      (𝓝 ((ν : Measure ℝ).real (Ioc l u))) := by simpa only [he] using hh
  have hENN := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
  simpa only [Function.comp_def,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] using hENN

end ProSto.Basics
