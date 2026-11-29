import ProSto.Basics.StableDomainOfAttractionWeakFromCdf
import Mathlib.Probability.Distributions.Exponential

/-! Actual exponential clock laws depend weakly continuously on a
positive rate. The CDF formula proves this directly; no clock convergence
is supplied as a hypothesis. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
noncomputable section
namespace ProSto.Basics

def stableLevyExponentialProbability (r : ℝ) (hr : 0 < r) : ProbabilityMeasure ℝ :=
  ⟨expMeasure r,isProbabilityMeasure_expMeasure hr⟩

theorem stableLevy_exponential_rate_weak_limit (r : ℕ → ℝ) (hr : ∀ n,0 < r n)
    (s : ℝ) (hs : 0 < s) (h : Tendsto r atTop (𝓝 s)) :
    Tendsto (fun n => stableLevyExponentialProbability (r n) (hr n)) atTop
      (𝓝 (stableLevyExponentialProbability s hs)) := by
  apply stableDomain_probability_weak_of_cdf_real
  intro x
  have he (n : ℕ) : (expMeasure (r n)).real (Iic x) =
      if 0 ≤ x then 1-Real.exp (-(r n*x)) else 0 := by
    haveI := isProbabilityMeasure_expMeasure (hr n)
    rw [← cdf_eq_real,cdf_expMeasure_eq (hr n)]
  have he' : (expMeasure s).real (Iic x) = if 0 ≤ x then 1-Real.exp (-(s*x)) else 0 := by
    haveI := isProbabilityMeasure_expMeasure hs
    rw [← cdf_eq_real,cdf_expMeasure_eq hs]
  change Tendsto (fun n => (expMeasure (r n)).real (Iic x)) atTop (𝓝 ((expMeasure s).real (Iic x)))
  simp_rw [he,he']
  split_ifs
  · exact tendsto_const_nhds.sub ((h.mul_const x).neg.rexp)
  · exact tendsto_const_nhds

end ProSto.Basics
