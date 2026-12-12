import ProSto.Gaussian.SourceGaussianARExamMarginals
import ProSto.Gaussian.SourceGaussianARLimitComponents
import ProSto.Gaussian.GvecProbabilityVarianceBound
import Mathlib.MeasureTheory.Measure.LevyConvergence

/-! Weak limits of the original scalar AR laws, including both unit boundaries. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal NNReal
noncomputable section
namespace ProSto.Gaussian

theorem gaussian_ar_exam_variance_regimes (θ : ℝ) :
    (∀ n, 0 ≤ gaussianARExamVariance θ n) ∧
    (|θ| ≠ 1 → ∀ n, gaussianARExamVariance θ n =
      (1-|θ|^(2*(n+1))) / (1-|θ|^2)) ∧
    (|θ| = 1 → ∀ n, gaussianARExamVariance θ n = (n:ℝ)+1) ∧
    (|θ| < 1 → Tendsto (gaussianARExamVariance θ) atTop (𝓝 (1/(1-θ^2)))) ∧
    (1 ≤ |θ| → Tendsto (gaussianARExamVariance θ) atTop atTop) := by
  have ha (n : ℕ) : gaussianARExamVariance θ n = ∑ j ∈ Finset.range (n+1), (θ^2)^j := by
    simp [gaussianARExamVariance,pow_mul]
  have hb (h : |θ|=1) (n : ℕ) : gaussianARExamVariance θ n = (n:ℝ)+1 := by
    rw [ha,← sq_abs θ,h]
    simp
  refine ⟨fun n => by rw [ha]; positivity,?_,hb,?_,?_⟩
  · intro h n
    have hne : θ^2 ≠ 1 := by
      rw [←sq_abs θ]
      intro he
      exact h (by nlinarith [abs_nonneg θ])
    rw [ha,geom_sum_eq hne, pow_mul, sq_abs]
    rw [← neg_sub (θ^2) 1,← neg_sub ((θ^2)^(n+1)) 1,neg_div_neg_eq]
  · intro h
    exact (sourceGaussianARVarianceSum_subcritical_tendsto θ h).comp (tendsto_add_atTop_nat 1)
  · intro h
    rcases h.eq_or_lt with he | hgt
    · change Tendsto (fun n => gaussianARExamVariance θ n) atTop atTop
      simpa only [hb he.symm] using
        (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (1:ℝ)))
    · exact (sourceGaussianARVarianceSum_supercritical_tendsto θ hgt).comp (tendsto_add_atTop_nat 1)

/-- At a unit boundary the unqualified printed geometric quotient is
undefined classically; its totalized Lean value at θ=1,n=0 is zero. -/
theorem gaussian_ar_exam_boundary_quotient_counterexample :
    gaussianARExamVariance 1 0 = 1 ∧
      (1 - |(1:ℝ)|^(2*(0+1):ℕ)) / (1-|(1:ℝ)|^2) = 0 := by
  norm_num [gaussianARExamVariance]

private theorem centered_char (v t : ℝ) (hv : 0 ≤ v) :
    charFun (gaussianReal 0 v.toNNReal) t = (Real.exp (-v*(t^2/2)) : ℂ) := by
  rw [charFun_gaussianReal,Complex.ofReal_exp]
  congr 1
  push_cast
  rw [Real.coe_toNNReal _ hv]
  ring

/-- On the original space, the marginal laws converge weakly to the stated
Gaussian when |θ|<1. Outside that range their characteristic functions
tend to the indicator of zero, and no probability law is a weak limit. -/
theorem gaussian_ar_exam_weak_law_classification {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (θ : ℝ) (ε : ℕ → Ω → ℝ)
    (hm : ∀ k, Measurable (ε k)) (hi : iIndepFun ε P) (hl : ∀ k, HasLaw (ε k) (gaussianReal 0 1) P) :
    let X := gaussianARFromInnovations θ ε
    let μ : ℕ → ProbabilityMeasure ℝ := fun n => (⟨P.map (X n), by
      rw [(gaussian_ar_exam_scalar_marginal P θ ε hm hi hl n).2.2.2.map_eq]; infer_instance⟩ : ProbabilityMeasure ℝ)
    (|θ|<1 → Tendsto μ atTop (𝓝 (gaussianReal 0 (1/(1-θ^2):ℝ).toNNReal).toProbabilityMeasure)) ∧
    (1≤|θ| → ∀ t : ℝ, Tendsto (fun n => charFun (P.map (X n)) t) atTop
      (𝓝 (if t=0 then (1:ℂ) else 0))) ∧
    ((∃ ν : ProbabilityMeasure ℝ, Tendsto μ atTop (𝓝 ν)) ↔ |θ|<1) := by
  intro X μ
  obtain ⟨hpos,_,_,hsmall,hlarge⟩ := gaussian_ar_exam_variance_regimes θ
  have he (n : ℕ) : (↑(μ n) : Measure ℝ) = P.map (X n) := rfl
  have hφ (n : ℕ) (t : ℝ) : charFun (P.map (X n)) t =
      (Real.exp (-gaussianARExamVariance θ n * (t^2/2)) : ℂ) := by
    rw [(gaussian_ar_exam_scalar_marginal P θ ε hm hi hl n).2.2.2.map_eq,centered_char _ _ (hpos _)]
  have hsub (h : |θ|<1) : Tendsto μ atTop
      (𝓝 (gaussianReal 0 (1/(1-θ^2):ℝ).toNNReal).toProbabilityMeasure) := by
    apply ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr
    intro t
    simp only [he,Measure.coe_toProbabilityMeasure,hφ]
    rw [centered_char _ _ (one_div_nonneg.mpr (sub_nonneg.mpr ((sq_lt_one_iff_abs_lt_one θ).mpr h).le))]
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp
      (((hsmall h).neg.mul_const (t^2/2)).rexp)
  have hsup (h : 1≤|θ|) (t : ℝ) : Tendsto (fun n => charFun (P.map (X n)) t) atTop
      (𝓝 (if t=0 then (1:ℂ) else 0)) := by
    by_cases ht : t=0
    · subst t
      simpa [hφ] using tendsto_const_nhds (x := (1:ℂ))
    · simp only [hφ, ite_eq_right ht]
      have hv := (hlarge h).atTop_mul_const (by positivity : 0<t^2/2)
      have hh := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hv)
      simpa only [Function.comp_def,neg_mul,Complex.ofReal_zero] using
        Complex.continuous_ofReal.continuousAt.tendsto.comp hh
  refine ⟨hsub,hsup,⟨?_,fun h => ⟨_,hsub h⟩⟩⟩
  rintro ⟨ν,hν⟩
  by_contra! h
  obtain ⟨t,ht,hpos⟩ := gvecProbability_nonzero_frequency (ν : Measure ℝ)
  have hc := ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp hν t
  simp only [he] at hc
  have heq := tendsto_nhds_unique hc (hsup h t)
  rw [ite_eq_right ht] at heq
  simp [heq] at hpos

end ProSto.Gaussian
