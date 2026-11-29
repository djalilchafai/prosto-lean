import ProSto.Basics.StableDomainOfAttractionSmallJumpSecondMoment
import ProSto.Basics.StableDomainOfAttractionRescaledJumpMeasures

/-! Exact transport of actual truncated squares under rescaling the
original law. Zero sample size is included. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology ENNReal
noncomputable section
namespace ProSto.Basics

theorem stableDomainTruncate_div (R A x : ℝ) (hA : 0 < A) :
    stableDomainTruncate R (x/A) = stableDomainTruncate (R*A) x/A := by
  have he : |x/A| ≤ R ↔ |x| ≤ R*A := by
    rw [abs_div,abs_of_pos hA]
    exact div_le_iff₀ hA
  unfold stableDomainTruncate
  by_cases hx : |x| ≤ R*A
  · rw [ite_eq_left hx,ite_eq_left (he.mpr hx)]
  · rw [ite_eq_right hx,ite_eq_right (not_congr he |>.mpr hx),zero_div]

theorem stableDomainTruncateSquare_integrable_finite (ν : Measure ℝ) [IsFiniteMeasure ν]
    (R : ℝ) (hR : 0 ≤ R) : Integrable (fun x => (stableDomainTruncate R x)^2) ν := by
  apply (integrable_const (R^2)).mono'
    ((stableDomainTruncate_measurable R).pow_const 2).aestronglyMeasurable
  filter_upwards [] with x
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  have hb := stableDomainTruncate_bound R hR x
  nlinarith [sq_abs (stableDomainTruncate R x),abs_nonneg (stableDomainTruncate R x)]

theorem stableDomain_scaled_second_moment (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (a : ℕ → ℝ) (n : ℕ) (hn : 0 < a n) (ε : ℝ) :
    stableDomainTruncatedSecondMoment (stableDomainScaledJumpMeasure μ a n) ε =
      stableDomainScaledSmallSecondMoment μ a ε n := by
  have hscalar : n • μ.map (fun x => x/a n) = (n : ℝ≥0∞) • μ.map (fun x => x/a n) := by
    ext s hs
    simp only [Measure.smul_apply,nsmul_eq_mul,smul_eq_mul]
  rw [stableDomainTruncatedSecondMoment,stableDomainScaledJumpMeasure,hscalar,
    integral_smul_measure,ENNReal.toReal_natCast,smul_eq_mul,
    integral_map (f := fun x : ℝ => (stableDomainTruncate ε x)^2)
      (φ := fun x : ℝ => x/a n) (by fun_prop : Measurable (fun x : ℝ => x/a n)).aemeasurable
      ((stableDomainTruncate_measurable ε).pow_const 2).aestronglyMeasurable]
  simp_rw [stableDomainTruncate_div ε (a n) _ hn,div_pow]
  rw [integral_div]
  unfold stableDomainScaledSmallSecondMoment stableDomainTruncatedSecondMoment
  ring

end ProSto.Basics
