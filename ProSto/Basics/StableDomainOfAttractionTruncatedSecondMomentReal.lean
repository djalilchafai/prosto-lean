import ProSto.Basics.StableDomainOfAttractionTruncatedSecondMomentBound
import Mathlib.MeasureTheory.Function.L2Space

/-! Real-valued actual truncated second moments and the derived finite
dyadic estimate. No second moment of the untruncated original law is used. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology ENNReal
noncomputable section
namespace ProSto.Basics

def stableDomainTruncatedSecondMoment (μ : Measure ℝ) (R : ℝ) : ℝ :=
  ∫ x, (stableDomainTruncate R x)^2 ∂μ

theorem stableDomainTruncatedSecondMoment_integrable (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (R : ℝ) (hR : 0 ≤ R) : Integrable (fun x => (stableDomainTruncate R x)^2) μ := by
  have hL : MemLp (stableDomainTruncate R) 2 μ :=
    MemLp.of_bound (stableDomainTruncate_measurable R).aestronglyMeasurable R
      (Eventually.of_forall (fun x => by
        simpa only [Real.norm_eq_abs] using stableDomainTruncate_bound R hR x))
  exact hL.integrable_sq

theorem stableDomainTruncatedSecondMoment_nonneg (μ : Measure ℝ) (R : ℝ) :
    0 ≤ stableDomainTruncatedSecondMoment μ R := integral_nonneg (fun _ => sq_nonneg _)

theorem stableDomainTruncatedSecondMoment_mono (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {R S : ℝ} (hR : 0 ≤ R) (hRS : R ≤ S) :
    stableDomainTruncatedSecondMoment μ R ≤ stableDomainTruncatedSecondMoment μ S := by
  apply integral_mono (stableDomainTruncatedSecondMoment_integrable μ R hR)
    (stableDomainTruncatedSecondMoment_integrable μ S (hR.trans hRS))
  intro x
  by_cases hx : |x| ≤ R
  · simp only [stableDomainTruncate,ite_eq_left hx,ite_eq_left (hx.trans hRS)]
    exact le_rfl
  · simp only [stableDomainTruncate,ite_eq_right hx,zero_pow (by norm_num : (2 : ℕ) ≠ 0)]
    exact sq_nonneg _

theorem stableDomain_truncated_second_moment_real_bound (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (R R₀ c : ℝ) (hR : 0 < R) (hR₀ : 0 < R₀)
    (hc : 0 ≤ c) (hc4 : c < 4)
    (hstep : ∀ y : ℝ, R₀ ≤ y → stableDomainAbsoluteTail μ (y/2) ≤
      c*stableDomainAbsoluteTail μ y) :
    stableDomainTruncatedSecondMoment μ R ≤
      4*R₀^2+(R^2*c*stableDomainAbsoluteTail μ R)/(1-c/4) := by
  have hcoef : 0 ≤ R^2*c*stableDomainAbsoluteTail μ R :=
    mul_nonneg (mul_nonneg (sq_nonneg R) hc) (stableDomain_absolute_tail_nonneg μ R)
  have hd : 0 < 1-c/4 := by linarith
  have hh := stableDomain_truncated_second_moment_dyadic_bound μ R R₀ c hR hR₀ hc hstep
  rw [← ofReal_integral_eq_lintegral_ofReal
    (stableDomainTruncatedSecondMoment_integrable μ R hR.le)
    (Eventually.of_forall (fun _ => sq_nonneg _))] at hh
  have he : ENNReal.ofReal (4*R₀^2)+ENNReal.ofReal (R^2*c*stableDomainAbsoluteTail μ R)*
      (1-ENNReal.ofReal (c/4))⁻¹ =
      ENNReal.ofReal (4*R₀^2+(R^2*c*stableDomainAbsoluteTail μ R)/(1-c/4)) := by
    rw [← ENNReal.ofReal_one,← ENNReal.ofReal_sub 1 (by positivity : 0 ≤ c/4),
      ← ENNReal.ofReal_inv_of_pos hd,← ENNReal.ofReal_mul hcoef,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
  rw [he] at hh
  have hh' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hh
  change (ENNReal.ofReal (stableDomainTruncatedSecondMoment μ R)).toReal ≤ _ at hh'
  simpa only [ENNReal.toReal_ofReal (stableDomainTruncatedSecondMoment_nonneg μ R),
    ENNReal.toReal_ofReal (show 0 ≤ 4*R₀^2+(R^2*c*stableDomainAbsoluteTail μ R)/(1-c/4) by positivity)] using hh'

end ProSto.Basics
