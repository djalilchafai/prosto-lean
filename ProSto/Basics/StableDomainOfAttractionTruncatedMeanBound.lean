import ProSto.Basics.StableDomainOfAttractionSmallJumpSecondMoment
import Mathlib.Probability.Moments.Variance

/-! Bounds on the actual canonical truncated means, derived from actual
tail probabilities and truncated second moments. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
noncomputable section
namespace ProSto.Basics

theorem stableDomain_truncated_mean_square_bound (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (R : ℝ) (hR : 0 ≤ R) :
    (stableDomainTruncatedMean μ R)^2 ≤ stableDomainTruncatedSecondMoment μ R := by
  have hL : MemLp (stableDomainTruncate R) 2 μ :=
    MemLp.of_bound (stableDomainTruncate_measurable R).aestronglyMeasurable R
      (Eventually.of_forall (fun x => by
        simpa only [Real.norm_eq_abs] using stableDomainTruncate_bound R hR x))
  have hv := variance_nonneg (stableDomainTruncate R) μ
  rw [variance_eq_sub hL] at hv
  exact sub_nonneg.mp hv

theorem stableDomain_truncated_mean_difference_bound (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (R S : ℝ) (hS : 0 ≤ S) (hSR : S ≤ R) :
    |stableDomainTruncatedMean μ R-stableDomainTruncatedMean μ S| ≤
      R*stableDomainAbsoluteTail μ S := by
  let D : ℝ → ℝ := fun x => stableDomainTruncate R x-stableDomainTruncate S x
  let B : ℝ → ℝ := {x : ℝ | S < |x|}.indicator (fun _ => R)
  have hD : Integrable D μ := (stableDomainTruncate_integrable μ R (hS.trans hSR)).sub
    (stableDomainTruncate_integrable μ S hS)
  have hB : Integrable B μ := (integrable_const R).indicator (by measurability)
  have hb (x : ℝ) : ‖D x‖ ≤ B x := by
    by_cases hx : |x| ≤ S
    · have hR : |x| ≤ R := hx.trans hSR
      simp [D,B,stableDomainTruncate,hx,hR,not_lt.mpr hx]
    · have hxS : S < |x| := lt_of_not_ge hx
      have hBx : B x = R := Set.indicator_of_mem
        (show x ∈ {y : ℝ | S < |y|} from hxS) (fun _ : ℝ => R)
      rw [hBx]
      by_cases hR : |x| ≤ R
      · simpa [D,stableDomainTruncate,hx,hR] using hR
      · simpa [D,stableDomainTruncate,hx,hR] using hS.trans hSR
  calc
    _ = ‖∫ x, D x ∂μ‖ := by
      rw [integral_sub (f := stableDomainTruncate R) (g := stableDomainTruncate S)
        (stableDomainTruncate_integrable μ R (hS.trans hSR))
        (stableDomainTruncate_integrable μ S hS)]
      rfl
    _ ≤ ∫ x, ‖D x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, B x ∂μ := integral_mono hD.norm hB hb
    _ = _ := by
      change (∫ x, {y : ℝ | S < |y|}.indicator (fun _ : ℝ => R) x ∂μ) = _
      rw [integral_indicator_const R (by measurability)]
      change μ.real {x : ℝ | S < |x|}*R = R*stableDomainAbsoluteTail μ S
      unfold stableDomainAbsoluteTail
      ring

end ProSto.Basics
