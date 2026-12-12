import ProSto.Basics.StableDomainOfAttractionDyadicSecondMoment

/-! Actual shell integrals and their regular-variation bounds. All moments
are computed from the original law and its actual tail. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology ENNReal
noncomputable section
namespace ProSto.Basics

theorem stableDomainDyadicSquareShell_integral (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (R R₀ : ℝ) (k : ℕ) (hk : R₀ ≤ R/(2 : ℝ)^(k+1)) :
    (∫⁻ x, stableDomainDyadicSquareShell R R₀ k x ∂μ) =
      ENNReal.ofReal ((R/(2 : ℝ)^k)^2*stableDomainAbsoluteTail μ (R/(2 : ℝ)^(k+1))) := by
  have he : stableDomainDyadicSquareShell R R₀ k =
      {x : ℝ | R/(2 : ℝ)^(k+1) < |x|}.indicator
        (fun _ => ENNReal.ofReal ((R/(2 : ℝ)^k)^2)) := by
    funext x
    simp only [stableDomainDyadicSquareShell,hk,true_and,Set.indicator_apply,mem_ofPred_eq]
  rw [he,lintegral_indicator_const (by measurability),ENNReal.ofReal_mul (sq_nonneg _)]
  congr 1
  rw [stableDomainAbsoluteTail,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem stableDomainDyadicSquareShell_integral_bound (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (R R₀ c : ℝ) (hR₀ : 0 < R₀) (hc : 0 ≤ c)
    (hstep : ∀ y : ℝ, R₀ ≤ y → stableDomainAbsoluteTail μ (y/2) ≤
      c*stableDomainAbsoluteTail μ y) (k : ℕ) :
    (∫⁻ x, stableDomainDyadicSquareShell R R₀ k x ∂μ) ≤
      ENNReal.ofReal ((R/(2 : ℝ)^k)^2*c^(k+1)*stableDomainAbsoluteTail μ R) := by
  by_cases hk : R₀ ≤ R/(2 : ℝ)^(k+1)
  · rw [stableDomainDyadicSquareShell_integral μ R R₀ k hk]
    apply ENNReal.ofReal_le_ofReal
    have hh := stableDomain_dyadic_tail_iterate μ R₀ c hR₀ hc hstep R (k+1) hk
    have hm := mul_le_mul_of_nonneg_left hh (sq_nonneg (R/(2 : ℝ)^k))
    nlinarith only [hm]
  · have he : stableDomainDyadicSquareShell R R₀ k = fun _ => (0 : ℝ≥0∞) := by
      funext x
      simp [stableDomainDyadicSquareShell,hk]
    rw [he,lintegral_zero]
    exact bot_le

end ProSto.Basics
