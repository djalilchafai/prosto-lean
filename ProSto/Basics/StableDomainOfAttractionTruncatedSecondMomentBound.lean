import ProSto.Basics.StableDomainOfAttractionDyadicShellIntegral

/-! The actual truncated second moment is bounded by a fixed bounded-core
term plus a multiple of R squared times the actual tail at R. The bound
is derived by dyadic expansion, without an original-law moment premise. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology ENNReal
noncomputable section
namespace ProSto.Basics

theorem stableDomain_truncated_second_moment_dyadic_bound (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (R R₀ c : ℝ) (hR : 0 < R) (hR₀ : 0 < R₀) (hc : 0 ≤ c)
    (hstep : ∀ y : ℝ, R₀ ≤ y → stableDomainAbsoluteTail μ (y/2) ≤
      c*stableDomainAbsoluteTail μ y) :
    (∫⁻ x, ENNReal.ofReal ((stableDomainTruncate R x)^2) ∂μ) ≤
      ENNReal.ofReal (4*R₀^2) +
        ENNReal.ofReal (R^2*c*stableDomainAbsoluteTail μ R)*
          (1-ENNReal.ofReal (c/4))⁻¹ := by
  have hh := lintegral_mono (stableDomain_truncated_square_dyadic_bound R R₀ · hR hR₀) (μ := μ)
  rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one,
    lintegral_tsum (fun k => (stableDomainDyadicSquareShell_measurable R R₀ k).aemeasurable)] at hh
  apply hh.trans
  apply add_le_add le_rfl
  have hs (k : ℕ) :
      (∫⁻ x, stableDomainDyadicSquareShell R R₀ k x ∂μ) ≤
        ENNReal.ofReal (R^2*c*stableDomainAbsoluteTail μ R)*(ENNReal.ofReal (c/4))^k := by
    apply (stableDomainDyadicSquareShell_integral_bound μ R R₀ c hR₀ hc hstep k).trans_eq
    have hp : ((2 : ℝ)^k)^2 = (4 : ℝ)^k := by
      rw [← pow_mul,Nat.mul_comm,pow_mul]
      norm_num
    have he : (R/(2 : ℝ)^k)^2*c^(k+1)*stableDomainAbsoluteTail μ R =
        (R^2*c*stableDomainAbsoluteTail μ R)*(c/4)^k := by
      rw [div_pow,hp,pow_succ c k,div_pow]
      ring
    rw [he,ENNReal.ofReal_mul
      (mul_nonneg (mul_nonneg (sq_nonneg R) hc) (stableDomain_absolute_tail_nonneg μ R)),
      ENNReal.ofReal_pow (by positivity : 0 ≤ c/4)]
  have ht := ENNReal.tsum_le_tsum hs
  rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric] at ht
  exact ht

end ProSto.Basics
