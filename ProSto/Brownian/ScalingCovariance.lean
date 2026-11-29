import Mathlib.Probability.BrownianMotion.Basic

/-!
# Covariance in Brownian space-time scaling

Source: `ch-brownien.tex`, Corollary `spacetimeinv`, proof line 327. The course
states that the scaled process has the Brownian covariance. This module
formalizes that covariance computation for `s ≤ t`; it does not prove
continuity or Gaussianity and therefore is not the full scaling corollary.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace ProSto.Brownian

/-- The covariance of the scaled Brownian process is `min s t`, in the ordered
case `s ≤ t`. This is the covariance part of the source's scaling proof. -/
theorem scaled_covariance_of_le
    {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (brownian : IsPreBrownianReal B P)
    (c : ℝ≥0) (c_ne_zero : c ≠ 0)
    {s t : ℝ≥0} (h_st : s ≤ t) :
    cov[fun ω ↦ (√c)⁻¹ * B (c * s) ω,
        fun ω ↦ (√c)⁻¹ * B (c * t) ω; P] = min s t := by
  rw [covariance_const_mul_left, covariance_const_mul_right,
    brownian.covariance_eval, min_eq_left]
  · simp [field, h_st]
  · exact mul_le_mul_of_nonneg_left h_st (by positivity)

end ProSto.Brownian
