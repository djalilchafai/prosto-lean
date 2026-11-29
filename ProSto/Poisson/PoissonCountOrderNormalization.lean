import ProSto.Poisson.PoissonUniformOrderStatisticDensity

/-! The explicit normalization in printed `stato` (v). -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Poisson

theorem poisson_count_order_normalization (rate t : ℝ) (hr : 0 < rate) (ht : 0 < t) (n : ℕ) :
    (ENNReal.ofReal (Real.exp (-(rate*t)) * (rate*t)^n / (n.factorial : ℝ)))⁻¹ *
      (ENNReal.ofReal (Real.exp (-rate*t)) * ENNReal.ofReal (rate^n)) =
        (n.factorial : ℝ≥0∞) * (ENNReal.ofReal t)⁻¹ ^ n := by
  have hm : 0 < Real.exp (-(rate*t)) * (rate*t)^n / (n.factorial : ℝ) := by positivity
  have hcoef : (n.factorial : ℝ≥0∞) * (ENNReal.ofReal t)⁻¹ ^ n =
      ENNReal.ofReal ((n.factorial : ℝ) / t^n) := by
    rw [ENNReal.ofReal_div_of_pos (pow_pos ht n), ENNReal.ofReal_pow ht.le]
    simp [div_eq_mul_inv, ENNReal.inv_pow]
  rw [← ENNReal.ofReal_inv_of_pos hm,
    ← ENNReal.ofReal_mul (Real.exp_nonneg _),
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hm.le), hcoef]
  congr 1
  rw [neg_mul]
  field_simp [mul_pow, ne_of_gt hr, ne_of_gt ht]
  exact (mul_pow rate t n).symm

end ProSto.Poisson
