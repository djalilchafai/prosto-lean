import ProSto.Poisson.OrderStatisticsUniformOriginalModel

/-! The volume of the actual strict order chamber, derived from sorting
and probability normalization, including its zero-dimensional case. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Poisson

theorem orderStatisticsUniform_simplex_normalization (n : ℕ) (t : ℝ) (ht : 0 < t) :
    (n.factorial : ℝ≥0∞) * (ENNReal.ofReal t)⁻¹ ^ n *
      volume (poissonUniformSimplex n t) = 1 := by
  let : Fact (0 < t) := ⟨ht⟩
  have he := congrArg (fun μ : Measure (Fin n → ℝ) => μ Set.univ)
    (poisson_uniform_order_statistic_density n t ht)
  rw [poissonUniformOrderDensity, withDensity_indicator (poissonUniformSimplex_measurable n t),
    withDensity_const] at he
  simpa only [measure_univ, Measure.restrict_apply MeasurableSet.univ,
    Measure.smul_apply, Set.univ_inter, smul_eq_mul] using he.symm

theorem orderStatisticsUniform_simplex_volume (n : ℕ) (t : ℝ) (ht : 0 < t) :
    volume (poissonUniformSimplex n t) =
      (ENNReal.ofReal t)^n / (n.factorial : ℝ≥0∞) := by
  have h := orderStatisticsUniform_simplex_normalization n t ht
  have ha0 : (n.factorial : ℝ≥0∞) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have haTop : (n.factorial : ℝ≥0∞) ≠ ∞ := by simp
  have hb0 : (ENNReal.ofReal t)^n ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_ne_zero_iff.mpr ht)
  have hbTop : (ENNReal.ofReal t)^n ≠ ∞ := ENNReal.pow_ne_top (by simp)
  have hh := congrArg (fun z : ℝ≥0∞ =>
    (n.factorial : ℝ≥0∞)⁻¹ * (ENNReal.ofReal t)^n * z) h
  rw [← ENNReal.inv_pow] at hh
  have hcoef : (n.factorial : ℝ≥0∞)⁻¹ * (ENNReal.ofReal t)^n *
      ((n.factorial : ℝ≥0∞) * ((ENNReal.ofReal t)^n)⁻¹) = 1 := by
    calc
      _ = ((n.factorial : ℝ≥0∞)⁻¹ * (n.factorial : ℝ≥0∞)) *
          ((ENNReal.ofReal t)^n * ((ENNReal.ofReal t)^n)⁻¹) := by ac_rfl
      _ = 1 := by rw [ENNReal.inv_mul_cancel ha0 haTop,
        ENNReal.mul_inv_cancel hb0 hbTop, one_mul]
  rw [← mul_assoc, hcoef, one_mul, mul_one] at hh
  simpa only [div_eq_mul_inv, mul_comm] using hh

end ProSto.Poisson
