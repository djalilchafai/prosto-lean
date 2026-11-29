import Mathlib.Probability.Distributions.Poisson.Basic

/-!
# First moment of the real Poisson law

These are the integrability and expectation facts used when applying the
strong law to the source's unit-time Poisson increments.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace ProSto.Poisson

/-- The real-valued Poisson law with a nonnegative rate. -/
noncomputable def realPoissonUnitLaw (r : ℝ≥0) : Measure ℝ :=
  (ProbabilityTheory.poissonMeasure r).map (Nat.cast : ℕ → ℝ)

private noncomputable def poissonWeight (r : ℝ≥0) (n : ℕ) : ℝ :=
  Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (n.factorial : ℝ)

private theorem summable_poisson_weighted_count (r : ℝ≥0) :
    Summable (fun n : ℕ => poissonWeight r n * (n : ℝ)) := by
  rw [← summable_nat_add_iff 1]
  have hexp := Real.summable_pow_div_factorial (r : ℝ)
  convert hexp.mul_left (Real.exp (-(r : ℝ)) * (r : ℝ)) using 1 with n
  simp only [poissonWeight, Nat.factorial_succ, pow_succ]
  push_cast
  field_simp [Nat.factorial_ne_zero]

/-- The identity random variable is integrable under a real Poisson law. -/
theorem integrable_id_realPoissonUnitLaw (r : ℝ≥0) :
    Integrable id (realPoissonUnitLaw r) := by
  rw [realPoissonUnitLaw]
  apply (integrable_map_measure (f := (Nat.cast : ℕ → ℝ))
    (g := id) (by fun_prop) (by fun_prop)).2
  rw [ProbabilityTheory.integrable_poissonMeasure_iff]
  simpa [poissonWeight, Real.norm_eq_abs, abs_of_nonneg] using
    summable_poisson_weighted_count r

private theorem tsum_poisson_weighted_count (r : ℝ≥0) :
    ∑' n : ℕ, poissonWeight r n * (n : ℝ) = (r : ℝ) := by
  have hs : Summable (fun n : ℕ => poissonWeight r n * (n : ℝ)) :=
    summable_poisson_weighted_count r
  have htail : Summable (fun n : ℕ => poissonWeight r (n + 1) * ((n + 1 : ℕ) : ℝ)) := by
    exact (summable_nat_add_iff (f := fun n : ℕ => poissonWeight r n * (n : ℝ)) 1).2 hs
  have hshift := hs.sum_add_tsum_nat_add 1
  have hhead : ∑ n ∈ Finset.range 1, poissonWeight r n * (n : ℝ) = 0 := by
    simp [poissonWeight]
  have hseries := NormedSpace.expSeries_div_hasSum_exp (r : ℝ)
  calc
    ∑' n : ℕ, poissonWeight r n * (n : ℝ)
        = ∑' n : ℕ, poissonWeight r (n + 1) * ((n + 1 : ℕ) : ℝ) := by
          rw [← hshift, hhead, zero_add]
    _ = ∑' n : ℕ, (Real.exp (-(r : ℝ)) * (r : ℝ)) *
          ((r : ℝ) ^ n / (n.factorial : ℝ)) := by
          apply tsum_congr
          intro n
          simp only [poissonWeight, Nat.factorial_succ, pow_succ]
          push_cast
          field_simp [Nat.factorial_ne_zero]
    _ = (Real.exp (-(r : ℝ)) * (r : ℝ)) *
          (∑' n : ℕ, (r : ℝ) ^ n / (n.factorial : ℝ)) := by
          rw [← tsum_mul_left]
    _ = (r : ℝ) := by
          rw [hseries.tsum_eq]
          change Real.exp (-(r : ℝ)) * (r : ℝ) * NormedSpace.exp (r : ℝ) = (r : ℝ)
          calc
            _ = (Real.exp (-(r : ℝ)) * Real.exp (r : ℝ)) * (r : ℝ) := by
              rw [← Real.exp_eq_exp_ℝ]
              ring
            _ = Real.exp (-(r : ℝ) + (r : ℝ)) * (r : ℝ) := by rw [← Real.exp_add]
            _ = (r : ℝ) := by simp

/-- The expectation of a real Poisson variable is its rate. -/
theorem integral_id_realPoissonUnitLaw (r : ℝ≥0) :
    ∫ x : ℝ, x ∂ realPoissonUnitLaw r = (r : ℝ) := by
  rw [realPoissonUnitLaw]
  rw [integral_map (by fun_prop) (by fun_prop)]
  rw [ProbabilityTheory.integral_poissonMeasure]
  simpa [poissonWeight] using tsum_poisson_weighted_count r

end ProSto.Poisson
