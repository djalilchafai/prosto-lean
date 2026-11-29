import ProSto.Gaussian.CochranSampleCorollary

/-!
# Sample variance form of the Cochran chi-square conclusion

Source: `ch-gaussiennes.tex:344–358`. The course defines the unbiased sample
variance as the residual sum of squares divided by `n−1`. This module connects
that definition to the residual chi-square law already derived from Cochran.
-/

open MeasureTheory ProbabilityTheory

namespace ProSto.Gaussian

/-- Unbiased empirical variance, expressed as the squared Euclidean norm of
the centered sample divided by `n−1`. -/
noncomputable def cochranSampleVariance {n : ℕ} (_hn : 2 ≤ n)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖cochranSampleResidual x‖ ^ 2 / (n - 1 : ℝ)

/-- The Euclidean norm expression is exactly the coordinate sum in the
course's definition of the empirical variance. -/
theorem cochranSampleVariance_eq_coordinate_sum {n : ℕ} (hn : 2 ≤ n)
    (x : EuclideanSpace ℝ (Fin n)) :
    cochranSampleVariance hn x =
      (∑ i : Fin n, (x i - cochranEmpiricalMean n x) ^ 2) / (n - 1 : ℝ) := by
  rw [cochranSampleVariance, EuclideanSpace.real_norm_sq_eq]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  simp [cochranSampleResidual, cochranOnesVector_apply]

/-- The centered sum of squares, divided by `σ²`, has the chi-square law with
`n−1` degrees of freedom. Equivalently, this is the standard sample-variance
statement `(n−1) sₙ² / σ² ∼ χ²(n−1)`. -/
theorem cochran_sampleVariance_scaled_law
    {n : ℕ} (hn : 2 ≤ n) (m σ : ℝ) (hσ : 0 < σ) :
    (multivariateGaussian
      (m • cochranOnesVector n)
      (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))).map
        (fun x => (n - 1 : ℝ) * cochranSampleVariance hn x / σ ^ 2) =
      chiSquareLaw (n - 1) := by
  rcases cochran_sample_projection_corollary hn m σ hσ with
    ⟨_, _, _, hchi⟩
  have hn1 : (n - 1 : ℝ) ≠ 0 := by
    have : 1 ≤ n := by omega
    exact_mod_cast (Nat.sub_ne_zero_of_lt (by omega : 1 < n))
  have hfun : ∀ x : EuclideanSpace ℝ (Fin n),
      (n - 1 : ℝ) * cochranSampleVariance hn x / σ ^ 2 =
        ‖cochranSampleResidual x‖ ^ 2 / σ ^ 2 := by
    intro x
    rw [cochranSampleVariance]
    field_simp
  calc
    _ = (multivariateGaussian
          (m • cochranOnesVector n)
          (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))).map
          (fun x => ‖cochranSampleResidual x‖ ^ 2 / σ ^ 2) := by
            apply Measure.map_congr
            exact Filter.Eventually.of_forall hfun
    _ = chiSquareLaw (n - 1) := hchi

end ProSto.Gaussian
