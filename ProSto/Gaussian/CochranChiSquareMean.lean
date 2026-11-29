import ProSto.Gaussian.CochranChiSquareCoordinateSum

/-!
# The mean of the course chi-square law

Source: `ch-gaussiennes.tex`, immediately before Cochran's theorem (the
sentence “Sa moyenne vaut n”). This isolates that printed moment statement;
it does not identify the chi-square law with a Gamma density.
-/

open MeasureTheory ProbabilityTheory

namespace ProSto.Gaussian

/-- The source-defined chi-square law has mean equal to its number of
standard-normal coordinates. -/
theorem integral_id_chiSquareLaw (d : ℕ) :
    ∫ x, x ∂chiSquareLaw d = d := by
  have hSecond : ∫ x, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
    have hVar := variance_eq_integral (μ := gaussianReal 0 1)
      (X := id) measurable_id'.aemeasurable
    rw [variance_id_gaussianReal] at hVar
    simpa [integral_id_gaussianReal] using hVar.symm
  rw [chiSquareLaw, integral_map (by fun_prop) (by fun_prop)]
  rw [← map_pi_eq_stdGaussian]
  rw [integral_map (by fun_prop) (by fun_prop)]
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  rw [integral_finsetSum]
  · simp_rw [integral_comp_eval (μ := fun _ : Fin d => gaussianReal 0 1)
      (f := fun x : ℝ => x ^ 2) (by fun_prop)]
    simp [hSecond]
  · intro i hi
    have hLp : MemLp id 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
    exact integrable_comp_eval (μ := fun _ : Fin d => gaussianReal 0 1)
      hLp.integrable_sq

end ProSto.Gaussian
