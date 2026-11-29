import ProSto.Gaussian.CochranProjectionFamilyAssembly

/-!
# Cochran's diagonalization step

Source: `ch-gaussiennes.tex`, proof of Cochran's theorem, lines 338–342.
This file formalizes the main proof's orthogonal-invariance step. The source
chi-square law is defined as the law of the sum of `d` independent squared
standard normals, represented by the squared norm of a standard Gaussian in
dimension `d`. The remaining interface is the diagonal projection's law
equaling this source law. The gamma identification is not built into the
definition. The source's footnote argument is not used.
-/

open MeasureTheory ProbabilityTheory

namespace ProSto.Gaussian

variable {ι : Type*} [Fintype ι]

/-- Orthogonal conjugation preserves the law of the squared projected norm
under a standard Gaussian. This is the `O Z` has the same law as `Z` step in
the source's diagonalization proof. -/
theorem cochran_projection_squaredNorm_law_eq_diagonal
    (P D : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    (O : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι)
    (hconj : ∀ x, P x = O.symm (D (O x))) :
    (stdGaussian (EuclideanSpace ℝ ι)).map (fun x => ‖P x‖ ^ 2) =
      (stdGaussian (EuclideanSpace ℝ ι)).map (fun x => ‖D x‖ ^ 2) := by
  have hO := stdGaussian_map O
  have hnorm : (fun x : EuclideanSpace ℝ ι => ‖P x‖ ^ 2) =
      (fun x => ‖D (O x)‖ ^ 2) := by
    funext x
    rw [hconj x, O.symm.norm_map]
  rw [hnorm]
  calc
    (stdGaussian (EuclideanSpace ℝ ι)).map (fun x => ‖D (O x)‖ ^ 2) =
        ((stdGaussian (EuclideanSpace ℝ ι)).map O).map (fun y => ‖D y‖ ^ 2) := by
          change (stdGaussian (EuclideanSpace ℝ ι)).map
              ((fun y => ‖D y‖ ^ 2) ∘ O) = _
          exact (Measure.map_map (by fun_prop) (by fun_prop)).symm
    _ = (stdGaussian (EuclideanSpace ℝ ι)).map (fun x => ‖D x‖ ^ 2) := by rw [hO]

/-- The course's chi-square law: the law of the sum of `d` independent
standard-normal squares, represented as the squared norm of a standard
Gaussian vector in dimension `d`. -/
noncomputable def chiSquareLaw (d : ℕ) : Measure ℝ :=
  (stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun x => ‖x‖ ^ 2)

/-- Conditional Cochran conclusion after diagonalization. The explicit
`hDiagonalLaw` is the remaining distributional statement that the squared
norm of the rank-`d` diagonal projection has the source chi-square law. The
dimension/rank relationship must be supplied when this lemma is used. -/
theorem cochran_projection_squaredNorm_law_of_diagonal
    (P D : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    (O : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι)
    (hconj : ∀ x, P x = O.symm (D (O x)))
    (d : ℕ)
    (hDiagonalLaw :
      (stdGaussian (EuclideanSpace ℝ ι)).map (fun x => ‖D x‖ ^ 2) = chiSquareLaw d) :
    (stdGaussian (EuclideanSpace ℝ ι)).map (fun x => ‖P x‖ ^ 2) = chiSquareLaw d := by
  rw [cochran_projection_squaredNorm_law_eq_diagonal P D O hconj, hDiagonalLaw]

end ProSto.Gaussian
