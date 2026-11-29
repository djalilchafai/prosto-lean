import ProSto.Gaussian.CochranProjectionSpectralDiagonalization

/-!
# The chi-square law of an orthogonal projection

Source: `ch-gaussiennes.tex:338–342`. The source diagonalizes each orthogonal
projection, identifies the number of retained coordinates with the dimension
of its range, and then invokes the diagonal chi-square calculation. The two
preceding modules formalize those steps; this file assembles them for an
arbitrary self-adjoint idempotent of rank `d`.
-/

open MeasureTheory ProbabilityTheory

namespace ProSto.Gaussian

/-- For a self-adjoint idempotent of rank `d`, the squared norm of its image
of a standard Gaussian has the source chi-square law `χ²(d)`. The proof uses
the source's spectral diagonalization and orthogonal invariance. -/
theorem cochran_orthogonal_projection_squaredNorm_law
    (d q : ℕ)
    (P : EuclideanSpace ℝ (Fin (d + q)) →L[ℝ]
      EuclideanSpace ℝ (Fin (d + q)))
    (hself : P.adjoint = P)
    (hidempotent : P.comp P = P)
    (hrank : Module.finrank ℝ (LinearMap.range P.toLinearMap) = d) :
    (stdGaussian (EuclideanSpace ℝ (Fin (d + q)))).map
      (fun x => ‖P x‖ ^ 2) = chiSquareLaw d := by
  obtain ⟨O, D, hconj, hD⟩ :=
    cochran_projection_spectral_diagonalization d q P hself hidempotent hrank
  exact cochran_projection_squaredNorm_law_of_diagonal_prefix
    d q P D O hconj hD

end ProSto.Gaussian
