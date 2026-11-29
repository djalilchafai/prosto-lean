import ProSto.Gaussian.CochranDiagonalizationBridge
import ProSto.Gaussian.CochranDiagonalProjectionLaw

/-!
# Cochran's diagonal law after orthogonal conjugation

Source: `ch-gaussiennes.tex:338–342`. After diagonalizing the orthogonal
projection, the source writes `D = diag(1,…,1,0,…,0)`. This module connects
that exact prefix diagonal to the already established law of its retained
coordinates, then transports the law back through the orthogonal conjugacy.
The rank is `d`, the complementary nullity is `q`, and the ambient dimension
is explicitly `d + q`. No diagonal-law conclusion is assumed.
-/

open MeasureTheory ProbabilityTheory

namespace ProSto.Gaussian

/-- Source-faithful Cochran law after diagonalization: `D` is explicitly the
diagonal projection retaining the first `d` coordinates and zeroing the next
`q`; `P` is its orthogonal conjugate. The existing diagonal-law theorem
supplies the distribution of `D Z`, so no conclusion is hidden in a law
assumption. -/
theorem cochran_projection_squaredNorm_law_of_diagonal_prefix
    (d q : ℕ)
    (P D : EuclideanSpace ℝ (Fin (d + q)) →L[ℝ]
      EuclideanSpace ℝ (Fin (d + q)))
    (O : EuclideanSpace ℝ (Fin (d + q)) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (d + q)))
    (hconj : ∀ x, P x = O.symm (D (O x)))
    (hD : ∀ x : EuclideanSpace ℝ (Fin (d + q)),
      D x = (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
        finSumFinEquiv.symm).symm
          (cochranDiagonalProjection
            ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
              finSumFinEquiv.symm) x))) :
    (stdGaussian (EuclideanSpace ℝ (Fin (d + q)))).map
      (fun x => ‖P x‖ ^ 2) = chiSquareLaw d := by
  have hDiagonalLaw :
      (stdGaussian (EuclideanSpace ℝ (Fin (d + q)))).map
        (fun x => ‖D x‖ ^ 2) = chiSquareLaw d := by
    have hFunctions :
        (fun x : EuclideanSpace ℝ (Fin (d + q)) => ‖D x‖ ^ 2) =
          (fun x => ‖(LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
            finSumFinEquiv.symm).symm
              (cochranDiagonalProjection
                ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
                  finSumFinEquiv.symm) x))‖ ^ 2) := by
      funext x
      rw [hD x]
    rw [hFunctions]
    exact cochran_diagonalFinPrefixProjection_squaredNorm_law d q
  exact cochran_projection_squaredNorm_law_of_diagonal
    P D O hconj d hDiagonalLaw

end ProSto.Gaussian
