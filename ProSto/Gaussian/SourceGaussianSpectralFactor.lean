import Mathlib.Analysis.Matrix.PosDef

/-! The factor supplied by diagonalization in the Gaussian vector proof at
`ch-gaussiennes.tex` lines 142–143. -/

open Matrix

namespace ProSto.Gaussian

/-- Multiplying the orthogonal eigenvector matrix by the diagonal matrix of
square roots of the eigenvalues produces a factor of any real PSD covariance. -/
theorem gaussian_spectral_factor {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι ℝ) (hK : K.PosSemidef) :
    let A := (hK.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ) *
      diagonal (fun i ↦ Real.sqrt (hK.isHermitian.eigenvalues i))
    A * A.transpose = K := by
  let U : Matrix ι ι ℝ := hK.isHermitian.eigenvectorUnitary
  let D : Matrix ι ι ℝ := diagonal (fun i ↦ Real.sqrt (hK.isHermitian.eigenvalues i))
  change (U * D) * (U * D).transpose = K
  have hD : D * D.transpose = diagonal hK.isHermitian.eigenvalues := by
    simp only [D, diagonal_transpose, diagonal_mul_diagonal]
    congr 1
    funext i
    exact Real.mul_self_sqrt (hK.eigenvalues_nonneg i)
  calc
    (U * D) * (U * D).transpose = U * (D * D.transpose) * U.transpose := by
      rw [transpose_mul]
      simp only [mul_assoc]
    _ = K := by
      rw [hD]
      simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def] using
        hK.isHermitian.spectral_theorem.symm

end ProSto.Gaussian
