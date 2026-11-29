import ProSto.Gaussian.GramFactorInvertible
import ProSto.Gaussian.GaussianDensityJacobianPSD

/-!
# Converting the inverse Jacobian to the covariance determinant

Source: `ch-gaussiennes.tex`, proof of `gaudens`, nonsingular case,
lines 243–249. The affine change of variables contributes `|det(A⁻¹)|`.
Using `K = A Aᵀ`, positive semidefiniteness of `A`, and invertibility of
`K`, the source obtains `det(A)=sqrt(det(K))`; this module then rewrites the
inverse Jacobian as `det(K)^(-1/2)`. It combines the already formalized Gram
factor invertibility and PSD determinant lemmas, with no Gaussian density
theorem.
-/

namespace ProSto.Gaussian

/-- For the positive-semidefinite Gram factor `K=A Aᵀ`, the absolute Jacobian
of the inverse linear change of variables is `det(K)^(-1/2)`. Invertibility
of `K` is explicit, as in the nonsingular case of `gaudens`. -/
theorem abs_det_inverse_gram_eq_rpow
    {n : ℕ} (A K : Matrix (Fin n) (Fin n) ℝ)
    (hK : K = A * A.transpose)
    (hK_unit : IsUnit K)
    (hA_psd : A.PosSemidef) :
    |Matrix.det (A⁻¹)| =
      (Matrix.det K) ^ (-(1 : ℝ) / 2) := by
  have hA_unit : IsUnit A := isUnit_of_gram_eq_and_isUnit A K hK hK_unit
  have hdetA_unit : IsUnit (Matrix.det A) :=
    (Matrix.isUnit_iff_isUnit_det A).mp hA_unit
  have hdetA_ne : Matrix.det A ≠ 0 := hdetA_unit.ne_zero
  have hdetA : Matrix.det A = Real.sqrt (Matrix.det K) := by
    rw [hK]
    exact psd_det_eq_sqrt_det_mul_transpose A hA_psd
  have hK_pos : 0 < Matrix.det K := by
    have hsqrt_ne : Real.sqrt (Matrix.det K) ≠ 0 := by
      rw [← hdetA]
      exact hdetA_ne
    exact Real.sqrt_ne_zero'.mp hsqrt_ne
  have hdetA_pos : 0 < Matrix.det A := by
    rw [hdetA]
    exact Real.sqrt_pos.mpr hK_pos
  have hinv_det : Matrix.det (A⁻¹) = (Matrix.det A)⁻¹ := by
    simp
  calc
    |Matrix.det (A⁻¹)| = Matrix.det (A⁻¹) := abs_of_pos (by
      rw [hinv_det]
      exact inv_pos.mpr hdetA_pos)
    _ = (Matrix.det A)⁻¹ := hinv_det
    _ = (Real.sqrt (Matrix.det K))⁻¹ := by rw [hdetA]
    _ = (Matrix.det K) ^ (-(1 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow]
      have hpow := Real.rpow_neg hK_pos.le (1 / 2 : ℝ)
      have hexp : -(1 : ℝ) / 2 = -(1 / 2 : ℝ) := by ring
      rw [hexp]
      exact hpow.symm

end ProSto.Gaussian
