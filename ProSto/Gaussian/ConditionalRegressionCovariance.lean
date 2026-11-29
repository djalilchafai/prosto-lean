import Mathlib

/-!
# Covariance expansion for the Gaussian regression residual

Source: `ch-gaussiennes.tex`, proof of `vecteursgaussiens-loi-cond`,
lines 750–759. The course expands the covariance of
`Y - Cᵀ K⁻¹ X` and cancels the two regression cross terms. This file records
that matrix calculation. The inverse identities and symmetry of `K⁻¹` are
explicit inputs; deriving them from an invertible symmetric covariance matrix
belongs to the surrounding linear-algebra step.
-/

namespace ProSto.Gaussian

/-- The covariance-matrix identity for the regression residual appearing in
the course's conditional-Gaussian proof. Here `K` is the covariance of `X`,
`C` the cross-covariance of `X` and `Y`, and `L` the covariance of `Y`.

The expanded left side is exactly
`L + B K Bᵀ - B C - Cᵀ Bᵀ` for `B = Cᵀ K⁻¹`, as in the source proof. -/
theorem regressionResidualCovariance
    {p q : Type*} [Fintype p] [DecidableEq p] [Fintype q]
    (K : Matrix p p ℝ) (C : Matrix p q ℝ) (L : Matrix q q ℝ)
    (Kinv : Matrix p p ℝ)
    (hInv : Kinv * K = (1 : Matrix p p ℝ))
    (hInvSymm : Kinv.transpose = Kinv) :
    L + C.transpose * Kinv * K * (C.transpose * Kinv).transpose
        - C.transpose * Kinv * C
        - C.transpose * Kinv * C =
      L - C.transpose * Kinv * C := by
  have hQuadratic :
      C.transpose * Kinv * K * (C.transpose * Kinv).transpose =
        C.transpose * Kinv * C := by
    have hOne : (1 : Matrix p p ℝ) * (Kinv * C) = Kinv * C := by
      ext i j
      simp
    rw [Matrix.transpose_mul, hInvSymm, Matrix.transpose_transpose]
    calc
      C.transpose * Kinv * K * (Kinv * C) =
          C.transpose * (Kinv * (K * (Kinv * C))) := by
            simp only [Matrix.mul_assoc]
      _ = C.transpose * ((Kinv * K) * (Kinv * C)) := by
            rw [← Matrix.mul_assoc Kinv K (Kinv * C)]
      _ = C.transpose * ((1 : Matrix p p ℝ) * (Kinv * C)) := by rw [hInv]
      _ = C.transpose * (Kinv * C) := by rw [hOne]
      _ = C.transpose * Kinv * C := by simp [Matrix.mul_assoc]
  calc
    L + C.transpose * Kinv * K * (C.transpose * Kinv).transpose
        - C.transpose * Kinv * C - C.transpose * Kinv * C
        = L + C.transpose * Kinv * C
          - C.transpose * Kinv * C - C.transpose * Kinv * C := by
            rw [hQuadratic]
    _ = L - C.transpose * Kinv * C := by abel

end ProSto.Gaussian
