import Mathlib

/-!
# Orthogonality of the Gaussian regression residual

Source: `ch-gaussiennes.tex`, proof of `vecteursgaussiens-loi-cond`,
lines 750–759. The course's coefficient is `B=CᵀK⁻¹`; the cross-covariance
of `Y-BX` with `X` is therefore `Cᵀ-BK`. This file carries out that matrix
cancellation under the inverse identity used in the source calculation.
-/

namespace ProSto.Gaussian

/-- The residual `Y - CᵀK⁻¹X` is orthogonal to `X` at the covariance-matrix
level, using `K⁻¹K=I` exactly as in the course's regression argument. -/
theorem regressionResidual_crossCovariance_zero
    {p q : Type*} [Fintype p] [DecidableEq p] [Fintype q]
    (K : Matrix p p ℝ) (C : Matrix p q ℝ) (Kinv : Matrix p p ℝ)
    (hInv : Kinv * K = (1 : Matrix p p ℝ)) :
    C.transpose - C.transpose * Kinv * K = 0 := by
  have hProduct : C.transpose * Kinv * K = C.transpose := by
    calc
      C.transpose * Kinv * K = C.transpose * (Kinv * K) := by
        rw [Matrix.mul_assoc]
      _ = C.transpose * (1 : Matrix p p ℝ) := by rw [hInv]
      _ = C.transpose := by simp
  rw [hProduct]
  simp

end ProSto.Gaussian
