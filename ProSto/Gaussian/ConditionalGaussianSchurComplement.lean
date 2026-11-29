import Mathlib
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Bottom-right block in the inverse covariance matrix

Source: `ch-gaussiennes.tex`, proof of `vg-indep-cond`, lines 853–861. With
the covariance block matrix
`[[K, C], [Cᵀ, L]]`, the course's Schur-complement formula identifies the
bottom-right block of its inverse with `(L - Cᵀ K⁻¹ C)⁻¹`. This file applies
Mathlib's block-inverse identity to that exact source expression. Invertibility
of `K`, its Schur complement, and the full covariance matrix are explicit
inputs, matching the source's nonsingular case.
-/

open Matrix

namespace ProSto.Gaussian

/-- The bottom-right block of the inverse of a two-by-two covariance matrix
is the inverse of the Schur complement used in the source proof. -/
theorem covarianceBlockInverse_bottomRight
    {p q : Type*} [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
    (K : Matrix p p ℝ) (C : Matrix p q ℝ) (L : Matrix q q ℝ)
    [Invertible K]
    [Invertible (L - C.transpose * ⅟K * C)]
    [Invertible (Matrix.fromBlocks K C C.transpose L)] :
    (⅟(Matrix.fromBlocks K C C.transpose L)).toBlocks₂₂ =
      ⅟(L - C.transpose * ⅟K * C) := by
  have hBlock := Matrix.invOf_fromBlocks₁₁_eq K C C.transpose L
  have hBottom := congrArg Matrix.toBlocks₂₂ hBlock
  simpa only [Matrix.toBlocks_fromBlocks₂₂] using hBottom

end ProSto.Gaussian
