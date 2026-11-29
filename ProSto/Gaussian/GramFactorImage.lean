import Mathlib

/-!
# Equality of the images of a Gram factor and its Gram matrix

Source: `ch-gaussiennes.tex`, passage from the degenerate Gaussian support to
`Im(A) = Im(K)`, lines 248–249. For real symmetric positive semidefinite `A`
and `K = A Aᵀ`, this module proves equality of the column spaces. The proof
uses the course's Gram identity and the rank equality for a matrix times its
transpose; it does not formalize the density formula or a change of variables.
-/

namespace ProSto.Gaussian

/-- If `A` is real positive semidefinite and `K = A Aᵀ`, then the column spaces
of `A` and `K` coincide, as asserted in `ch-gaussiennes.tex:248–249`. -/
theorem gram_image_eq {n : ℕ} (A K : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.PosSemidef) (hK : K = A * A.transpose) :
    LinearMap.range (Matrix.toLin' A) = LinearMap.range (Matrix.toLin' K) := by
  have hsym : A.transpose = A := by
    have h := hA.isHermitian.eq
    simpa using h
  have hK' : K = A * A := by rw [hK, hsym]
  have hle : LinearMap.range (Matrix.toLin' K) ≤ LinearMap.range (Matrix.toLin' A) := by
    rintro y ⟨x, rfl⟩
    refine ⟨A.mulVec x, ?_⟩
    change A.mulVec (A.mulVec x) = K.mulVec x
    rw [hK']
    rw [Matrix.mulVec_mulVec]
  have hrank : K.rank = A.rank := by
    rw [hK, Matrix.rank_self_mul_transpose]
  rw [Matrix.range_toLin', Matrix.range_toLin'] at hle ⊢
  symm
  apply Submodule.eq_of_le_of_finrank_eq hle
  rw [← Matrix.rank_eq_finrank_span_cols, ← Matrix.rank_eq_finrank_span_cols, hrank]

end ProSto.Gaussian
