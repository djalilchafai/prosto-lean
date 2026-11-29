import ProSto.Gaussian.SourceRegressionBlockInverseDeterminant

/-!
# Schur-complement footnote: invertibility in the symmetric positive cone

Source: `ch-gaussiennes.tex` v2, footnote at lines 792–797: "La matrice
carrée `S` est appelée complément de Schur de `K` dans la matrice par blocs
`Γ`. La matrice `Γ` est (symétrique positive) inversible ssi `K` et son
complément de Schur `S` dans `Γ` le sont."

Here `Γ = [[K, C], [Cᵀ, L]]` and `S = L - Cᵀ K⁻¹ C`. Two readings are
formalized:

* the invertibility reading for a symmetric positive (semidefinite) `Γ`:
  `Γ` invertible ⇔ `K` and `S` invertible — this is the existing endpoint
  `source_regression_schur_invertibility` (re-exported below as part of the
  bundle). Since `S` is defined through `K⁻¹`, the right-hand side requires
  `IsUnit K` explicitly, so Lean's junk inverse never makes it true when `K`
  is singular;
* the parenthetical "symétrique positive inversible" reading: `Γ` is symmetric
  positive definite ⇔ `K` and `S` are symmetric positive definite. No
  symmetry or positivity of `Γ` is assumed in this equivalence.

The positivity hypothesis in the first reading cannot be dropped for the
direction `Γ` invertible ⇒ `K` invertible (e.g. `Γ = [[0,1],[1,0]]`).
-/

open Matrix
namespace ProSto.Gaussian

variable {p q : Type*} [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]

/-- Footnote lines 794–796, "symétrique positive inversible" reading: the
block matrix is positive definite iff `K` and its Schur complement are. -/
theorem census_schur_posDef_iff (K : Matrix p p ℝ) (C : Matrix p q ℝ) (L : Matrix q q ℝ) :
    (fromBlocks K C C.transpose L).PosDef ↔
      K.PosDef ∧ (L - C.transpose * K⁻¹ * C).PosDef := by
  have hCt : Cᴴ = C.transpose := conjTranspose_eq_transpose_of_trivial C
  constructor
  · intro hp
    have hK : K.PosDef := by
      have hh := hp.submatrix
        (show Function.Injective (Sum.inl : p → p ⊕ q) from Sum.inl_injective)
      have he : (fromBlocks K C C.transpose L).submatrix Sum.inl Sum.inl = K := by
        ext i j; simp
      rwa [he] at hh
    have hS := ((source_regression_schur_invertibility K C L hp.posSemidef).mp hp.isUnit).2
    let := hK.isUnit.invertible
    have hpsd := (PosDef.fromBlocks₁₁ C L hK).mp (by rw [hCt]; exact hp.posSemidef)
    rw [hCt] at hpsd
    exact ⟨hK, hpsd.posDef_iff_isUnit.mpr hS⟩
  · rintro ⟨hK, hS⟩
    let := hK.isUnit.invertible
    have hpsd : (fromBlocks K C C.transpose L).PosSemidef := by
      have h := (PosDef.fromBlocks₁₁ C L hK).mpr (by rw [hCt]; exact hS.posSemidef)
      rwa [hCt] at h
    exact hpsd.posDef_iff_isUnit.mpr
      ((source_regression_schur_invertibility K C L hpsd).mpr ⟨hK.isUnit, hS.isUnit⟩)

/-- Footnote lines 794–796, bundled: for a symmetric positive semidefinite
block matrix `Γ`, (i) `Γ` invertible ⇔ `K` and `S` invertible
(existing endpoint), and (ii) `Γ` positive definite ⇔ `K` and `S` positive
definite. -/
theorem census_schur_footnote (K : Matrix p p ℝ) (C : Matrix p q ℝ) (L : Matrix q q ℝ)
    (hΓ : (fromBlocks K C C.transpose L).PosSemidef) :
    (IsUnit (fromBlocks K C C.transpose L) ↔
        IsUnit K ∧ IsUnit (L - C.transpose * K⁻¹ * C)) ∧
      ((fromBlocks K C C.transpose L).PosDef ↔
        K.PosDef ∧ (L - C.transpose * K⁻¹ * C).PosDef) :=
  ⟨source_regression_schur_invertibility K C L hΓ, census_schur_posDef_iff K C L⟩

end ProSto.Gaussian
