import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Orthogonal decompositions give Cochran's projection hypotheses

Source: `ch-gaussiennes.tex:329–330`. Given a finite orthogonal direct-sum
decomposition of `ℝⁿ`, this bridge takes each subspace's orthogonal projection
and proves self-adjointness, idempotence, pairwise zero products, identity sum,
and the rank/complement dimension formulas used by the Cochran assembly.
-/

open scoped BigOperators

namespace ProSto.Gaussian

noncomputable def cochranSubspaceProjectionFamily
    {κ : Type*} [Fintype κ] {n : ℕ}
    (V : κ → Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    [∀ k, (V k).HasOrthogonalProjection] :
    κ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  fun k => (V k).starProjection

/-- The source's orthogonal direct-sum assumption supplies exactly the
projection and dimension data consumed by `cochran_isotropic_projection_family`.
The range dimension is the subspace dimension; its orthogonal complement gives
the complementary dimension in the ambient `Fin n` space. -/
theorem cochran_orthogonal_decomposition_projection_data
    {κ : Type*} [Fintype κ] [DecidableEq κ] {n : ℕ}
    (V : κ → Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    [∀ k, (V k).HasOrthogonalProjection]
    (hV : OrthogonalFamily ℝ (fun k => V k) fun k => (V k).subtypeₗᵢ)
    (hcomplete : iSup V = ⊤) :
    let P := cochranSubspaceProjectionFamily V
    (∀ k, (P k).adjoint = P k) ∧
    (∀ k, (P k).comp (P k) = P k) ∧
    (∀ i j, i ≠ j → (P i).comp (P j) = 0) ∧
    (∀ x, ∑ k, P k x = x) ∧
    (∀ k, Module.finrank ℝ (LinearMap.range (P k).toLinearMap) =
      Module.finrank ℝ (V k)) ∧
    (∀ k, Module.finrank ℝ (V k) + Module.finrank ℝ ((V k)ᗮ) = n) := by
  classical
  dsimp only
  let P := cochranSubspaceProjectionFamily V
  have hself (k : κ) : (P k).adjoint = P k := by
    symm
    apply (ContinuousLinearMap.eq_adjoint_iff (P k) (P k)).2
    intro x y
    exact Submodule.inner_starProjection_left_eq_right (V k) x y
  have hidem (k : κ) : (P k).comp (P k) = P k := by
    apply ContinuousLinearMap.ext
    intro x
    exact Submodule.starProjection_eq_self_iff.mpr
      ((V k).starProjection_apply_mem x)
  have horth (i j : κ) (hij : i ≠ j) : (P i).comp (P j) = 0 := by
    apply ContinuousLinearMap.ext
    intro x
    change (V i).starProjection ((V j).starProjection x) = 0
    apply (Submodule.starProjection_apply_eq_zero_iff (V i)).2
    rw [Submodule.mem_orthogonal]
    intro y hy
    exact hV hij ⟨y, hy⟩
      ⟨(V j).starProjection x, (V j).starProjection_apply_mem x⟩
  have hsum (x : EuclideanSpace ℝ (Fin n)) : ∑ k, P k x = x := by
    have hx : x ∈ iSup V := by rw [hcomplete]; exact Submodule.mem_top
    simpa [P, cochranSubspaceProjectionFamily] using
      hV.sum_projection_of_mem_iSup x hx
  have hrank (k : κ) :
      Module.finrank ℝ (LinearMap.range (P k).toLinearMap) = Module.finrank ℝ (V k) := by
    rw [show (P k).toLinearMap = (V k).starProjection.toLinearMap by rfl,
      Submodule.range_starProjection]
  have hdim (k : κ) :
      Module.finrank ℝ (V k) + Module.finrank ℝ ((V k)ᗮ) = n := by
    have h := Submodule.finrank_add_finrank_orthogonal (V k)
    simpa using h
  exact ⟨hself, hidem, horth, hsum, hrank, hdim⟩

end ProSto.Gaussian
