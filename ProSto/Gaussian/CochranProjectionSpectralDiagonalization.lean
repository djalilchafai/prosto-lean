import ProSto.Gaussian.CochranDiagonalizationAssembly
import ProSto.Gaussian.CochranProjectionSpectrum

/-!
# Spectral diagonalization of an orthogonal projection

Source: `ch-gaussiennes.tex:338–342`. A symmetric idempotent has an
orthonormal eigenbasis, each eigenvalue is zero or one, and the eigenvalue-one
block has dimension equal to the range. The sorted eigenbasis therefore gives
the source diagonal `diag(1^d,0^q)` with `d=dim(range P)`.
-/

open MeasureTheory

namespace ProSto.Gaussian

/-- Mathlib's symmetric eigenbasis diagonalizes an orthogonal projection into
the source prefix matrix `diag(1^d,0^q)`, where `d` is the rank. The returned
isometry and diagonal operator are the exact inputs consumed by the
source-facing chi-square transport theorem. -/
theorem cochran_projection_spectral_diagonalization
    (d q : ℕ)
    (P : EuclideanSpace ℝ (Fin (d + q)) →L[ℝ]
      EuclideanSpace ℝ (Fin (d + q)))
    (hself : P.adjoint = P)
    (hidempotent : P.comp P = P)
    (hrank : Module.finrank ℝ (LinearMap.range P.toLinearMap) = d) :
    ∃ O : EuclideanSpace ℝ (Fin (d + q)) ≃ₗᵢ[ℝ]
        EuclideanSpace ℝ (Fin (d + q)),
      ∃ D : EuclideanSpace ℝ (Fin (d + q)) →L[ℝ]
          EuclideanSpace ℝ (Fin (d + q)),
        (∀ x, P x = O.symm (D (O x))) ∧
        (∀ x : EuclideanSpace ℝ (Fin (d + q)),
          D x = (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
            finSumFinEquiv.symm).symm
              (cochranDiagonalProjection
                ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
                  finSumFinEquiv.symm) x))) := by
  let E := EuclideanSpace ℝ (Fin (d + q))
  let T : E →ₗ[ℝ] E := P.toLinearMap
  have hT : T.IsSymmetric := by
    intro x y
    calc
      inner ℝ (P x) y = inner ℝ (P.adjoint x) y :=
        congrArg (fun A : E →L[ℝ] E => inner ℝ (A x) y) hself.symm
      _ = inner ℝ x (P y) := ContinuousLinearMap.adjoint_inner_left P y x
  have hIdem : T.comp T = T := by
    simpa [T] using congrArg (fun Q : E →L[ℝ] E => Q.toLinearMap) hidempotent
  have hn : Module.finrank ℝ E = d + q := by simp [E]
  have hEval : ∀ i : Fin (d + q),
      hT.eigenvalues hn i = 1 ↔ i.val < d := by
    intro i
    rw [cochran_symmetric_idempotent_eigenvalue_eq_one_iff_lt_rank
      T hT hIdem hn i, hrank]
  let b := hT.eigenvectorBasis hn
  let O : E ≃ₗᵢ[ℝ] E := b.repr
  let D : E →L[ℝ] E := O.toContinuousLinearMap.comp
    (P.comp O.symm.toContinuousLinearMap)
  let e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d ⊕ Fin q) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finSumFinEquiv.symm
  have hCoordinates (x : E) (i : Fin (d + q)) :
      D x i = hT.eigenvalues hn i * x i := by
    have h := hT.eigenvectorBasis_apply_self_apply hn (O.symm x) i
    simpa [D, O, b, T, E] using h
  have hDiagonal (x : E) : D x = (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
            finSumFinEquiv.symm).symm
              (cochranDiagonalProjection
                ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
                  finSumFinEquiv.symm) x)) := by
    apply e.injective
    rw [e.apply_symm_apply]
    ext z
    cases z with
    | inl i =>
        change D x (Fin.castAdd q i) = x (Fin.castAdd q i)
        have hi : hT.eigenvalues hn (Fin.castAdd q i) = 1 := by
          apply hEval (Fin.castAdd q i) |>.2
          simp
        rw [hCoordinates, hi]
        simp
    | inr j =>
        change D x (Fin.natAdd d j) = 0
        have hj : ¬ (Fin.natAdd d j).val < d := by simp
        have hz : hT.eigenvalues hn (Fin.natAdd d j) = 0 := by
          rcases cochran_symmetric_idempotent_eigenvalue_eq_zero_or_one
              T hT hIdem hn (Fin.natAdd d j) with hzero | hone
          · exact hzero
          · exact False.elim (hj ((hEval (Fin.natAdd d j)).1 hone))
        have hc := hCoordinates x (Fin.natAdd d j)
        rw [hz, zero_mul] at hc
        exact hc
  refine ⟨O, D, fun x => ?_, fun x => ?_⟩
  · simp [D, O]
  · exact hDiagonal x

end ProSto.Gaussian
