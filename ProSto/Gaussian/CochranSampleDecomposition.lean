import ProSto.Gaussian.CochranSampleProjectionGeometry
import ProSto.Gaussian.CochranSubspaceDecomposition

/-!
# The sample-mean/residual orthogonal decomposition

Source: `ch-gaussiennes.tex:354–358`. The sample space splits into the constant
line `ℝ 1ₙ` and its orthogonal complement. These are the two subspaces to which
the preceding Cochran entry-point is applied.
-/

namespace ProSto.Gaussian

noncomputable def cochranSampleSubspaces (n : ℕ) : Bool →
    Submodule ℝ (EuclideanSpace ℝ (Fin n))
  | false => cochranMeanSubspace n
  | true => (cochranMeanSubspace n)ᗮ

/-- The constant line and its orthogonal complement form an orthogonal
family. -/
theorem cochran_sampleSubspaces_orthogonalFamily
    (n : ℕ) :
    OrthogonalFamily ℝ (fun b => cochranSampleSubspaces n b)
      (fun b => (cochranSampleSubspaces n b).subtypeₗᵢ) := by
  intro i j hij x y
  cases i with
  | false =>
      cases j with
      | false => exact (hij rfl).elim
      | true =>
          change inner ℝ (x : EuclideanSpace ℝ (Fin n))
            (y : EuclideanSpace ℝ (Fin n)) = 0
          exact (Submodule.mem_orthogonal (cochranMeanSubspace n) y).mp
            y.2 x x.2
  | true =>
      cases j with
      | false =>
          change inner ℝ (x : EuclideanSpace ℝ (Fin n))
            (y : EuclideanSpace ℝ (Fin n)) = 0
          have h := (Submodule.mem_orthogonal (cochranMeanSubspace n) x).mp
            x.2 y y.2
          exact (inner_eq_zero_symm).mp h
      | true => exact (hij rfl).elim

/-- The two sample subspaces span the ambient space, by the orthogonal
projection decomposition of a finite-dimensional inner product space. -/
theorem cochran_sampleSubspaces_iSup_eq_top {n : ℕ} :
    iSup (cochranSampleSubspaces n) = ⊤ := by
  rw [iSup_bool_eq]
  change (cochranMeanSubspace n)ᗮ ⊔ cochranMeanSubspace n = ⊤
  rw [sup_comm]
  exact Submodule.sup_orthogonal_of_hasOrthogonalProjection
    (K := cochranMeanSubspace n)

end ProSto.Gaussian
