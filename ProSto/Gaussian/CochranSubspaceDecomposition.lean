import ProSto.Gaussian.CochranSubspaceProjectionBridge
import ProSto.Gaussian.CochranTheoremAssembly

/-!
# Cochran's theorem from an orthogonal subspace decomposition

Source: `ch-gaussiennes.tex:329–342`. This is the source-facing entry point:
start with an orthogonal family of subspaces spanning `ℝⁿ`, use their
orthogonal projections, and apply the already audited affine projection-family
assembly. The output records projected-vector independence and Gaussian
parameters, plus the studentized chi-square law for each subspace dimension.
-/

open MeasureTheory ProbabilityTheory

namespace ProSto.Gaussian

/-- Cochran's component conclusions for a finite orthogonal decomposition of
`ℝⁿ` and an isotropic multivariate Gaussian. Projection, rank, complement, and
sum-to-identity hypotheses are derived from the subspaces rather than assumed
as unrelated operators. -/
theorem cochran_from_orthogonal_subspace_decomposition
    {κ : Type*} [Fintype κ] [DecidableEq κ] (n : ℕ)
    (V : κ → Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (hV : OrthogonalFamily ℝ (fun k => V k) fun k => (V k).subtypeₗᵢ)
    (hcomplete : iSup V = ⊤)
    (m : EuclideanSpace ℝ (Fin n)) (σ : ℝ) (hσ : 0 < σ) :
    iIndepFun (fun k x => (V k).starProjection x)
      (multivariateGaussian m (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))) ∧
    (∀ k, HasGaussianLaw (fun x : EuclideanSpace ℝ (Fin n) => (V k).starProjection x)
      (multivariateGaussian m (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)))) ∧
    (∀ k, (∫ y, y ∂(multivariateGaussian m
      (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))).map (V k).starProjection) =
        (V k).starProjection m) ∧
    (∀ k u v, covarianceBilin ((multivariateGaussian m
      (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))).map (V k).starProjection) u v =
        σ ^ 2 * inner ℝ u ((V k).starProjection v)) ∧
    (∀ k, (multivariateGaussian m
      (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))).map
        (fun x => ‖(V k).starProjection (x - m)‖ ^ 2 / σ ^ 2) =
          chiSquareLaw (Module.finrank ℝ (V k))) := by
  let P := cochranSubspaceProjectionFamily V
  let d : κ → ℕ := fun k => Module.finrank ℝ (V k)
  let q : κ → ℕ := fun k => Module.finrank ℝ ((V k)ᗮ)
  have hdata := cochran_orthogonal_decomposition_projection_data V hV hcomplete
  rcases hdata with ⟨hself, hidempotent, horth, hsum, hrank, hsize⟩
  have hresult := cochran_isotropic_projection_family n m σ hσ P d q
    hself hidempotent horth hsum (by simpa [d] using hrank) (by simpa [d, q] using hsize)
  simpa [P, d, q, cochranSubspaceProjectionFamily] using hresult

end ProSto.Gaussian
