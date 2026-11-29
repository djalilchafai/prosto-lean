import ProSto.Gaussian.CochranAffineProjectionFamily
import ProSto.Gaussian.CochranAffineProjectionLawFinN

/-!
# The component conclusions of Cochran's theorem

Source: `ch-gaussiennes.tex:329–342`. This assembles the source's affine
Gaussian image calculation, the joint-Gaussian zero-cross-covariance argument,
and the rank-indexed chi-square law. The hypotheses are expressed as
self-adjoint idempotents with pairwise zero products; a mutually orthogonal
direct-sum decomposition supplies exactly these projections.
-/

open MeasureTheory ProbabilityTheory

namespace ProSto.Gaussian

/-- For a finite family of pairwise orthogonal projections of a Gaussian with
isotropic covariance, the projected vectors are independent, have Gaussian
parameters `(Pₖm, σ²Pₖ)`, and their centered scaled squared norms have the
rank-indexed chi-square laws stated by Cochran's theorem.

The decomposition is represented source-faithfully by the projection
identities, including completeness (`∑ₖ Pₖ = I`). The componentwise
conclusions below also hold without completeness, but it is retained here to
match the theorem's direct-sum hypothesis. -/
theorem cochran_isotropic_projection_family
    (n : ℕ) {κ : Type*} [Fintype κ]
    (m : EuclideanSpace ℝ (Fin n)) (σ : ℝ) (hσ : 0 < σ)
    (P : κ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (d q : κ → ℕ)
    (hself : ∀ k, (P k).adjoint = P k)
    (hidempotent : ∀ k, (P k).comp (P k) = P k)
    (horth : ∀ i j, i ≠ j → (P i).comp (P j) = 0)
    (_hcomplete : ∀ x, ∑ k, P k x = x)
    (hrank : ∀ k, Module.finrank ℝ (LinearMap.range (P k).toLinearMap) = d k)
    (hsize : ∀ k, d k + q k = n) :
    iIndepFun (fun k x => P k x)
      (multivariateGaussian m (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))) ∧
    (∀ k, HasGaussianLaw (fun x : EuclideanSpace ℝ (Fin n) => P k x)
      (multivariateGaussian m (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)))) ∧
    (∀ k, (∫ y, y ∂(multivariateGaussian m
      (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))).map (P k)) = P k m) ∧
    (∀ k u v, covarianceBilin ((multivariateGaussian m
      (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))).map (P k)) u v =
        σ ^ 2 * inner ℝ u (P k v)) ∧
    (∀ k, (multivariateGaussian m
      (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))).map
        (fun x => ‖P k (x - m)‖ ^ 2 / σ ^ 2) = chiSquareLaw (d k)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact cochran_affine_projection_family_independent m σ P hself horth
  · intro k
    exact (cochran_affine_projection_parameters m σ (P k) (hself k)
      (hidempotent k)).1
  · intro k
    exact (cochran_affine_projection_parameters m σ (P k) (hself k)
      (hidempotent k)).2.1
  · intro k u v
    exact (cochran_affine_projection_parameters m σ (P k) (hself k)
      (hidempotent k)).2.2 u v
  · intro k
    exact multivariateGaussian_projection_centered_scaled_squaredNorm_law_of_finCongr
      (d k) (q k) n (hsize k) m σ hσ (P k) (hself k) (hidempotent k) (hrank k)

end ProSto.Gaussian
