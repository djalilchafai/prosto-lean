import ProSto.Gaussian.GaussianIsotropicCanonicalProduct
import ProSto.Gaussian.GaussianIsotropicLawCharacterization

/-! Exact original Gaussian parameters are recovered from actual means and
coordinate covariances. Covariance PSD is the original Gaussian-law premise;
centering and scalar covariance are conclusions, not additional hypotheses. -/
open MeasureTheory ProbabilityTheory
open scoped NNReal MatrixOrder
noncomputable section
namespace ProSto.Gaussian

theorem gaussianIsotropic_parameters_of_product {n : ℕ}
    (m : EuclideanSpace ℝ (Fin n)) (K : Matrix (Fin n) (Fin n) ℝ) (hK : K.PosSemidef)
    (v : ℝ≥0) (hLaw : multivariateGaussian m K=maxwellGaussianProductEuclidean n v) :
    m=0 ∧ K=(v:ℝ) • 1 := by
  rw [← gaussianIsotropic_canonical_product n v] at hLaw
  constructor
  · have hm := congrArg (fun ν : Measure (EuclideanSpace ℝ (Fin n)) => ∫ x, x ∂ν) hLaw
    simpa only [integral_id_multivariateGaussian] using hm
  · ext i j
    have hc := congrArg (fun ν : Measure (EuclideanSpace ℝ (Fin n)) =>
      covariance (fun x => x i) (fun x => x j) ν) hLaw
    simpa only [covariance_eval_multivariateGaussian hK,
      covariance_eval_multivariateGaussian (gaussianIsotropic_covariance_psd n v)] using hc

theorem gaussianIsotropic_canonical_invariant_iff {n : ℕ}
    (m : EuclideanSpace ℝ (Fin n)) (K : Matrix (Fin n) (Fin n) ℝ) (hK : K.PosSemidef) :
    (∀ U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
      (multivariateGaussian m K).map U=multivariateGaussian m K) ↔
      m=0 ∧ ∃ σ : ℝ, 0≤σ ∧ K=σ^2 • 1 := by
  constructor
  · intro hInv
    obtain ⟨v,hv⟩ := (gaussianIsotropic_invariant_iff_product n (multivariateGaussian m K)).mp hInv
    obtain ⟨hm,hcov⟩ := gaussianIsotropic_parameters_of_product m K hK v hv
    refine ⟨hm,Real.sqrt v,Real.sqrt_nonneg _,?_⟩
    exact hcov.trans (congrArg (fun a : ℝ => a • (1 : Matrix (Fin n) (Fin n) ℝ))
      (Real.sq_sqrt v.property).symm)
  · rintro ⟨rfl,σ,hσ,rfl⟩
    let v : ℝ≥0 := ⟨σ^2,sq_nonneg σ⟩
    have hp : multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (σ^2 • 1)=
        maxwellGaussianProductEuclidean n v := gaussianIsotropic_canonical_product n v
    rw [hp]
    exact maxwell_gaussian_product_invariant n v

end ProSto.Gaussian
