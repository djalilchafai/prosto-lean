import ProSto.Gaussian.GaussianIsotropicCanonicalProduct

/-! Literal isotropic product and nondegenerate density, with the source
scale σ rather than a variance parameter. The product includes σ=0. -/
open MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section
namespace ProSto.Gaussian

def gaussianIsotropicDensity (n : ℕ) (σ : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.exp (-‖x‖^2/(2*σ^2))/(Real.sqrt (2*Real.pi*σ^2))^n

theorem gaussianIsotropic_product (n : ℕ) (σ : ℝ) (hσ : 0≤σ) :
    multivariateGaussian 0 (σ^2 • (1 : Matrix (Fin n) (Fin n) ℝ))=
      (Measure.pi (fun _ : Fin n => gaussianReal 0 ⟨σ^2,sq_nonneg σ⟩)).map (WithLp.toLp 2) :=
  gaussianIsotropic_canonical_product n ⟨σ^2,sq_nonneg σ⟩

theorem gaussianIsotropic_density (n : ℕ) (σ : ℝ) (hσ : 0<σ) :
    multivariateGaussian 0 (σ^2 • (1 : Matrix (Fin n) (Fin n) ℝ))=
      volume.withDensity (fun x => ENNReal.ofReal (gaussianIsotropicDensity n σ x)) := by
  let v : ℝ≥0 := ⟨σ^2,sq_nonneg σ⟩
  have hv : v≠0 := by
    intro he
    have hh := congrArg (fun w : ℝ≥0 => (w:ℝ)) he
    change σ^2=0 at hh
    nlinarith
  change multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) ((v:ℝ) • 1)=_
  rw [gaussianIsotropic_canonical_product n v,maxwellGaussianProductEuclidean_density n v hv]
  congr 1
  funext x
  congr 1
  change ((Real.sqrt (2*Real.pi*σ^2))⁻¹)^n * Real.exp (-‖x‖^2/(2*σ^2))=gaussianIsotropicDensity n σ x
  simp only [gaussianIsotropicDensity,inv_pow,div_eq_mul_inv]
  exact mul_comm _ _

theorem gaussianIsotropic_zero_variance (n : ℕ) :
    multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) 0=Measure.dirac 0 := by
  have hp := gaussianIsotropic_canonical_product n 0
  simpa only [NNReal.coe_zero,zero_smul,maxwellGaussianProductEuclidean_zero] using hp

end ProSto.Gaussian
