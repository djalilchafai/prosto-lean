import ProSto.Gaussian.GaussianIsotropicParameters
import ProSto.Gaussian.GaussianIsotropicDensity

/-! Literal original-space law statements: no replacement of the given
Gaussian vector by a canonical coordinate product is assumed. -/
open MeasureTheory ProbabilityTheory
noncomputable section
namespace ProSto.Gaussian

theorem gaussianIsotropic_original_invariant_iff
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {n : ℕ} (X : Ω → EuclideanSpace ℝ (Fin n))
    (m : EuclideanSpace ℝ (Fin n)) (K : Matrix (Fin n) (Fin n) ℝ) (hK : K.PosSemidef)
    (hLaw : HasLaw X (multivariateGaussian m K) P) :
    (∀ U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
      P.map (fun ω => U (X ω))=P.map X) ↔
      m=0 ∧ ∃ σ : ℝ, 0≤σ ∧ K=σ^2 • 1 := by
  have hm (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
      P.map (fun ω => U (X ω))=(multivariateGaussian m K).map U := by
    rw [← hLaw.map_eq]
    exact (U.continuous.measurable.aemeasurable.map_map_of_aemeasurable hLaw.aemeasurable).symm
  simpa only [hm,hLaw.map_eq] using gaussianIsotropic_canonical_invariant_iff m K hK

theorem gaussianIsotropic_original_isotropic
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {n : ℕ} (X : Ω → EuclideanSpace ℝ (Fin n)) (σ : ℝ) (hσ : 0≤σ)
    (hLaw : HasLaw X (multivariateGaussian 0 (σ^2 • (1 : Matrix (Fin n) (Fin n) ℝ))) P) :
    P.map X=(Measure.pi (fun _ : Fin n => gaussianReal 0 ⟨σ^2,sq_nonneg σ⟩)).map (WithLp.toLp 2) ∧
    (0<σ → P.map X=volume.withDensity (fun x => ENNReal.ofReal (gaussianIsotropicDensity n σ x))) ∧
    (∀ U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
      P.map (fun ω => U (X ω))=P.map X) ∧
    (σ=0 → P.map X=Measure.dirac 0) := by
  refine ⟨hLaw.map_eq.trans (gaussianIsotropic_product n σ hσ),
    fun hs => hLaw.map_eq.trans (gaussianIsotropic_density n σ hs),?_,?_⟩
  · exact (gaussianIsotropic_original_invariant_iff P X 0 (σ^2 • 1)
      (gaussianIsotropic_covariance_psd n ⟨σ^2,sq_nonneg σ⟩) hLaw).mpr ⟨rfl,σ,hσ,rfl⟩
  · intro hs
    subst σ
    have hh : P.map X=multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) 0 := by
      simpa using hLaw.map_eq
    exact hh.trans (gaussianIsotropic_zero_variance n)

end ProSto.Gaussian
