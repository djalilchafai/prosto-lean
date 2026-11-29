import ProSto.Gaussian.GaussianIsotropicOriginalLaw

/-! All mathematical clauses ch-gaussiennes.tex:259–267: isotropic canonical
Gaussian product, literal nondegenerate density, and equivalence with invariance
under every real orthogonal transformation. A real linear isometry equivalence
is exactly an orthogonal transformation of the Euclidean coordinate space.
The original Ω and X are retained. Zero variance, n=0 and n=1 are included. -/
open MeasureTheory ProbabilityTheory
noncomputable section
namespace ProSto.Gaussian

theorem gaussianIsotropic_full_source
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {n : ℕ} (X : Ω → EuclideanSpace ℝ (Fin n))
    (m : EuclideanSpace ℝ (Fin n)) (K : Matrix (Fin n) (Fin n) ℝ) (hK : K.PosSemidef)
    (hLaw : HasLaw X (multivariateGaussian m K) P) :
    (∀ σ : ℝ, 0≤σ → multivariateGaussian 0 (σ^2 • (1 : Matrix (Fin n) (Fin n) ℝ))=
      (Measure.pi (fun _ : Fin n => gaussianReal 0 ⟨σ^2,sq_nonneg σ⟩)).map (WithLp.toLp 2)) ∧
    (∀ σ : ℝ, 0<σ → multivariateGaussian 0 (σ^2 • (1 : Matrix (Fin n) (Fin n) ℝ))=
      volume.withDensity (fun x => ENNReal.ofReal (gaussianIsotropicDensity n σ x))) ∧
    ((∀ U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
      P.map (fun ω => U (X ω))=P.map X) ↔
      m=0 ∧ ∃ σ : ℝ, 0≤σ ∧ K=σ^2 • 1) ∧
    (∀ σ : ℝ, 0≤σ → m=0 → K=σ^2 • 1 →
      P.map X=(Measure.pi (fun _ : Fin n => gaussianReal 0 ⟨σ^2,sq_nonneg σ⟩)).map (WithLp.toLp 2) ∧
      (0<σ → P.map X=volume.withDensity (fun x => ENNReal.ofReal (gaussianIsotropicDensity n σ x))) ∧
      (σ=0 → P.map X=Measure.dirac 0)) := by
  refine ⟨gaussianIsotropic_product n,gaussianIsotropic_density n,
    gaussianIsotropic_original_invariant_iff P X m K hK hLaw,?_⟩
  intro σ hσ hm hcov
  subst m
  subst K
  have hh := gaussianIsotropic_original_isotropic P X σ hσ hLaw
  exact ⟨hh.1,hh.2.1,hh.2.2.2⟩

/-- The unique dimension0 model, stated explicitly rather than using a
positive-dimensional invariant-density argument on an empty sphere. -/
theorem gaussianIsotropic_dimension_zero
    (m : EuclideanSpace ℝ (Fin 0)) (K : Matrix (Fin 0) (Fin 0) ℝ) :
    m=0 ∧ K=0 ∧ multivariateGaussian m K=Measure.dirac 0 ∧
      ∀ U : EuclideanSpace ℝ (Fin 0) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 0),
        (multivariateGaussian m K).map U=multivariateGaussian m K := by
  have hm : m=0 := Subsingleton.elim _ _
  have hK : K=0 := Subsingleton.elim _ _
  refine ⟨hm,hK,?_,?_⟩
  · rw [hm,hK,gaussianIsotropic_zero_variance]
  · intro U
    rw [hm,hK,gaussianIsotropic_zero_variance]
    simp

end ProSto.Gaussian
