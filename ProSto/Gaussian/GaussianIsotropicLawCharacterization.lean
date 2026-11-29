import ProSto.Gaussian.GaussianIsotropicOrthogonal

/-! The converse for arbitrary Gaussian laws in every dimension. Maxwell's
product hypothesis and n≥2 are not assumed: the actual Gaussian characteristic
function and orthogonal transitivity supply the missing implication. -/
open MeasureTheory ProbabilityTheory InnerProductSpace
open scoped NNReal
noncomputable section
namespace ProSto.Gaussian

theorem gaussianIsotropic_invariant_iff_product (n : ℕ)
    (μ : Measure (EuclideanSpace ℝ (Fin n))) [IsGaussian μ] :
    (∀ U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n), μ.map U=μ) ↔
      ∃ v : ℝ≥0, μ=maxwellGaussianProductEuclidean n v := by
  constructor
  · intro hInv
    cases n with
    | zero =>
      refine ⟨0,?_⟩
      apply Measure.ext_of_charFun
      funext t
      have ht : t=0 := Subsingleton.elim _ _
      simp [ht]
    | succ n =>
      obtain ⟨e,he⟩ := exists_norm_eq (E := EuclideanSpace ℝ (Fin (n+1))) (by norm_num : (0:ℝ)≤1)
      let v : ℝ≥0 := ⟨covarianceBilin μ e e,covarianceBilin_self_nonneg e⟩
      refine ⟨v,?_⟩
      apply Measure.ext_of_charFun
      funext t
      rw [gaussianIsotropic_invariant_charFun_unit_ray μ hInv e he t,
        maxwellGaussianProductEuclidean_charFun]
      dsimp [v]
      push_cast
      rfl
  · rintro ⟨v,rfl⟩
    exact maxwell_gaussian_product_invariant n v

end ProSto.Gaussian
