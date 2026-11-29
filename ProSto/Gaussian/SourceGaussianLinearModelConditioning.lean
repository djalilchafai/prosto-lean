import ProSto.Gaussian.ConditionalRegressionKernel

/-! The introduction to conditional Gaussian block laws in linear models,
French lines 689–694. -/

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

namespace ProSto.Gaussian

/-- In a linear model with independent centered Gaussian noise, conditioning on
the predictor leaves an affine mean and the original noise covariance. -/
theorem gaussian_linear_model_conditional_law
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {p q : ℕ}
    (X : Ω → EuclideanSpace ℝ (Fin p)) (ε : Ω → EuclideanSpace ℝ (Fin q))
    (hmX : Measurable X) (hmε : Measurable ε) (hi : IndepFun X ε P)
    (A : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin q))
    (b : EuclideanSpace ℝ (Fin q)) (S : Matrix (Fin q) (Fin q) ℝ)
    (hS : S.PosSemidef) (hε : HasLaw ε (multivariateGaussian 0 S) P) :
    let Y := fun ω => (b + A (X ω)) + ε ω
    ∀ᵐ x ∂P.map X,
      condDistrib Y X P x = multivariateGaussian (b + A x) S ∧
      (∫ y, y ∂condDistrib Y X P x) = b + A x ∧
      ∀ i j, covariance (fun y => y i) (fun y => y j) (condDistrib Y X P x) = S i j := by
  let pred := fun x => b + A x
  have hm : Measurable pred := measurable_const.add A.measurable
  have h := condDistrib_eq_shiftKernel_of_independent_residual X ε
    (fun ω => pred (X ω) + ε ω) hmX hmε ((hm.comp hmX).add hmε) pred hm hi (fun _ => rfl)
  filter_upwards [h] with x hx
  rw [regressionShiftKernel_apply, hε.map_eq, regression_map_add_multivariateGaussian] at hx
  exact ⟨hx, hx ▸ integral_id_multivariateGaussian, hx ▸ covariance_eval_multivariateGaussian hS⟩

/-- For the two disjoint blocks in the following numbered theorem, give the
conditional law and its actual first and second centered moments at almost every
conditioning value. The response covariance may be singular. -/
theorem gaussian_block_conditional_law_and_moments
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {p q : ℕ}
    (Z : Ω → EuclideanSpace ℝ (Fin p ⊕ Fin q)) (hm : Measurable Z)
    (m : EuclideanSpace ℝ (Fin p ⊕ Fin q))
    (K : Matrix (Fin p) (Fin p) ℝ) (C : Matrix (Fin p) (Fin q) ℝ)
    (L : Matrix (Fin q) (Fin q) ℝ) (hΓ : (Matrix.fromBlocks K C C.transpose L).PosSemidef)
    (hK : IsUnit K.det)
    (hZ : HasLaw Z (multivariateGaussian m (Matrix.fromBlocks K C C.transpose L)) P) :
    let κ := condDistrib (regressionSourceY Z) (regressionSourceX Z) P
    let mean := fun x => (EuclideanSpace.sumEquivProd m).2 +
      regressionCoefficient C K⁻¹ (x - (EuclideanSpace.sumEquivProd m).1)
    let S := L - C.transpose * K⁻¹ * C
    ∀ᵐ x ∂P.map (regressionSourceX Z), κ x = multivariateGaussian (mean x) S ∧
      (∫ y, y ∂κ x) = mean x ∧
      ∀ i j, covariance (fun y => y i) (fun y => y j) (κ x) = S i j := by
  have hS := regressionCanonical_schur_posSemidef K C L hΓ hK
  filter_upwards [regressionCanonical_condDistrib Z hm m K C L hΓ hK hZ] with x hx
  exact ⟨hx, hx ▸ integral_id_multivariateGaussian, hx ▸ covariance_eval_multivariateGaussian hS⟩

end ProSto.Gaussian
