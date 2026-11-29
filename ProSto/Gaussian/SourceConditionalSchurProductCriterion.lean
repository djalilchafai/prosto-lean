import ProSto.Gaussian.ConditionalIndependenceSource
import ProSto.Gaussian.GaussianCovarianceMatrixConstruction

/-! The Gaussian version at every predictor value and the two equivalent
diagonality tests, French proof lines 853–857. -/
open MeasureTheory ProbabilityTheory Matrix
noncomputable section
namespace ProSto.Gaussian

/-- For a nonsingular joint Gaussian law, choose an actual conditional version
with Schur covariance at every x. Conditional independence is equivalent to
diagonality of S and hence of S⁻¹. -/
theorem source_conditional_schur_product_criterion
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p q : ℕ}
    (Z : Ω → EuclideanSpace ℝ (Fin p ⊕ Fin q)) (hm : Measurable Z)
    (m : EuclideanSpace ℝ (Fin p ⊕ Fin q)) (K : Matrix (Fin p) (Fin p) ℝ)
    (C : Matrix (Fin p) (Fin q) ℝ) (L : Matrix (Fin q) (Fin q) ℝ)
    (hΓ : (fromBlocks K C C.transpose L).PosSemidef)
    (hu : IsUnit (fromBlocks K C C.transpose L))
    (hZ : HasLaw Z (multivariateGaussian m (fromBlocks K C C.transpose L)) P) :
    let X := regressionSourceX Z
    let Y := regressionSourceY Z
    let S := L - C.transpose * K⁻¹ * C
    let pred := fun x => (EuclideanSpace.sumEquivProd m).2 +
      regressionCoefficient C K⁻¹ (x - (EuclideanSpace.sumEquivProd m).1)
    (∃ κ : Kernel (EuclideanSpace ℝ (Fin p)) (EuclideanSpace ℝ (Fin q)),
      IsMarkovKernel κ ∧ κ =ᵐ[P.map X] condDistrib Y X P ∧ ∀ x,
        κ x = multivariateGaussian (pred x) S ∧ gaussianCovarianceMatrix (κ x) = S ∧
        ((κ x).map (fun y i => y i) = Measure.pi (fun i => (κ x).map (fun y => y i)) ↔ S.IsDiag)) ∧
    ((∀ᵐ x ∂P.map X, iIndepFun (fun i (y : EuclideanSpace ℝ (Fin q)) => y i)
      (condDistrib Y X P x)) ↔ S.IsDiag) ∧ (S.IsDiag ↔ S⁻¹.IsDiag) := by
  let S := L - C.transpose * K⁻¹ * C
  let pred := fun x => (EuclideanSpace.sumEquivProd m).2 +
    regressionCoefficient C K⁻¹ (x - (EuclideanSpace.sumEquivProd m).1)
  obtain ⟨hK,hS,_,hd⟩ := covariance_precision_block_data K C L hΓ hu
  have hdet := (Matrix.isUnit_iff_isUnit_det K).mp hK
  have hpos : S.PosSemidef := regressionCanonical_schur_posSemidef K C L hΓ hdet
  have hpred : Measurable pred := by dsimp [pred]; fun_prop
  let κ := regressionShiftKernel pred hpred (multivariateGaussian 0 S)
  have hk (x) : κ x = multivariateGaussian (pred x) S :=
    (regressionShiftKernel_apply pred hpred (multivariateGaussian 0 S) x).trans
      (regression_map_add_multivariateGaussian (pred x) S)
  have hmark : IsMarkovKernel κ := by
    unfold κ regressionShiftKernel
    exact Kernel.IsMarkovKernel.map _ (by fun_prop)
  refine ⟨⟨κ,hmark,?_,?_⟩,
    (gaussian_conditional_independence_source Z hm m K C L hΓ hu hZ).trans hd.symm,
    matrix_isDiag_iff_inverse_isDiag S hS⟩
  · filter_upwards [regressionCanonical_condDistrib Z hm m K C L hΓ hdet hZ] with x hx
    exact (hk x).trans hx.symm
  · intro x
    refine ⟨hk x,?_,?_⟩
    · rw [hk x]
      ext i j
      rw [gaussianCovarianceMatrix_entry,covariance_eval_multivariateGaussian hpos]
    · rw [hk x,← euclidean_coordinate_independence_iff_product]
      exact (vgcov_source_coordinate_equivalences id (pred x) S hpos ⟨aemeasurable_id,Measure.map_id⟩).2.2

end ProSto.Gaussian
