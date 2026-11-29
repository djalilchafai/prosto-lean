import ProSto.Gaussian.ConditionalRegressionKernel
import ProSto.Gaussian.GaussianVectorDefinition

/-! The conditional Gaussian distribution with its original covariance blocks,
French lines 697–723. -/

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

namespace ProSto.Gaussian

/-- Rectangular covariance block of the original vector observations. -/
noncomputable def sourceGaussianCovarianceBlock {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {p q : ℕ} (X : Ω → EuclideanSpace ℝ (Fin p))
    (Y : Ω → EuclideanSpace ℝ (Fin q)) : Matrix (Fin p) (Fin q) ℝ :=
  fun i j => covariance (fun ω => X ω i) (fun ω => Y ω j) P

/-- For a jointly Gaussian pair, the actual conditional kernel at marginal-almost
every x is the specified Gaussian measure. Its covariance matrix is exactly the
constant Schur complement, which can be singular. -/
theorem source_conditional_gaussian_schur_law
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {p q : ℕ}
    (X : Ω → EuclideanSpace ℝ (Fin p)) (Y : Ω → EuclideanSpace ℝ (Fin q))
    (hmX : Measurable X) (hmY : Measurable Y) (hg : HasGaussianLaw (fun ω => (X ω, Y ω)) P)
    (hinv : IsUnit (sourceGaussianCovarianceBlock P X X).det) :
    let K := sourceGaussianCovarianceBlock P X X
    let C := sourceGaussianCovarianceBlock P X Y
    let L := sourceGaussianCovarianceBlock P Y Y
    let S := L - C.transpose * K⁻¹ * C
    let mean := fun x => (∫ ω, Y ω ∂P) + regressionCoefficient C K⁻¹ (x - ∫ ω, X ω ∂P)
    S.PosSemidef ∧ ∀ᵐ x ∂P.map X, condDistrib Y X P x = multivariateGaussian (mean x) S ∧
      gaussianCovarianceMatrix (condDistrib Y X P x) = S := by
  let K := sourceGaussianCovarianceBlock P X X
  let C := sourceGaussianCovarianceBlock P X Y
  let L := sourceGaussianCovarianceBlock P Y Y
  let e := (EuclideanSpace.sumEquivProd :
    EuclideanSpace ℝ (Fin p ⊕ Fin q) ≃L[ℝ] EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q))
  let Z := fun ω => e.symm (X ω, Y ω)
  let m := ∫ ω, Z ω ∂P
  have hm : Measurable Z := e.symm.continuous.measurable.comp (hmX.prodMk hmY)
  have hZ : HasGaussianLaw Z P := hg.map e.symm.toContinuousLinearMap
  let : IsGaussian (P.map Z) := hZ.isGaussian_map
  let Γ := gaussianCovarianceMatrix (P.map Z)
  have hentry (i j) : Γ i j = covariance (fun ω => Z ω i) (fun ω => Z ω j) P := by
    apply (gaussianCovarianceMatrix_entry (P.map Z) i j).trans
    exact covariance_map (by fun_prop) (by fun_prop) hm.aemeasurable
  have hblock : Matrix.fromBlocks K C C.transpose L = Γ := by
    ext i j
    rw [hentry]
    cases i <;> cases j
    · rfl
    · rfl
    · exact covariance_comm _ _
    · rfl
  have hΓ : (Matrix.fromBlocks K C C.transpose L).PosSemidef := by
    rw [hblock]
    exact gaussianCovarianceMatrix_posSemidef _
  have hparam := gaussianScalarTests_characteristic (gaussianScalarTests_of_isGaussian (P.map Z))
  rw [integral_map hm.aemeasurable (by fun_prop)] at hparam
  have hlaw : HasLaw Z (multivariateGaussian m (Matrix.fromBlocks K C C.transpose L)) P := by
    rw [hblock]
    exact ⟨hm.aemeasurable, gaussianCharacteristic_canonicalLaw hparam⟩
  have hx : regressionSourceX Z = X := by
    funext ω
    exact congrArg Prod.fst (e.apply_symm_apply (X ω, Y ω))
  have hy : regressionSourceY Z = Y := by
    funext ω
    exact congrArg Prod.snd (e.apply_symm_apply (X ω, Y ω))
  have hmx : (e m).1 = ∫ ω, X ω ∂P := hx ▸
    (((ContinuousLinearMap.fst ℝ _ _).comp e.toContinuousLinearMap).integral_comp_comm hZ.integrable).symm
  have hmy : (e m).2 = ∫ ω, Y ω ∂P := hy ▸
    (((ContinuousLinearMap.snd ℝ _ _).comp e.toContinuousLinearMap).integral_comp_comm hZ.integrable).symm
  have hS := regressionCanonical_schur_posSemidef K C L hΓ hinv
  have hd := regressionCanonical_condDistrib Z hm m K C L hΓ hinv hlaw
  rw [hx, hy] at hd
  refine ⟨hS, ?_⟩
  filter_upwards [hd] with x h
  rw [← hmx, ← hmy]
  refine ⟨h, ?_⟩
  rw [h]
  ext i j
  rw [gaussianCovarianceMatrix_entry, covariance_eval_multivariateGaussian hS]

end ProSto.Gaussian
