import ProSto.Gaussian.ConditionalRegressionKernel
import ProSto.Gaussian.GaussianVectorDefinition

/-! The affine conditional mean of the two original Gaussian coordinate
blocks, French lines 719, 722 and 725–727. -/

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

namespace ProSto.Gaussian

/-- A single affine map gives both the conditional kernel's mean at marginal-almost
every x and the conditional expectation on the original probability space. Its
parameters are the expectations of the original blocks and their covariance blocks. -/
theorem source_conditional_gaussian_affine_mean
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {p q : ℕ}
    (Z : Ω → EuclideanSpace ℝ (Fin p ⊕ Fin q)) (hm : Measurable Z)
    (hg : HasGaussianLaw Z P)
    (hK : IsUnit (gaussianCovarianceMatrix (P.map Z)).toBlocks₁₁.det) :
    let X := regressionSourceX Z
    let Y := regressionSourceY Z
    let Γ := gaussianCovarianceMatrix (P.map Z)
    ∃ a : EuclideanSpace ℝ (Fin p) →ᵃ[ℝ] EuclideanSpace ℝ (Fin q),
      (∀ x, a x = (∫ ω, Y ω ∂P) +
        regressionCoefficient Γ.toBlocks₁₂ Γ.toBlocks₁₁⁻¹ (x - ∫ ω, X ω ∂P)) ∧
      (∀ᵐ x ∂P.map X, (∫ y, y ∂condDistrib Y X P x) = a x) ∧
      P[Y | MeasurableSpace.comap X inferInstance] =ᵐ[P] fun ω => a (X ω) := by
  let Γ := gaussianCovarianceMatrix (P.map Z)
  let m := ∫ ω, Z ω ∂P
  let X := regressionSourceX Z
  let Y := regressionSourceY Z
  let A := regressionCoefficient Γ.toBlocks₁₂ Γ.toBlocks₁₁⁻¹
  let mx := ∫ ω, X ω ∂P
  let my := ∫ ω, Y ω ∂P
  let a := AffineMap.const ℝ (EuclideanSpace ℝ (Fin p)) (my - A mx) + A.toLinearMap.toAffineMap
  have ha (x) : a x = my + A (x - mx) := by
    change (my - A mx) + A x = my + A (x - mx)
    rw [map_sub]
    abel
  have hpos := gaussianCovarianceMatrix_posSemidef (P.map Z)
  have hblocks : Matrix.fromBlocks Γ.toBlocks₁₁ Γ.toBlocks₁₂ Γ.toBlocks₁₂.transpose Γ.toBlocks₂₂ = Γ := by
    rw [show Γ.toBlocks₁₂.transpose = Γ.toBlocks₂₁ from by
      ext i j
      exact hpos.isHermitian.apply (.inr i) (.inl j), Matrix.fromBlocks_toBlocks]
  let : IsGaussian (P.map Z) := hg.isGaussian_map
  have hparam := gaussianScalarTests_characteristic (gaussianScalarTests_of_isGaussian (P.map Z))
  rw [integral_map hm.aemeasurable (by fun_prop)] at hparam
  have hlaw : HasLaw Z (multivariateGaussian m Γ) P :=
    ⟨hm.aemeasurable, gaussianCharacteristic_canonicalLaw hparam⟩
  let e := (EuclideanSpace.sumEquivProd :
    EuclideanSpace ℝ (Fin p ⊕ Fin q) ≃L[ℝ] EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q))
  have hmx : (e m).1 = mx :=
    (((ContinuousLinearMap.fst ℝ _ _).comp e.toContinuousLinearMap).integral_comp_comm hg.integrable).symm
  have hmy : (e m).2 = my :=
    (((ContinuousLinearMap.snd ℝ _ _).comp e.toContinuousLinearMap).integral_comp_comm hg.integrable).symm
  have hk := regressionCanonical_condDistrib Z hm m Γ.toBlocks₁₁ Γ.toBlocks₁₂ Γ.toBlocks₂₂
    (by rw [hblocks]; exact hpos) hK (by rw [hblocks]; exact hlaw)
  have hce := regressionCanonical_condExp Z hm m Γ.toBlocks₁₁ Γ.toBlocks₁₂ Γ.toBlocks₂₂
    (by rw [hblocks]; exact hpos) hK (by rw [hblocks]; exact hlaw)
  refine ⟨a, ha, ?_, ?_⟩
  · filter_upwards [hk] with x hx
    rw [hx, integral_id_multivariateGaussian, ha, ← hmx, ← hmy]
  · filter_upwards [hce] with ω hω
    rw [hω, ha, ← hmx, ← hmy]

end ProSto.Gaussian
