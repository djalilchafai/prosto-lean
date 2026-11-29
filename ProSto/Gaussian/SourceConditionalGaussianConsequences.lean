import ProSto.Gaussian.SourceConditionalGaussianAffineMean
import ProSto.Gaussian.ConditionalRegressionAssembly

/-! The two numbered consequences in French lines 725–731, for the actual
conditional expectation and residual of the original joint Gaussian vector. -/

open MeasureTheory ProbabilityTheory

namespace ProSto.Gaussian

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {p q : ℕ}
    (Z : Ω → EuclideanSpace ℝ (Fin p ⊕ Fin q)) (hm : Measurable Z)
    (hg : HasGaussianLaw Z P) (hK : IsUnit (gaussianCovarianceMatrix (P.map Z)).toBlocks₁₁.det)

include hm hg hK

/-- The actual conditional expectation is Gaussian, with the stated affine
version on the original probability space. -/
theorem source_gaussian_conditional_expectation_law :
    let X := regressionSourceX Z
    let Y := regressionSourceY Z
    let Γ := gaussianCovarianceMatrix (P.map Z)
    let ce := P[Y | MeasurableSpace.comap X inferInstance]
    HasGaussianLaw ce P ∧
      ∃ a : EuclideanSpace ℝ (Fin p) →ᵃ[ℝ] EuclideanSpace ℝ (Fin q),
        (∀ x, a x = (∫ ω, Y ω ∂P) + regressionCoefficient Γ.toBlocks₁₂ Γ.toBlocks₁₁⁻¹
          (x - ∫ ω, X ω ∂P)) ∧ (ce =ᵐ[P] fun ω => a (X ω)) := by
  obtain ⟨a, ha, _, hce⟩ := source_conditional_gaussian_affine_mean P Z hm hg hK
  refine ⟨?_, a, ha, hce⟩
  let X := regressionSourceX Z
  let Y := regressionSourceY Z
  let Γ := gaussianCovarianceMatrix (P.map Z)
  let A := regressionCoefficient Γ.toBlocks₁₂ Γ.toBlocks₁₁⁻¹
  let mx := ∫ ω, X ω ∂P
  let my := ∫ ω, Y ω ∂P
  have hX : HasGaussianLaw X P :=
    hg.map ((ContinuousLinearMap.fst ℝ _ _).comp EuclideanSpace.sumEquivProd.toContinuousLinearMap)
  apply (affine_image_hasGaussianLaw hX A (my - A mx)).congr
  filter_upwards [hce] with ω hω
  rw [hω, ha]
  change my - A mx + A (X ω) = my + A (X ω - mx)
  rw [map_sub]
  abel

/-- Subtracting the actual conditional expectation gives a residual with
the stated centered Gaussian law, independent of the conditioning block. -/
theorem source_gaussian_conditional_residual_law :
    let X := regressionSourceX Z
    let Y := regressionSourceY Z
    let Γ := gaussianCovarianceMatrix (P.map Z)
    let S := Γ.toBlocks₂₂ - Γ.toBlocks₁₂.transpose * Γ.toBlocks₁₁⁻¹ * Γ.toBlocks₁₂
    let ce := P[Y | MeasurableSpace.comap X inferInstance]
    let ε := fun ω => Y ω - ce ω
    (∀ ω, Y ω = ce ω + ε ω) ∧ HasLaw ε (multivariateGaussian 0 S) P ∧ IndepFun ε X P := by
  let Γ := gaussianCovarianceMatrix (P.map Z)
  let m := ∫ ω, Z ω ∂P
  let ce := P[regressionSourceY Z | MeasurableSpace.comap (regressionSourceX Z) inferInstance]
  let R := regressionNoncenteredResidual Z m Γ.toBlocks₁₂ Γ.toBlocks₁₁⁻¹
  have hpos := gaussianCovarianceMatrix_posSemidef (P.map Z)
  have hblocks : Matrix.fromBlocks Γ.toBlocks₁₁ Γ.toBlocks₁₂ Γ.toBlocks₁₂.transpose Γ.toBlocks₂₂ = Γ := by
    rw [show Γ.toBlocks₁₂.transpose = Γ.toBlocks₂₁ from by
      ext i j
      exact hpos.isHermitian.apply (.inr i) (.inl j), Matrix.fromBlocks_toBlocks]
  let : IsGaussian (P.map Z) := hg.isGaussian_map
  have hparam := gaussianScalarTests_characteristic (gaussianScalarTests_of_isGaussian (P.map Z))
  rw [integral_map hm.aemeasurable (by fun_prop)] at hparam
  have hLaw : HasLaw Z (multivariateGaussian m Γ) P :=
    ⟨hm.aemeasurable, gaussianCharacteristic_canonicalLaw hparam⟩
  obtain ⟨_, _, hres, hi, hdec⟩ := regressionCanonical_consequences Z hm m Γ.toBlocks₁₁
    Γ.toBlocks₁₂ Γ.toBlocks₂₂ (by rw [hblocks]; exact hpos) hK (by rw [hblocks]; exact hLaw)
  have he : R =ᵐ[P] fun ω => regressionSourceY Z ω - ce ω := by
    filter_upwards [hdec] with ω hω
    change regressionSourceY Z ω = ce ω + R ω at hω
    rw [hω]
    abel
  have hR : Measurable R := by
    unfold R regressionNoncenteredResidual regressionSourceX regressionSourceY
    fun_prop
  have hresLaw : HasLaw R _ P := ⟨hR.aemeasurable, hres⟩
  exact ⟨fun ω => by dsimp; abel, hresLaw.congr he.symm, hi.congr he .rfl⟩

end ProSto.Gaussian
