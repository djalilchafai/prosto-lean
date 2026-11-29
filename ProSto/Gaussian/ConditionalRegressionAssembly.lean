import ProSto.Gaussian.ConditionalRegressionNoncenteredResidual

/-!
# Both regression consequences from the original Gaussian source law

Source: `ch-gaussiennes.tex:723–731`, items (i) and (ii) of
`vecteursgaussiens-loi-cond`. Assemble the noncentered conditional-mean
formula, Gaussianity of that conditional mean, the residual's exact Gaussian
law, its independence of `X`, and the almost-sure response decomposition.
The conditional-distribution kernel statement and generalized inverse extension
are separate obligations.
-/

open MeasureTheory ProbabilityTheory

namespace ProSto.Gaussian

/-- The two displayed consequences of the Gaussian regression theorem, with
only the source Gaussian law and covariance invertibility as mathematical input. -/
theorem regressionCanonical_consequences
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p q : ℕ}
    (Z : Ω → EuclideanSpace ℝ (Fin p ⊕ Fin q)) (hMeasZ : Measurable Z)
    (m : EuclideanSpace ℝ (Fin p ⊕ Fin q))
    (K : Matrix (Fin p) (Fin p) ℝ)
    (C : Matrix (Fin p) (Fin q) ℝ) (L : Matrix (Fin q) (Fin q) ℝ)
    (hΓ : (Matrix.fromBlocks K C C.transpose L).PosSemidef)
    (hK : IsUnit K.det)
    (hLaw : HasLaw Z (multivariateGaussian m (Matrix.fromBlocks K C C.transpose L)) P) :
    let ce := P[regressionSourceY Z |
      MeasurableSpace.comap (regressionSourceX Z) inferInstance]
    let ε := regressionNoncenteredResidual Z m C K⁻¹
    (ce =ᵐ[P] fun ω => (EuclideanSpace.sumEquivProd m).2 +
      regressionCoefficient C K⁻¹ (regressionSourceX Z ω - (EuclideanSpace.sumEquivProd m).1)) ∧
    HasGaussianLaw ce P ∧
    P.map ε = multivariateGaussian 0 (L - C.transpose * K⁻¹ * C) ∧
    IndepFun ε (regressionSourceX Z) P ∧
    (regressionSourceY Z =ᵐ[P] fun ω => ce ω + ε ω) := by
  let B := regressionCoefficient C K⁻¹
  let Xclm : EuclideanSpace ℝ (Fin p ⊕ Fin q) →L[ℝ] EuclideanSpace ℝ (Fin p) :=
    (ContinuousLinearMap.fst ℝ _ _).comp
      (EuclideanSpace.sumEquivProd :
        EuclideanSpace ℝ (Fin p ⊕ Fin q) ≃L[ℝ]
          EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)).toContinuousLinearMap
  let A := B.comp Xclm
  let b := (EuclideanSpace.sumEquivProd m).2 - B ((EuclideanSpace.sumEquivProd m).1)
  have hCE := regressionCanonical_condExp Z hMeasZ m K C L hΓ hK hLaw
  have hAffine := affine_image_hasGaussianLaw hLaw.hasGaussianLaw A b
  have hExpr : (fun ω => b + A (Z ω)) =
      fun ω => (EuclideanSpace.sumEquivProd m).2 +
        B (regressionSourceX Z ω - (EuclideanSpace.sumEquivProd m).1) := by
    funext ω
    change (EuclideanSpace.sumEquivProd m).2 - B ((EuclideanSpace.sumEquivProd m).1) +
      B (regressionSourceX Z ω) = _
    rw [map_sub]
    abel
  have hGaussian : HasGaussianLaw
      (fun ω => (EuclideanSpace.sumEquivProd m).2 +
        B (regressionSourceX Z ω - (EuclideanSpace.sumEquivProd m).1)) P := by
    rw [← hExpr]
    exact hAffine
  have hResidual := regressionCanonical_noncentered_residual Z m K C L hΓ hK hLaw
  refine ⟨hCE, hGaussian.congr hCE.symm, hResidual.1, hResidual.2, ?_⟩
  filter_upwards [hCE] with ω hω
  rw [hω]
  unfold regressionNoncenteredResidual
  dsimp
  abel

end ProSto.Gaussian
