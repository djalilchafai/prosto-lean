import ProSto.Gaussian.ConditionalRegressionResidualLaw

/-!
# Translation to the noncentered Gaussian regression formula

Source: `ch-gaussiennes.tex:696–731,750`. Center the source vector by
translation, apply the centered regression theorem, and translate its
conditional mean back. The conditioning sigma algebra is unchanged by a
constant translation of `X`.
-/

open MeasureTheory ProbabilityTheory

set_option linter.style.haveILetI false

namespace ProSto.Gaussian

@[simp] theorem regression_matrix_identity_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : EuclideanSpace ℝ ι) : matrixEuclideanMap (1 : Matrix ι ι ℝ) x = x := by
  apply WithLp.ofLp_injective
  simp

/-- Translation of a conditioning random vector preserves its sigma algebra. -/
theorem regression_comap_sub_const {Ω E : Type*} [MeasurableSpace E]
    [AddCommGroup E] [MeasurableAdd E] (X : Ω → E) (a : E) :
    MeasurableSpace.comap (fun ω => X ω - a) inferInstance =
      MeasurableSpace.comap X inferInstance := by
  have h := (MeasurableEquiv.addRight (-a)).measurableEmbedding.comap_eq
  calc
    MeasurableSpace.comap (fun ω => X ω - a) inferInstance =
        MeasurableSpace.comap X
          (MeasurableSpace.comap (MeasurableEquiv.addRight (-a)) inferInstance) := by
      rw [MeasurableSpace.comap_comp]
      simp only [Function.comp_def, sub_eq_add_neg, MeasurableEquiv.coe_addRight]
    _ = _ := by rw [h]

/-- Centering the canonical source vector gives precisely the centered
Gaussian law with the same covariance. -/
theorem regressionCanonical_centered_source_law
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p q : ℕ}
    (Z : Ω → EuclideanSpace ℝ (Fin p ⊕ Fin q))
    (m : EuclideanSpace ℝ (Fin p ⊕ Fin q))
    (Γ : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ) (hΓ : Γ.PosSemidef)
    (hLaw : HasLaw Z (multivariateGaussian m Γ) P) :
    HasLaw (fun ω => Z ω - m) (multivariateGaussian 0 Γ) P := by
  have h := vgcov_affine_canonical_law Z m.ofLp Γ hΓ hLaw
    (1 : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ) (-m)
  refine ⟨hLaw.aemeasurable.sub_const m, ?_⟩
  simpa [sub_eq_add_neg, add_comm] using h

/-- The full noncentered conditional-mean formula in the source's original
conditioning and response coordinates. -/
theorem regressionCanonical_condExp
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p q : ℕ}
    (Z : Ω → EuclideanSpace ℝ (Fin p ⊕ Fin q)) (hMeasZ : Measurable Z)
    (m : EuclideanSpace ℝ (Fin p ⊕ Fin q))
    (K : Matrix (Fin p) (Fin p) ℝ)
    (C : Matrix (Fin p) (Fin q) ℝ) (L : Matrix (Fin q) (Fin q) ℝ)
    (hΓ : (Matrix.fromBlocks K C C.transpose L).PosSemidef)
    (hK : IsUnit K.det)
    (hLaw : HasLaw Z (multivariateGaussian m (Matrix.fromBlocks K C C.transpose L)) P) :
    P[regressionSourceY Z | MeasurableSpace.comap (regressionSourceX Z) inferInstance] =ᵐ[P]
      fun ω => (EuclideanSpace.sumEquivProd m).2 +
        regressionCoefficient C K⁻¹ (regressionSourceX Z ω - (EuclideanSpace.sumEquivProd m).1) := by
  haveI : IsProbabilityMeasure P := hLaw.hasGaussianLaw.isProbabilityMeasure
  let Zc := fun ω => Z ω - m
  let X := regressionSourceX Z
  let Y := regressionSourceY Z
  let mx := (EuclideanSpace.sumEquivProd m).1
  let my := (EuclideanSpace.sumEquivProd m).2
  have hXc : regressionSourceX Zc = fun ω => X ω - mx := by
    funext ω
    exact congrArg Prod.fst (EuclideanSpace.sumEquivProd.map_sub (Z ω) m)
  have hYc : regressionSourceY Zc = fun ω => Y ω - my := by
    funext ω
    exact congrArg Prod.snd (EuclideanSpace.sumEquivProd.map_sub (Z ω) m)
  have hCentered := regressionCanonical_centered_condExp Zc (hMeasZ.sub_const m)
    K C L hΓ hK (regressionCanonical_centered_source_law Z m _ hΓ hLaw)
  rw [hXc, hYc, regression_comap_sub_const] at hCentered
  have hXMeas : Measurable X := by
    exact ((ContinuousLinearMap.fst ℝ _ _).comp
      (EuclideanSpace.sumEquivProd :
        EuclideanSpace ℝ (Fin p ⊕ Fin q) ≃L[ℝ]
          EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)).toContinuousLinearMap).measurable.comp hMeasZ
  have hYint : Integrable Y P :=
    (hLaw.hasGaussianLaw.map ((ContinuousLinearMap.snd ℝ _ _).comp
      (EuclideanSpace.sumEquivProd :
        EuclideanSpace ℝ (Fin p ⊕ Fin q) ≃L[ℝ]
          EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)).toContinuousLinearMap)).integrable
  have hSub := condExp_sub hYint (integrable_const my)
    (MeasurableSpace.comap X inferInstance)
  have hConst := condExp_const (μ := P) hXMeas.comap_le my
  change P[Y | MeasurableSpace.comap X inferInstance] =ᵐ[P] _
  filter_upwards [hCentered, hSub] with ω hc hs
  change P[Y - (fun _ => my) | MeasurableSpace.comap X inferInstance] ω = _ at hc
  rw [hs] at hc
  change P[Y | MeasurableSpace.comap X inferInstance] ω -
    P[(fun _ => my) | MeasurableSpace.comap X inferInstance] ω = _ at hc
  rw [hConst] at hc
  exact (sub_eq_iff_eq_add.mp hc).trans (add_comm _ _)

end ProSto.Gaussian
