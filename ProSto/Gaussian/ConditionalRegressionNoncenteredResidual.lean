import ProSto.Gaussian.ConditionalRegressionTranslation

/-!
# Gaussian regression residual in the noncentered case

Source: `ch-gaussiennes.tex:715–731,750,766–775`. Centering the two source
blocks transports both the Schur-complement residual law and independence.
The conditioning block is translated back after applying independence.
-/

open MeasureTheory ProbabilityTheory

namespace ProSto.Gaussian

/-- The centered residual for a noncentered source vector. -/
noncomputable def regressionNoncenteredResidual {Ω : Type*} {p q : ℕ}
    (Z : Ω → EuclideanSpace ℝ (Fin p ⊕ Fin q))
    (m : EuclideanSpace ℝ (Fin p ⊕ Fin q))
    (C : Matrix (Fin p) (Fin q) ℝ) (Kinv : Matrix (Fin p) (Fin p) ℝ) :
    Ω → EuclideanSpace ℝ (Fin q) :=
  fun ω => regressionSourceY Z ω - (EuclideanSpace.sumEquivProd m).2 -
    regressionCoefficient C Kinv (regressionSourceX Z ω - (EuclideanSpace.sumEquivProd m).1)

/-- The two residual conclusions in item (ii), with the original noncentered
source law, actual inverse and possibly singular Schur complement. -/
theorem regressionCanonical_noncentered_residual
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p q : ℕ}
    (Z : Ω → EuclideanSpace ℝ (Fin p ⊕ Fin q))
    (m : EuclideanSpace ℝ (Fin p ⊕ Fin q))
    (K : Matrix (Fin p) (Fin p) ℝ)
    (C : Matrix (Fin p) (Fin q) ℝ) (L : Matrix (Fin q) (Fin q) ℝ)
    (hΓ : (Matrix.fromBlocks K C C.transpose L).PosSemidef)
    (hK : IsUnit K.det)
    (hLaw : HasLaw Z (multivariateGaussian m (Matrix.fromBlocks K C C.transpose L)) P) :
    P.map (regressionNoncenteredResidual Z m C K⁻¹) =
        multivariateGaussian 0 (L - C.transpose * K⁻¹ * C) ∧
      IndepFun (regressionNoncenteredResidual Z m C K⁻¹) (regressionSourceX Z) P := by
  let Zc := fun ω => Z ω - m
  have hLawC := regressionCanonical_centered_source_law Z m _ hΓ hLaw
  have hXc : regressionSourceX Zc = fun ω =>
      regressionSourceX Z ω - (EuclideanSpace.sumEquivProd m).1 := by
    funext ω
    exact congrArg Prod.fst (EuclideanSpace.sumEquivProd.map_sub (Z ω) m)
  have hYc : regressionSourceY Zc = fun ω =>
      regressionSourceY Z ω - (EuclideanSpace.sumEquivProd m).2 := by
    funext ω
    exact congrArg Prod.snd (EuclideanSpace.sumEquivProd.map_sub (Z ω) m)
  have hResidual : (fun ω => regressionSourceY Zc ω -
      regressionCoefficient C K⁻¹ (regressionSourceX Zc ω)) =
      regressionNoncenteredResidual Z m C K⁻¹ := by
    rw [hXc, hYc]
    rfl
  constructor
  · have h := regressionCanonical_centered_residual_law Zc K C L hΓ hK hLawC
    rw [hResidual] at h
    exact h
  · have h := regressionCanonical_centered_residual_independent Zc K C L hΓ hK hLawC
    rw [hResidual, hXc] at h
    have hShift := h.comp measurable_id
      (measurable_id.add_const (EuclideanSpace.sumEquivProd m).1)
    simpa only [Function.comp_def, id_eq, sub_add_cancel] using hShift

end ProSto.Gaussian
