import ProSto.Gaussian.ConditionalRegressionAssembly
import Mathlib.Probability.Kernel.CondDistrib

/-!
# Conditional law from the independent regression residual

Source: `ch-gaussiennes.tex:696–731,766–775`, `vecteursgaussiens-loi-cond`.
The last step of the source proof turns the independent residual into the
conditional distribution, by uniqueness of disintegration.
-/

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

set_option linter.style.haveILetI false

namespace ProSto.Gaussian

/-- Shift a fixed noise law by a measurable predictor. -/
noncomputable def regressionShiftKernel
    {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    [Add F] [MeasurableAdd₂ F] (pred : E → F) (hp : Measurable pred)
    (ν : Measure F) : Kernel E F :=
  ((Kernel.deterministic pred hp) ×ₖ Kernel.const E ν).map (fun z => z.1 + z.2)

lemma regressionShiftKernel_apply
    {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    [Add F] [MeasurableAdd₂ F] (pred : E → F) (hp : Measurable pred)
    (ν : Measure F) [SFinite ν] (x : E) :
    regressionShiftKernel pred hp ν x = ν.map (fun r => pred x + r) := by
  rw [regressionShiftKernel, Kernel.map_apply _ (by fun_prop), Kernel.prod_apply,
    Kernel.deterministic_apply, Kernel.const_apply, Measure.dirac_prod,
    Measure.map_map (by fun_prop) measurable_prodMk_left]
  rfl

/-- Independent additive noise determines the conditional law of a response.
No factorization or conditional-law premise is used: the product law follows
from independence and the shifted kernel is verified by integration. -/
theorem condDistrib_eq_shiftKernel_of_independent_residual
    {Ω E F : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace F]
    [StandardBorelSpace F] [Nonempty F] [Add F] [MeasurableAdd₂ F]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (X : Ω → E) (R Y : Ω → F) (hX : Measurable X) (hR : Measurable R)
    (hY : Measurable Y) (pred : E → F) (hp : Measurable pred)
    (hInd : IndepFun X R P) (hdecomp : ∀ ω, Y ω = pred (X ω) + R ω) :
    condDistrib Y X P =ᵐ[P.map X] regressionShiftKernel pred hp (P.map R) := by
  haveI : IsProbabilityMeasure (P.map R) := Measure.isProbabilityMeasure_map_iff hR.aemeasurable |>.2 inferInstance
  haveI : IsMarkovKernel (regressionShiftKernel pred hp (P.map R)) := by
    unfold regressionShiftKernel
    exact Kernel.IsMarkovKernel.map _ (by fun_prop)
  apply condDistrib_ae_eq_of_measure_eq_compProd_of_measurable hX hY
  have hJoint := hInd.map_prod_eq_prod_map_map hX.aemeasurable hR.aemeasurable
  have hTransform : P.map (fun ω => (X ω, Y ω)) =
      ((P.map X).prod (P.map R)).map (fun z => (z.1, pred z.1 + z.2)) := by
    rw [← hJoint, Measure.map_map (by fun_prop) (hX.prodMk hR)]
    congr 1
    funext ω
    simp only [Function.comp_def, hdecomp]
  rw [hTransform]
  ext s hs
  rw [Measure.map_apply (by fun_prop) hs, Measure.prod_apply ((by fun_prop : Measurable (fun z : E × F => (z.1, pred z.1 + z.2))) hs),
    Measure.compProd_apply hs]
  congr 1
  funext x
  rw [regressionShiftKernel_apply, Measure.map_apply (by fun_prop) (measurable_prodMk_left hs)]
  rfl

/-- Translation of the centered canonical Gaussian law. -/
lemma regression_map_add_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    (multivariateGaussian 0 S).map (fun r => a + r) = multivariateGaussian a S := by
  rw [multivariateGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
  simp only [Function.comp_def, zero_add]
  rfl

/-- The conditional covariance is positive semidefinite, without an
invertibility assumption on that covariance. -/
theorem regressionCanonical_schur_posSemidef {p q : ℕ}
    (K : Matrix (Fin p) (Fin p) ℝ) (C : Matrix (Fin p) (Fin q) ℝ)
    (L : Matrix (Fin q) (Fin q) ℝ)
    (hΓ : (Matrix.fromBlocks K C C.transpose L).PosSemidef)
    (hK : IsUnit K.det) : (L - C.transpose * K⁻¹ * C).PosSemidef := by
  have h := hΓ.mul_mul_conjTranspose_same (regressionResidualMatrix C K⁻¹)
  rw [Matrix.conjTranspose_eq_transpose_of_trivial,
    regressionResidualMatrix_covariance K C L K⁻¹ (Matrix.nonsing_inv_mul K hK)] at h
  exact h

/-- The displayed conditional law in `vecteursgaussiens-loi-cond`, obtained
from the independent residual of the source proof. The Schur covariance may
be singular, and the conditioning block is the actual inverse of `K`. -/
theorem regressionCanonical_condDistrib
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p q : ℕ}
    (Z : Ω → EuclideanSpace ℝ (Fin p ⊕ Fin q)) (hMeasZ : Measurable Z)
    (m : EuclideanSpace ℝ (Fin p ⊕ Fin q))
    (K : Matrix (Fin p) (Fin p) ℝ)
    (C : Matrix (Fin p) (Fin q) ℝ) (L : Matrix (Fin q) (Fin q) ℝ)
    (hΓ : (Matrix.fromBlocks K C C.transpose L).PosSemidef)
    (hK : IsUnit K.det)
    (hLaw : HasLaw Z (multivariateGaussian m (Matrix.fromBlocks K C C.transpose L)) P) :
    letI : IsProbabilityMeasure P := hLaw.hasGaussianLaw.isProbabilityMeasure
    condDistrib (regressionSourceY Z) (regressionSourceX Z) P =ᵐ[P.map (regressionSourceX Z)]
      fun x => multivariateGaussian
        ((EuclideanSpace.sumEquivProd m).2 +
          regressionCoefficient C K⁻¹ (x - (EuclideanSpace.sumEquivProd m).1))
        (L - C.transpose * K⁻¹ * C) := by
  haveI : IsProbabilityMeasure P := hLaw.hasGaussianLaw.isProbabilityMeasure
  let pred := fun x => (EuclideanSpace.sumEquivProd m).2 +
    regressionCoefficient C K⁻¹ (x - (EuclideanSpace.sumEquivProd m).1)
  have hp : Measurable pred := by fun_prop
  have hX : Measurable (regressionSourceX Z) := by
    unfold regressionSourceX
    exact measurable_fst.comp (((EuclideanSpace.sumEquivProd :
      EuclideanSpace ℝ (Fin p ⊕ Fin q) ≃L[ℝ]
        EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)).continuous.measurable.comp hMeasZ))
  have hY : Measurable (regressionSourceY Z) := by
    unfold regressionSourceY
    exact measurable_snd.comp (((EuclideanSpace.sumEquivProd :
      EuclideanSpace ℝ (Fin p ⊕ Fin q) ≃L[ℝ]
        EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)).continuous.measurable.comp hMeasZ))
  have hR : Measurable (regressionNoncenteredResidual Z m C K⁻¹) := by
    unfold regressionNoncenteredResidual
    exact (hY.sub_const _).sub ((regressionCoefficient C K⁻¹).measurable.comp (hX.sub_const _))
  have hResidual := regressionCanonical_noncentered_residual Z m K C L hΓ hK hLaw
  have h := condDistrib_eq_shiftKernel_of_independent_residual
    (regressionSourceX Z) (regressionNoncenteredResidual Z m C K⁻¹)
    (regressionSourceY Z) hX hR hY pred hp hResidual.2.symm (by
      intro ω
      dsimp [pred, regressionNoncenteredResidual]
      abel)
  filter_upwards [h] with x hx
  rw [hx, regressionShiftKernel_apply, hResidual.1,
    regression_map_add_multivariateGaussian]

end ProSto.Gaussian
