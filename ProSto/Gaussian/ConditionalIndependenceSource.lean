import ProSto.Gaussian.ConditionalPrecisionMatrix
import ProSto.Gaussian.ConditionalRegressionKernel
import ProSto.Gaussian.VgcovSourceIndependence

/-!
# Conditional Gaussian independence and the precision matrix

Source: `ch-gaussiennes.tex:vg-indep-cond`, statement and Schur-complement
proof. The conditional law is the actual `condDistrib` on the original
sample space. Invertibility is imposed only on the full covariance.
-/
open MeasureTheory ProbabilityTheory
noncomputable section
namespace ProSto.Gaussian

/-- Source conditional independence, with the actual conditional laws.
The sole nonsingularity hypothesis concerns the full covariance Γ. -/
theorem gaussian_conditional_independence_source
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p q : ℕ}
    (Z : Ω → EuclideanSpace ℝ (Fin p ⊕ Fin q)) (hMeasZ : Measurable Z)
    (m : EuclideanSpace ℝ (Fin p ⊕ Fin q))
    (K : Matrix (Fin p) (Fin p) ℝ)
    (C : Matrix (Fin p) (Fin q) ℝ) (L : Matrix (Fin q) (Fin q) ℝ)
    (hΓ : (Matrix.fromBlocks K C C.transpose L).PosSemidef)
    (hunit : IsUnit (Matrix.fromBlocks K C C.transpose L))
    (hLaw : HasLaw Z (multivariateGaussian m (Matrix.fromBlocks K C C.transpose L)) P) :
    letI : IsProbabilityMeasure P := hLaw.hasGaussianLaw.isProbabilityMeasure
    (∀ᵐ x ∂P.map (regressionSourceX Z),
      iIndepFun (fun i (y : EuclideanSpace ℝ (Fin q)) => y i)
        (condDistrib (regressionSourceY Z) (regressionSourceX Z) P x)) ↔
      ((Matrix.fromBlocks K C C.transpose L)⁻¹).toBlocks₂₂.IsDiag := by
  let : IsProbabilityMeasure P := hLaw.hasGaussianLaw.isProbabilityMeasure
  obtain ⟨huK, huS, _, hdiag⟩ := covariance_precision_block_data K C L hΓ hunit
  have hKdet : IsUnit K.det := (Matrix.isUnit_iff_isUnit_det K).mp huK
  have hS := regressionCanonical_schur_posSemidef K C L hΓ hKdet
  have hc := regressionCanonical_condDistrib Z hMeasZ m K C L hΓ hKdet hLaw
  let pred := fun x => (EuclideanSpace.sumEquivProd m).2 +
    regressionCoefficient C K⁻¹ (x - (EuclideanSpace.sumEquivProd m).1)
  have hpoint (x : EuclideanSpace ℝ (Fin p)) :
      iIndepFun (fun i (y : EuclideanSpace ℝ (Fin q)) => y i)
        (multivariateGaussian (pred x) (L - C.transpose * K⁻¹ * C)) ↔
      (L - C.transpose * K⁻¹ * C).IsDiag := by
    exact (vgcov_source_coordinate_equivalences
      (fun y : EuclideanSpace ℝ (Fin q) => y) (pred x)
      (L - C.transpose * K⁻¹ * C) hS (by exact ⟨aemeasurable_id, Measure.map_id⟩)).2.2
  constructor
  · intro hind
    obtain ⟨x, hi, heq⟩ := (hind.and hc).exists
    rw [heq] at hi
    exact hdiag.mp ((hpoint x).mp hi)
  · intro hd
    filter_upwards [hc] with x hx
    rw [hx]
    exact (hpoint x).mpr (hdiag.mpr hd)

/-- Independence of coordinates is literally the product-of-marginals law. -/
theorem euclidean_coordinate_independence_iff_product
    {n : Type*} [Fintype n] (μ : Measure (EuclideanSpace ℝ n))
    [IsProbabilityMeasure μ] :
    iIndepFun (fun i (y : EuclideanSpace ℝ n) => y i) μ ↔
      μ.map (fun y i => y i) = Measure.pi (fun i => μ.map (fun y => y i)) := by
  exact iIndepFun_iff_map_fun_eq_pi_map (fun i => by fun_prop)

/-- The source definition using product conditional laws, with the actual
conditional kernel and the actual full precision matrix. -/
theorem gaussian_conditional_product_law_iff_precision_diagonal
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p q : ℕ}
    (Z : Ω → EuclideanSpace ℝ (Fin p ⊕ Fin q)) (hMeasZ : Measurable Z)
    (m : EuclideanSpace ℝ (Fin p ⊕ Fin q))
    (K : Matrix (Fin p) (Fin p) ℝ)
    (C : Matrix (Fin p) (Fin q) ℝ) (L : Matrix (Fin q) (Fin q) ℝ)
    (hΓ : (Matrix.fromBlocks K C C.transpose L).PosSemidef)
    (hunit : IsUnit (Matrix.fromBlocks K C C.transpose L))
    (hLaw : HasLaw Z (multivariateGaussian m (Matrix.fromBlocks K C C.transpose L)) P) :
    letI : IsProbabilityMeasure P := hLaw.hasGaussianLaw.isProbabilityMeasure
    (∀ᵐ x ∂P.map (regressionSourceX Z),
      (condDistrib (regressionSourceY Z) (regressionSourceX Z) P x).map
        (fun y i => y i) =
        Measure.pi (fun i => (condDistrib (regressionSourceY Z) (regressionSourceX Z) P x).map
          (fun y => y i))) ↔
      ((Matrix.fromBlocks K C C.transpose L)⁻¹).toBlocks₂₂.IsDiag := by
  let : IsProbabilityMeasure P := hLaw.hasGaussianLaw.isProbabilityMeasure
  rw [← gaussian_conditional_independence_source Z hMeasZ m K C L hΓ hunit hLaw]
  exact Filter.eventually_congr (Filter.Eventually.of_forall (fun x =>
    (euclidean_coordinate_independence_iff_product
      (condDistrib (regressionSourceY Z) (regressionSourceX Z) P x)).symm))

end ProSto.Gaussian
