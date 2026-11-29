import ProSto.Gaussian.MaxwellSmoothingCovarianceBilin
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-! The independent-addition proof of the convolution assertion of
`ch-gaussiennes.tex` lines 472–475, whose proof at line 535 says
“Calcul immédiat.” -/

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal

namespace ProSto.Gaussian

/-- Independent centered Gaussian observations have Gaussian sum. Its mean
vanishes and its covariance is the sum of the marginal covariance forms. -/
theorem heat_independent_sum_parameters {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (s t : ℝ≥0) {X Y : Ω → EuclideanSpace ℝ (Fin n)}
    (hX : HasLaw X (multivariateGaussian 0 ((s : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))) P)
    (hY : HasLaw Y (multivariateGaussian 0 ((t : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))) P)
    (hXY : IndepFun X Y P) :
    (∫ ω, X ω + Y ω ∂P) = 0 ∧
    (∀ u v, covarianceBilin (P.map (X + Y)) u v =
      covarianceBilin (P.map X) u v + covarianceBilin (P.map Y) u v) ∧
    HasLaw (X + Y) (multivariateGaussian 0
      (((s + t : ℝ≥0) : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))) P := by
  have := hX.isProbabilityMeasure
  have hx := hX.hasGaussianLaw
  have hy := hY.hasGaussianLaw
  have hsum := iIndepFun.hasGaussianLaw_add hx hy hXY
  have hmean : (∫ ω, X ω + Y ω ∂P) = 0 := by
    rw [integral_add hx.integrable hy.integrable, hX.integral_eq, hY.integral_eq]
    simp
  have hcov (u v : EuclideanSpace ℝ (Fin n)) : covarianceBilin (P.map (X + Y)) u v =
      covarianceBilin (P.map X) u v + covarianceBilin (P.map Y) u v := by
    simpa only [one_smul, one_pow, one_mul, Pi.add_def] using
      maxwell_covarianceBilin_add_independent X Y 1 hx.memLp_two hy.memLp_two
        hX.aemeasurable hY.aemeasurable hXY u v
  refine ⟨hmean, hcov, hsum.aemeasurable, ?_⟩
  have := hsum.isGaussian_map
  apply IsGaussian.ext
  · rw [integral_map hsum.aemeasurable (by fun_prop), integral_id_multivariateGaussian']
    exact hmean
  · have hpsd (a : ℝ≥0) : ((a : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef :=
      Matrix.PosSemidef.one.smul a.property
    ext u v
    rw [hcov, hX.map_eq, hY.map_eq, covarianceBilin_multivariateGaussian (hpsd s),
      covarianceBilin_multivariateGaussian (hpsd t), covarianceBilin_multivariateGaussian (hpsd (s+t))]
    simp [add_smul, add_mulVec, dotProduct_add]

/-- On the product of the two heat laws, addition has both the convolution
law and the Gaussian law computed from the independent coordinates. The
zero-time Gaussian is the convolution identity. -/
theorem heat_semigroup_from_product_addition (n : ℕ) (s t : ℝ≥0) :
    let μ := fun a : ℝ≥0 => multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
      ((a : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))
    let Q := (μ s).prod (μ t)
    Q.map (fun z => z.1 + z.2) = μ (s+t) ∧ μ s ∗ μ t = μ (s+t) ∧ μ 0 = Measure.dirac 0 := by
  intro μ Q
  have hX : HasLaw Prod.fst (μ s) Q := measurePreserving_fst.hasLaw
  have hY : HasLaw Prod.snd (μ t) Q := measurePreserving_snd.hasLaw
  have hXY : IndepFun Prod.fst Prod.snd Q := indepFun_prod measurable_id measurable_id
  have hsum := (heat_independent_sum_parameters s t hX hY hXY).2.2
  refine ⟨hsum.map_eq, (hXY.hasLaw_add hX hY).map_eq.symm.trans hsum.map_eq, ?_⟩
  simp [μ, multivariateGaussian]

end ProSto.Gaussian
