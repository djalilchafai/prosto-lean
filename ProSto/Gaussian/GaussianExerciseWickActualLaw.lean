import ProSto.Gaussian.WickFullSourceTheorem

/-! Actual centered N(0,K) law and actual covariance for exovg.tex:51–64.
Only positive semidefiniteness is needed; singular and zero matrices remain valid. -/
open MeasureTheory ProbabilityTheory
noncomputable section
namespace ProSto.Gaussian

theorem gaussianExerciseWick_actual_mean
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {d : ℕ}
    {X : Ω → EuclideanSpace ℝ (Fin d)} {K : Matrix (Fin d) (Fin d) ℝ}
    (hX : HasLaw X (multivariateGaussian 0 K) μ) : (∫ ω, X ω ∂μ) = 0 := by
  calc
    (∫ ω, X ω ∂μ) = ∫ x, x ∂multivariateGaussian 0 K := hX.integral_comp (f := id) (by fun_prop)
    _ = 0 := integral_id_multivariateGaussian

theorem gaussianExerciseWick_actual_covariance
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {d : ℕ}
    {X : Ω → EuclideanSpace ℝ (Fin d)} {K : Matrix (Fin d) (Fin d) ℝ}
    (hK : K.PosSemidef) (hX : HasLaw X (multivariateGaussian 0 K) μ) :
    gaussianCovarianceMatrix (μ.map X) = K := by
  rw [hX.map_eq]
  ext i j
  rw [gaussianCovarianceMatrix_entry,covariance_eval_multivariateGaussian hK]

end ProSto.Gaussian
