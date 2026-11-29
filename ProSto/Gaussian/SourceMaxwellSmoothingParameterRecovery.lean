import ProSto.Gaussian.GaussianCovarianceMatrixConstruction
import ProSto.Gaussian.MaxwellOriginalLawRecovery

/-! Moment and covariance recovery and characteristic division at a fixed
scale in Maxwell's proof, `ch-gaussiennes.tex` lines 434–441. -/

open MeasureTheory ProbabilityTheory Matrix

namespace ProSto.Gaussian

/-- On the supplied probability space, one centered Gaussian regularization
suffices. The two matrices in the conclusion are the actual covariances
of the original and regularized variables, respectively. -/
theorem maxwell_smoothing_parameter_recovery {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X Z : Ω → EuclideanSpace ℝ (Fin n))
    (hX : AEMeasurable X P) (hZ : HasLaw Z (stdGaussian _) P) (hi : IndepFun X Z P)
    (ε : ℝ) (v : NNReal)
    (hS : HasLaw (fun ω => X ω + ε • Z ω) (multivariateGaussian 0 ((v : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))) P) :
    let S := fun ω => X ω + ε • Z ω
    let K := gaussianCovarianceMatrix (P.map X)
    let Kε := gaussianCovarianceMatrix (P.map S)
    MemLp S 2 P ∧ (∫ ω, S ω ∂P) = 0 ∧ MemLp Z 2 P ∧ (∫ ω, Z ω ∂P) = 0 ∧
    MemLp X 2 P ∧ (∫ ω, X ω ∂P) = 0 ∧ Kε = K + ε ^ 2 • 1 ∧
      (∀ t, charFun (P.map X) t =
        charFun (P.map S) t / charFun (P.map Z) (ε • t) ∧
        charFun (P.map X) t = Complex.exp
          (-(t.ofLp ⬝ᵥ (Kε - ε ^ 2 • 1) *ᵥ t.ofLp : ℝ) / 2 : ℂ)) ∧
      HasLaw X (multivariateGaussian 0 K) P := by
  let S := fun ω => X ω + ε • Z ω
  let K := gaussianCovarianceMatrix (P.map X)
  let Kε := gaussianCovarianceMatrix (P.map S)
  have hSL : MemLp S 2 P := hS.memLp IsGaussian.memLp_two_id
  have hZL : MemLp Z 2 P := hZ.memLp IsGaussian.memLp_two_id
  have hSm : (∫ ω, S ω ∂P) = 0 := hS.integral_eq.trans integral_id_multivariateGaussian
  have hZm : (∫ ω, Z ω ∂P) = 0 := hZ.integral_eq.trans integral_id_stdGaussian
  have hid (ω) : S ω = X ω + ε • Z ω := rfl
  have hXL := maxwell_smoothing_recovers_memLp_two X Z S ε hX.aestronglyMeasurable hSL hZL hid
  have hXm := maxwell_smoothing_recovers_centering X Z S ε hX.aestronglyMeasurable hSL hZL hSm hZm hid
  have hCov := maxwell_smoothing_covarianceBilin_eq_noise_identity X Z S ε hXL hZL
    hX hZ.aemeasurable hi hZ.map_eq hid
  have hK : Kε = K + ε ^ 2 • 1 := by
    ext i j
    let b := EuclideanSpace.basisFun (Fin n) ℝ
    have hc := hCov (b i) (b j)
    simp only [Kε, K, gaussianCovarianceMatrix, LinearMap.toMatrix₂_apply,
      ContinuousLinearMap.toBilinForm_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [b.inner_eq_ite] at hc
    simpa only [b, OrthonormalBasis.coe_toBasis, Matrix.one_apply] using hc
  have hSf : ∀ t, charFun (P.map S) t = Complex.exp (-covarianceBilin (P.map S) t t / 2) := by
    intro t
    rw [show P.map S = multivariateGaussian 0 ((v : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) from hS.map_eq, IsGaussian.charFun_eq']
    simp [integral_id_multivariateGaussian, neg_div]
  have hZf (t) : charFun (P.map Z) (ε • t) = Complex.exp (-ε ^ 2 * ‖t‖ ^ 2 / 2) := by
    rw [hZ.map_eq]
    exact maxwell_standard_noise_characteristic_function ε t
  obtain ⟨hChar, _⟩ := maxwell_smoothing_identifies_law_with_covariance X Z S hX
    hZ.aemeasurable hi ε (Filter.Eventually.of_forall hid) (covarianceBilin (P.map S))
    (fun t => by simpa only [real_inner_self_eq_norm_sq] using hCov t t) hSf hZf
  refine ⟨hSL, hSm, hZL, hZm, hXL, hXm, hK, ?_, ⟨hX, ?_⟩⟩
  · intro t
    constructor
    · rw [maxwell_smoothing_charFun_factorization_of_identity X Z S hX hZ.aemeasurable hi ε
        (Filter.Eventually.of_forall hid) t, mul_div_cancel_right₀]
      rw [hZf]
      exact Complex.exp_ne_zero _
    · change charFun (P.map X) t = Complex.exp (-(t.ofLp ⬝ᵥ (Kε - ε ^ 2 • 1) *ᵥ t.ofLp : ℝ) / 2 : ℂ)
      rw [hK, add_sub_cancel_right, hChar, gaussianCovarianceMatrix_bilinear]
  · apply Measure.ext_of_charFun
    funext t
    rw [hChar, gaussianCovarianceMatrix_bilinear,
      charFun_multivariateGaussian (gaussianCovarianceMatrix_posSemidef (P.map X))]
    simp [neg_div]

end ProSto.Gaussian
