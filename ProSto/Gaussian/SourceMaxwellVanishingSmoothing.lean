import ProSto.Gaussian.MaxwellOriginalLawRecovery
import ProSto.Gaussian.SourceVectorCovarianceMatrixMoments
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-! The alternative limit argument in Maxwell's proof, French Gaussian
chapter, lines 441–446. -/

open MeasureTheory ProbabilityTheory Filter Matrix
open scoped Topology

namespace ProSto.Gaussian

private theorem rawSecondMoment_eq_covariance_of_centered {n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μ]
    (hL : MemLp id 2 μ) (hm : (∫ x, x ∂μ) = 0) :
    sourceVectorRawSecondMomentMatrix μ = gaussianCovarianceMatrix μ := by
  rw [source_vector_covarianceMatrix_eq_rawSecondMoment_sub_meanOuter μ hL]
  have hz : sourceVectorMeanOuterMatrix μ = 0 := by
    ext i j
    simp [sourceVectorMeanOuterMatrix, sourceVectorMean, hm]
  rw [hz, sub_zero]

/-- The limit is through all positive real noise scales. The second moment
limit is for the actual raw mixed-coordinate moments. Uniqueness of limits
of characteristic functions identifies the Gaussian law of X. -/
theorem maxwell_vanishing_smoothing_limit {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X Z : Ω → EuclideanSpace ℝ (Fin n))
    (hX : AEMeasurable X P) (hZ : HasLaw Z (stdGaussian _) P) (hi : IndepFun X Z P)
    (v : ℝ → NNReal)
    (hS : ∀ r, 0 < r → HasLaw (fun ω => X ω + r • Z ω)
      (multivariateGaussian 0 ((v r : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))) P) :
    let S := fun (r : ℝ) ω => X ω + r • Z ω
    (∀ r t, charFun (P.map (S r)) t = charFun (P.map X) t * charFun (P.map Z) (r • t)) ∧
    (∀ t, Tendsto (fun r => charFun (P.map (S r)) t) (𝓝[>] 0) (𝓝 (charFun (P.map X) t))) ∧
    TendstoInDistribution S (𝓝[>] 0) X (fun _ => P) P ∧
    Tendsto (fun r => ∫ ω, S r ω ∂P) (𝓝[>] 0) (𝓝 (∫ ω, X ω ∂P)) ∧
    (∀ i j, Tendsto (fun r => sourceVectorRawSecondMomentMatrix (P.map (S r)) i j) (𝓝[>] 0)
      (𝓝 (sourceVectorRawSecondMomentMatrix (P.map X) i j))) ∧
    HasLaw X (multivariateGaussian 0 (gaussianCovarianceMatrix (P.map X))) P := by
  let S := fun (r : ℝ) ω => X ω + r • Z ω
  have hmS (r : ℝ) : AEMeasurable (S r) P := hX.add (hZ.aemeasurable.const_smul r)
  have hZL := hZ.memLp IsGaussian.memLp_two_id
  have hL (r : ℝ) (hr : 0 < r) : MemLp (S r) 2 P := (hS r hr).memLp IsGaussian.memLp_two_id
  have hm (r : ℝ) (hr : 0 < r) : (∫ ω, S r ω ∂P) = 0 :=
    (hS r hr).integral_eq.trans integral_id_multivariateGaussian
  have hXL := maxwell_smoothing_recovers_memLp_two X Z (S 1) 1 hX.aestronglyMeasurable
    (hL 1 zero_lt_one) hZL (fun _ => rfl)
  have hXm := maxwell_smoothing_recovers_centering X Z (S 1) 1 hX.aestronglyMeasurable
    (hL 1 zero_lt_one) hZL (hm 1 zero_lt_one) (hZ.integral_eq.trans integral_id_stdGaussian)
    (fun _ => rfl)
  have hCov (r : ℝ) := maxwell_smoothing_covarianceBilin_eq_noise_identity X Z (S r) r hXL hZL
    hX hZ.aemeasurable hi hZ.map_eq (fun _ => rfl)
  have hfac (r : ℝ) (t) := maxwell_smoothing_charFun_factorization_of_identity X Z (S r)
    hX hZ.aemeasurable hi r (Filter.Eventually.of_forall fun _ => rfl) t
  have hpos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  have hchar (t) : Tendsto (fun r => charFun (P.map (S r)) t) (𝓝[>] 0)
      (𝓝 (charFun (P.map X) t)) := by
    have hc : Continuous (fun r : ℝ => charFun (P.map X) t *
        Complex.exp (-r ^ 2 * ‖t‖ ^ 2 / 2)) :=
      continuous_const.mul (Complex.continuous_exp.comp
        (((Complex.continuous_ofReal.pow 2).neg.mul continuous_const).div_const 2))
    have he r : charFun (P.map (S r)) t = charFun (P.map X) t *
        Complex.exp (-r ^ 2 * ‖t‖ ^ 2 / 2) := by
      rw [hfac, hZ.map_eq, maxwell_standard_noise_characteristic_function]
    refine Tendsto.congr (fun r => (he r).symm) ?_
    simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hXlaw : HasLaw X (P.map X) P := ⟨hX, rfl⟩
  have : IsProbabilityMeasure (P.map X) := ⟨by rw [Measure.map_apply_of_aemeasurable hX MeasurableSet.univ]; simp⟩
  have hXraw := rawSecondMoment_eq_covariance_of_centered (P.map X)
    ((memLp_map_measure_iff aestronglyMeasurable_id hX).2 hXL)
    (hXlaw.integral_eq.symm.trans hXm)
  refine ⟨hfac, hchar, ?_, ?_, ?_, ⟨hX, ?_⟩⟩
  · apply tendstoInDistribution_of_ae_tendsto hmS hX
    filter_upwards with ω
    have hc : Continuous (fun r : ℝ => X ω + r • Z ω) := by fun_prop
    simpa [S] using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  · rw [hXm]
    exact tendsto_const_nhds.congr' (hpos.mono fun r hr => (hm r hr).symm)
  · intro i j
    let b := EuclideanSpace.basisFun (Fin n) ℝ
    let C := covarianceBilin (P.map X) (b i) (b j)
    have hc : Continuous (fun r : ℝ => C + r ^ 2 * inner ℝ (b i) (b j)) := by fun_prop
    have hbase : sourceVectorRawSecondMomentMatrix (P.map X) i j = C := by
      rw [hXraw, gaussianCovarianceMatrix, LinearMap.toMatrix₂_apply]
      rfl
    rw [hbase]
    apply (show Tendsto (fun r : ℝ => C + r ^ 2 * inner ℝ (b i) (b j)) (𝓝[>] 0) (𝓝 C) by
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))).congr'
    filter_upwards [hpos] with r hr
    rw [(hS r hr).map_eq]
    rw [rawSecondMoment_eq_covariance_of_centered _ IsGaussian.memLp_two_id integral_id_multivariateGaussian,
      gaussianCovarianceMatrix, LinearMap.toMatrix₂_apply]
    have hv := hCov r (b i) (b j)
    rw [show P.map (S r) = _ from (hS r hr).map_eq] at hv
    exact hv.symm
  · apply Measure.ext_of_charFun
    funext t
    let q := covarianceBilin (P.map X) t t
    have hc : Continuous (fun r : ℝ => Complex.exp (-((q + r ^ 2 * ‖t‖ ^ 2 : ℝ) : ℂ) / 2)) := by
      fun_prop
    have hG : Tendsto (fun r => charFun (P.map (S r)) t) (𝓝[>] 0)
        (𝓝 (Complex.exp (-(q : ℂ) / 2))) := by
      apply (show Tendsto (fun r : ℝ => Complex.exp (-((q + r ^ 2 * ‖t‖ ^ 2 : ℝ) : ℂ) / 2))
          (𝓝[>] 0) _ by simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))).congr'
      filter_upwards [hpos] with r hr
      have hv := hCov r t t
      rw [real_inner_self_eq_norm_sq] at hv
      change covarianceBilin (P.map (S r)) t t = q + r ^ 2 * ‖t‖ ^ 2 at hv
      rw [← hv, show P.map (S r) = _ from (hS r hr).map_eq, IsGaussian.charFun_eq']
      simp [integral_id_multivariateGaussian, neg_div]
    rw [tendsto_nhds_unique (hchar t) hG, charFun_multivariateGaussian
      (gaussianCovarianceMatrix_posSemidef (P.map X))]
    simp [q, gaussianCovarianceMatrix_bilinear, neg_div]

end ProSto.Gaussian
