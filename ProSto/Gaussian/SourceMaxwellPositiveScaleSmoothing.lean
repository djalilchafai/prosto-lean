import ProSto.Gaussian.GaussianIsotropicCanonicalProduct
import ProSto.Gaussian.HeatSourceScaling
import ProSto.Gaussian.MaxwellGaussianSmoothConvolution
import ProSto.Gaussian.MaxwellSmoothingProduct

/-! Maxwell regularization at any positive scale on the original probability
space, as in `ch-gaussiennes.tex` lines 427–433. -/

open MeasureTheory ProbabilityTheory
open scoped ContDiff NNReal

namespace ProSto.Gaussian

private theorem positiveScale_density {n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure μ] (ε : ℝ≥0) (hε : 0 < ε) :
    ∃ f : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ f ∧ (∀ x, 0 < f x) ∧
      μ.conv (maxwellGaussianProductEuclidean n (ε ^ 2)) =
        volume.withDensity (fun x => ENNReal.ofReal (f x)) := by
  let c := ((Real.sqrt (2 * Real.pi * (ε : ℝ) ^ 2))⁻¹) ^ n
  have hc : 0 < c := by dsimp [c]; positivity
  let k := fun x : EuclideanSpace ℝ (Fin n) => c * maxwellGaussianKernel ((ε : ℝ)⁻¹ • x)
  have hk : Continuous k := by dsimp [k, maxwellGaussianKernel]; fun_prop
  have hpos (x) : 0 < k x := mul_pos hc (Real.exp_pos _)
  have hbound (x) : ‖k x‖ ≤ c := by
    rw [Real.norm_of_nonneg (hpos x).le]
    exact mul_le_of_le_one_right hc.le (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)))
  have he : 0 < (ε : ℝ) := hε
  have hnoise : maxwellGaussianProductEuclidean n (ε ^ 2) =
      volume.withDensity (fun x => ENNReal.ofReal (k x)) := by
    rw [maxwellGaussianProductEuclidean_density n _ (pow_ne_zero _ hε.ne')]
    refine congrArg (fun g => (volume : Measure (EuclideanSpace ℝ (Fin n))).withDensity g)
      (funext fun x => congrArg ENNReal.ofReal ?_)
    simp only [NNReal.coe_pow, k, c, maxwellGaussianKernel, norm_smul, Real.norm_eq_abs,
      abs_inv, abs_of_pos he, mul_pow, inv_pow]
    congr 2
    field_simp
  let f := fun x => ∫ y, k (x - y) ∂μ
  have hint x : Integrable (fun y => k (x-y)) μ :=
    (integrable_const c).mono' (hk.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => hbound _)
  refine ⟨f, maxwellGaussian_scaled_integral_contDiff (μ := μ) id measurable_id _ _, ?_, ?_⟩
  · intro x
    apply (integral_pos_iff_support_of_nonneg (fun y => (hpos (x-y)).le) (hint x)).2
    rw [show Function.support (fun y => k (x-y)) = Set.univ by
      ext y; simp [Function.mem_support, (hpos _).ne']]
    simp
  · rw [hnoise, finiteMeasure_conv_withDensity_eq_kernel μ _ (by fun_prop)]
    congr 1
    funext x
    exact (ofReal_integral_eq_lintegral_ofReal (hint x)
      (Filter.Eventually.of_forall fun y => (hpos (x-y)).le)).symm

/-- Adding independent standard Gaussian noise of amplitude ε realizes the
printed convolution. Its law has a strictly positive smooth density, the
explicit coordinate convolution product, and invariance under every rotation. -/
theorem maxwell_positive_scale_smoothing {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X Z : Ω → EuclideanSpace ℝ (Fin n))
    (μ : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (hX : HasLaw X ((Measure.pi μ).map (WithLp.toLp 2)) P)
    (hZ : HasLaw Z (stdGaussian _) P) (hi : IndepFun X Z P)
    (hr : ∀ U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
      (P.map X).map U = P.map X) (ε : ℝ≥0) (hε : 0 < ε) :
    let S := fun sample => X sample + (ε : ℝ) • Z sample
    P.map S = (P.map X).conv (multivariateGaussian 0
      ((ε : ℝ) ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))) ∧
    (∃ f : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ f ∧ (∀ x, 0 < f x) ∧
      P.map S = volume.withDensity (fun x => ENNReal.ofReal (f x))) ∧
    P.map S = (Measure.pi (fun i => (μ i).conv (gaussianReal 0 (ε ^ 2)))).map
      (WithLp.toLp 2) ∧
    (∀ U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
      (P.map S).map U = P.map S) := by
  let S := fun sample => X sample + (ε : ℝ) • Z sample
  let W := fun sample => (ε : ℝ) • Z sample
  have hW : P.map W = sourceHeatLaw n (ε ^ 2) := by
    change P.map W = (stdGaussian _).map (fun z => Real.sqrt ((ε : ℝ) ^ 2) • z)
    simp only [Real.sqrt_sq (show 0 ≤ (ε : ℝ) from ε.property)]
    change P.map ((fun z => (ε : ℝ) • z) ∘ Z) = _
    rw [← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hZ.aemeasurable, hZ.map_eq]
  have hstep : P.map S = (P.map X).conv (maxwellGaussianProductEuclidean n (ε ^ 2)) := by
    have hiW : IndepFun X W P := hi.comp measurable_id (show Measurable (fun z : EuclideanSpace ℝ (Fin n) => (ε : ℝ) • z) by fun_prop)
    have hmW : AEMeasurable W P := hZ.aemeasurable.const_smul (ε : ℝ)
    rw [← gaussianIsotropic_canonical_product, ← sourceHeatLaw_eq_multivariateGaussian, ← hW]
    exact hiW.map_add_eq_map_conv_map₀ hX.aemeasurable hmW
  have : IsProbabilityMeasure (P.map X) := by rw [hX.map_eq]; infer_instance
  change P.map S = _ ∧ _ ∧ _ ∧ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [← gaussianIsotropic_canonical_product, NNReal.coe_pow] using hstep
  · obtain ⟨f, hd, hp, hf⟩ := positiveScale_density (P.map X) ε hε
    exact ⟨f, hd, hp, hstep.trans hf⟩
  · rw [hstep, hX.map_eq, ← pi_conv_pi_eq_pi_coordinatewise_conv]
    exact (Measure.map_conv_continuousLinearMap
      (μ := Measure.pi μ) (ν := Measure.pi (fun _ : Fin n => gaussianReal 0 (ε ^ 2)))
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.toContinuousLinearMap).symm
  · intro U
    rw [hstep]
    exact conv_map_eq_self_of_map_eq_self _ _ U.toContinuousLinearMap (hr U)
      (maxwell_gaussian_product_invariant n _ U)

end ProSto.Gaussian
