import ProSto.Gaussian.MaxwellSmoothDensityAssembly
import ProSto.Gaussian.MaxwellSmoothingCovarianceBilin
import ProSto.Gaussian.MaxwellSmoothingCharacteristicQuotient
import ProSto.Gaussian.MaxwellSmoothingDensityCharacteristic

/-!
# Recovering the original law after Maxwell's Gaussian regularization

Source: `ch-gaussiennes.tex:thm:maxwell`, lines 434–444. The smooth-density
argument has already classified the actual regularized law. On the canonical
product coupling, transfer its L² integrability and centering to the original
variable, compute the covariance subtraction, and divide the characteristic
functions exactly as in the source. Degenerate variance is allowed.
-/

open MeasureTheory ProbabilityTheory InnerProductSpace

namespace ProSto.Gaussian
noncomputable section

/-- The centered isotropic Gaussian coordinate product, transported into the
Euclidean normed space where Maxwell's rotations act. Variance zero is included. -/
def maxwellGaussianProductEuclidean (n : ℕ) (v : NNReal) :
    Measure (EuclideanSpace ℝ (Fin n)) :=
  (Measure.pi (fun _ : Fin n => gaussianReal 0 v)).map (WithLp.toLp 2)

instance maxwellGaussianProductEuclidean_probability (n : ℕ) (v : NNReal) :
    IsProbabilityMeasure (maxwellGaussianProductEuclidean n v) := by
  unfold maxwellGaussianProductEuclidean
  infer_instance

/-- Computing the characteristic function of a known Gaussian product is
independent of Maxwell's characterization and also covers variance zero. -/
theorem maxwellGaussianProductEuclidean_charFun (n : ℕ) (v : NNReal)
    (t : EuclideanSpace ℝ (Fin n)) :
    charFun (maxwellGaussianProductEuclidean n v) t =
      Complex.exp (-((v : ℝ) * ‖t‖ ^ 2) / 2) := by
  unfold maxwellGaussianProductEuclidean
  simp_rw [charFun_pi, charFun_gaussianReal, ← Complex.exp_sum,
    ← Complex.ofReal_pow, EuclideanSpace.real_norm_sq_eq]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub]
  congr 1
  push_cast
  rw [Finset.mul_sum, Finset.sum_neg_distrib, ← Finset.sum_div, neg_div]

/-- The covariance form of the known Gaussian product. The formula also
establishes its Gaussianity and zero mean, to supply actual moment facts. -/
theorem maxwellGaussianProductEuclidean_parameters (n : ℕ) (v : NNReal) :
    IsGaussian (maxwellGaussianProductEuclidean n v) ∧
    (∫ x, x ∂maxwellGaussianProductEuclidean n v) = 0 ∧
    covarianceBilin (maxwellGaussianProductEuclidean n v) =
      (v : ℝ) • (innerSL ℝ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := by
  let K : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    (v : ℝ) • (innerSL ℝ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
  have hK : K.toBilinForm.IsPosSemidef := by
    refine ⟨⟨fun x y => ?_⟩, ⟨fun x => ?_⟩⟩
    · change (v : ℝ) * inner ℝ x y = (v : ℝ) * inner ℝ y x
      rw [real_inner_comm]
    · change 0 ≤ (v : ℝ) * ⟪x, x⟫_ℝ
      exact mul_nonneg v.property (real_inner_self_nonneg)
  have hc : ∀ t : EuclideanSpace ℝ (Fin n),
      charFun (maxwellGaussianProductEuclidean n v) t =
        Complex.exp (inner ℝ t (0 : EuclideanSpace ℝ (Fin n)) * Complex.I - K t t / 2) := by
    intro t
    rw [maxwellGaussianProductEuclidean_charFun]
    have hdiag : K t t = (v : ℝ) * ‖t‖ ^ 2 := by
      change (v : ℝ) * inner ℝ t t = _
      rw [real_inner_self_eq_norm_sq]
    rw [hdiag, inner_zero_right]
    push_cast
    ring_nf
  have hp := gaussian_charFun_congr (μ := maxwellGaussianProductEuclidean n v) 0 K hK hc
  exact ⟨isGaussian_iff_gaussian_charFun.mpr ⟨0, K, hK, hc⟩, hp.1.symm, hp.2.symm⟩

/-- On the canonical independent coupling, a Gaussian regularization recovers
L² integrability and centering, then its covariance loses exactly the identity.
The characteristic-function quotient identifies the original law, including
zero residual variance. -/
theorem maxwell_original_law_of_standard_smoothing
    {n : ℕ} (hn : 2 ≤ n) (ρ : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure ρ] (v : NNReal)
    (hSmoothLaw : ρ.conv (stdGaussian (EuclideanSpace ℝ (Fin n))) =
      maxwellGaussianProductEuclidean n v) :
    ∃ w : NNReal, ρ = maxwellGaussianProductEuclidean n w := by
  let E := EuclideanSpace ℝ (Fin n)
  let P : Measure (E × E) := ρ.prod (stdGaussian E)
  let X : E × E → E := Prod.fst
  let Z : E × E → E := Prod.snd
  let S : E × E → E := fun ω => X ω + Z ω
  have hXmeas : Measurable X := measurable_fst
  have hZmeas : Measurable Z := measurable_snd
  have hSmeas : Measurable S := hXmeas.add hZmeas
  have hXlaw : P.map X = ρ := by simp [P, X]
  have hZlaw : P.map Z = stdGaussian E := by simp [P, Z]
  have hSlaw : P.map S = maxwellGaussianProductEuclidean n v := by
    change ρ.conv (stdGaussian E) = _
    exact hSmoothLaw
  have hIndependent : X ⟂ᵢ[P] Z := indepFun_prod measurable_id measurable_id
  have hParams := maxwellGaussianProductEuclidean_parameters n v
  have hSGaussian : IsGaussian (P.map S) := by rw [hSlaw]; exact hParams.1
  have hSL2 : MemLp S 2 P := by
    let := hSGaussian
    exact (memLp_map_measure_iff measurable_id.aestronglyMeasurable hSmeas.aemeasurable).mp
      (IsGaussian.memLp_two_id (μ := P.map S))
  have hZL2 : MemLp Z 2 P := by
    have hz : MemLp id 2 (P.map Z) := by
      rw [hZlaw]
      exact IsGaussian.memLp_two_id
    exact (memLp_map_measure_iff measurable_id.aestronglyMeasurable hZmeas.aemeasurable).mp hz
  have hScenter : (∫ ω, S ω ∂P) = 0 := by
    calc
      (∫ ω, S ω ∂P) = ∫ x, id x ∂P.map S :=
        (integral_map hSmeas.aemeasurable measurable_id.aestronglyMeasurable).symm
      _ = 0 := by rw [hSlaw]; exact hParams.2.1
  have hZcenter : (∫ ω, Z ω ∂P) = 0 := by
    calc
      (∫ ω, Z ω ∂P) = ∫ x, id x ∂P.map Z :=
        (integral_map hZmeas.aemeasurable measurable_id.aestronglyMeasurable).symm
      _ = 0 := by rw [hZlaw]; exact integral_id_stdGaussian
  have hIdentity : ∀ ω, S ω = X ω + (1 : ℝ) • Z ω := by intro ω; simp [S]
  have hXL2 := maxwell_smoothing_recovers_memLp_two X Z S 1
    hXmeas.aestronglyMeasurable hSL2 hZL2 hIdentity
  have hXcenter := maxwell_smoothing_recovers_centering X Z S 1
    hXmeas.aestronglyMeasurable hSL2 hZL2 hScenter hZcenter hIdentity
  have hCov := maxwell_smoothing_covarianceBilin_eq_noise_identity X Z S 1
    hXL2 hZL2 hXmeas.aemeasurable hZmeas.aemeasurable hIndependent hZlaw hIdentity
  have hDiag (t : E) : covarianceBilin ρ t t = ((v : ℝ) - 1) * ‖t‖ ^ 2 := by
    have hc := hCov t t
    rw [hSlaw, hXlaw, hParams.2.2] at hc
    change (v : ℝ) * inner ℝ t t = covarianceBilin ρ t t + 1 ^ 2 * inner ℝ t t at hc
    rw [real_inner_self_eq_norm_sq] at hc
    nlinarith
  let i : Fin n := ⟨0, by omega⟩
  let e : E := WithLp.toLp 2 (Pi.single i 1)
  have he : ‖e‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [e, Pi.single_apply, ite_pow, one_pow, zero_pow (by decide : 2 ≠ 0)]
    simp
  have hnonneg : 0 ≤ (v : ℝ) - 1 := by
    have hp := (isPosSemidef_covarianceBilin (μ := ρ)).nonneg e
    change 0 ≤ covarianceBilin ρ e e at hp
    rw [hDiag, he, mul_one] at hp
    exact hp
  let w : NNReal := ⟨(v : ℝ) - 1, hnonneg⟩
  have hCovDiagonal : ∀ t : E, covarianceBilin (P.map S) t t =
      covarianceBilin (P.map X) t t + (1 : ℝ) ^ 2 * ‖t‖ ^ 2 := by
    intro t
    simpa only [real_inner_self_eq_norm_sq] using hCov t t
  have hSmoothChar : ∀ t : E, charFun (P.map S) t =
      Complex.exp (-covarianceBilin (P.map S) t t / 2) := by
    intro t
    rw [hSlaw, hParams.2.2, maxwellGaussianProductEuclidean_charFun]
    have hdiag : (((v : ℝ) • (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ)) t) t =
        (v : ℝ) * ‖t‖ ^ 2 := by
      change (v : ℝ) * inner ℝ t t = _
      rw [real_inner_self_eq_norm_sq]
    rw [hdiag]
    push_cast
    rfl
  have hNoiseChar : ∀ t : E, charFun (P.map Z) ((1 : ℝ) • t) =
      Complex.exp (-(1 : ℝ) ^ 2 * ‖t‖ ^ 2 / 2) := by
    intro t
    rw [hZlaw]
    exact maxwell_standard_noise_characteristic_function 1 t
  obtain ⟨hChar, _⟩ := maxwell_smoothing_identifies_law_with_covariance X Z S
    hXmeas.aemeasurable hZmeas.aemeasurable hIndependent 1
    (Filter.Eventually.of_forall hIdentity) (covarianceBilin (P.map S))
    hCovDiagonal hSmoothChar hNoiseChar
  refine ⟨w, ?_⟩
  apply Measure.ext_of_charFun
  ext t
  rw [← hXlaw, hChar t, hXlaw, hDiag, maxwellGaussianProductEuclidean_charFun]
  change Complex.exp (-((((v : ℝ) - 1) * ‖t‖ ^ 2 : ℝ) : ℂ) / 2) =
    Complex.exp (-((((v : ℝ) - 1 : ℝ) : ℂ) * (‖t‖ : ℂ) ^ 2) / 2)
  push_cast
  rfl

/-- The reverse implication of Maxwell's theorem for a coordinate product law.
The smoothing classification and source quotient are both derived above; the
conclusion permits the point mass represented by variance zero. -/
theorem maxwell_invariant_product_is_gaussian
    {n : ℕ} (hn : 2 ≤ n) (μ : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)]
    (hInvariant : ∀ U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
      ((Measure.pi μ).map (WithLp.toLp 2)).map U =
        (Measure.pi μ).map (WithLp.toLp 2)) :
    ∃ v : NNReal, Measure.pi μ =
      Measure.pi (fun _ : Fin n => gaussianReal 0 v) := by
  obtain ⟨v, _, hSmoothed⟩ := maxwell_product_standard_smoothing_gaussian hn μ hInvariant
  let ρ := (Measure.pi μ).map (WithLp.toLp 2)
  have hSmoothLaw : ρ.conv (stdGaussian (EuclideanSpace ℝ (Fin n))) =
      maxwellGaussianProductEuclidean n v := by
    have ht := Measure.map_conv_continuousLinearMap
      (μ := Measure.pi μ) (ν := Measure.pi (fun _ : Fin n => gaussianReal 0 1))
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.toContinuousLinearMap
    have ht' :
        (((Measure.pi μ).conv (Measure.pi (fun _ : Fin n => gaussianReal 0 1))).map
          (WithLp.toLp 2)) = ρ.conv (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
      simpa only [PiLp.coe_symm_continuousLinearEquiv, ContinuousLinearEquiv.coe_coe,
        map_pi_eq_stdGaussian] using ht
    rw [← ht', hSmoothed]
    rfl
  obtain ⟨w, hw⟩ := maxwell_original_law_of_standard_smoothing hn ρ v hSmoothLaw
  refine ⟨w, ?_⟩
  exact (MeasurableEmbedding.map_injective
    (show MeasurableEmbedding (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) from
      (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding)) hw

/-- The zero-variance endpoint is exactly the point mass required by the
source convention, not an omitted exceptional case. -/
theorem maxwellGaussianProductEuclidean_zero (n : ℕ) :
    maxwellGaussianProductEuclidean n 0 = Measure.dirac 0 := by
  classical
  have hp : Measure.pi (fun _ : Fin n => gaussianReal 0 0) =
      Measure.dirac (0 : Fin n → ℝ) := by
    apply Measure.pi_eq
    intro s hs
    simp [gaussianReal_zero_var, Measure.dirac_apply, Set.indicator_apply, Set.mem_pi, Fintype.prod_boole]
  rw [maxwellGaussianProductEuclidean, hp, Measure.map_dirac]
  rfl

/-- The nondegenerate isotropic Gaussian product has the radial density used
in the first paragraph of the source proof. -/
theorem maxwellGaussianProductEuclidean_density (n : ℕ) (v : NNReal) (hv : v ≠ 0) :
    maxwellGaussianProductEuclidean n v = volume.withDensity
      (fun x : EuclideanSpace ℝ (Fin n) => ENNReal.ofReal
        (((Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹) ^ n *
          Real.exp (-‖x‖ ^ 2 / (2 * (v : ℝ))))) := by
  classical
  let f : (Fin n → ℝ) → ℝ := fun x => ∏ i, gaussianPDFReal 0 v (x i)
  have hf : Continuous f := by
    unfold f
    apply continuous_finsetProd
    intro i _
    simp only [gaussianPDFReal_def]
    fun_prop
  have hpi : Measure.pi (fun _ : Fin n => gaussianReal 0 v) =
      volume.withDensity (fun x => ENNReal.ofReal (f x)) := by
    rw [gaussianReal_product_has_density n v hv]
    congr 1
    funext x
    dsimp [f]
    rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => gaussianPDFReal_nonneg 0 v (x i))]
    rfl
  rw [maxwellGaussianProductEuclidean, hpi, maxwell_density_toEuclidean f hf]
  congr 1
  funext x
  congr 1
  dsimp [f]
  simp only [gaussianPDFReal_def, sub_zero]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← Real.exp_sum]
  congr 1
  congr 1
  rw [← Finset.sum_div, Finset.sum_neg_distrib, EuclideanSpace.real_norm_sq_eq]

/-- Every centered isotropic Gaussian product is invariant under Euclidean
linear isometries. The nonzero-variance case uses the explicit radial density,
as in the first paragraph of the source; zero variance is the Dirac case. -/
theorem maxwell_gaussian_product_invariant (n : ℕ) (v : NNReal)
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    (maxwellGaussianProductEuclidean n v).map U = maxwellGaussianProductEuclidean n v := by
  by_cases hv : v = 0
  · subst v
    rw [maxwellGaussianProductEuclidean_zero]
    simp
  · rw [maxwellGaussianProductEuclidean_density n v hv]
    let p : EuclideanSpace ℝ (Fin n) → ENNReal := fun x => ENNReal.ofReal
      (((Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹) ^ n *
        Real.exp (-‖x‖ ^ 2 / (2 * (v : ℝ))))
    have hp : Measurable p := by fun_prop
    have hradial : ∀ x, p (U x) = p x := by intro x; simp only [p, U.norm_map]
    change (volume.withDensity p).map U = volume.withDensity p
    refine Measure.ext_of_lintegral _ fun φ hφ => ?_
    rw [lintegral_map hφ U.continuous.measurable]
    rw [lintegral_withDensity_eq_lintegral_mul₀ hp.aemeasurable (by fun_prop)]
    rw [lintegral_withDensity_eq_lintegral_mul₀ hp.aemeasurable hφ.aemeasurable]
    have htransport := U.measurePreserving.lintegral_comp
      (show Measurable (fun x => p x * φ x) from hp.mul hφ)
    simpa only [hradial, Pi.mul_apply] using htransport

/-- Maxwell's characterization, stated directly for an arbitrary coordinate
product family: isometry invariance is equivalent to a common centered
Gaussian coordinate product, with no exclusion of zero variance. -/
theorem maxwell_product_invariant_iff_gaussian
    {n : ℕ} (hn : 2 ≤ n) (μ : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] :
    (∀ U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
      ((Measure.pi μ).map (WithLp.toLp 2)).map U =
        (Measure.pi μ).map (WithLp.toLp 2)) ↔
    ∃ v : NNReal, Measure.pi μ = Measure.pi (fun _ : Fin n => gaussianReal 0 v) := by
  constructor
  · exact maxwell_invariant_product_is_gaussian hn μ
  · rintro ⟨v, hv⟩ U
    rw [hv]
    exact maxwell_gaussian_product_invariant n v U

/-- Full law-level Maxwell characterization. Product structure is the
existence of independent coordinate marginal laws; geometric invariance is
stated in Euclidean space. The variance parameter includes the Dirac case.
The reverse proof uses Gaussian smoothing, moment recovery, covariance
subtraction, and the source characteristic quotient, in that order. -/
theorem maxwell_characterization
    {n : ℕ} (hn : 2 ≤ n) (ν : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure ν] :
    ((∃ μ : Fin n → Measure ℝ, (∀ i, IsProbabilityMeasure (μ i)) ∧
        ν = (Measure.pi μ).map (WithLp.toLp 2)) ∧
      (∀ U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n), ν.map U = ν)) ↔
      ∃ v : NNReal, ν = maxwellGaussianProductEuclidean n v := by
  constructor
  · rintro ⟨⟨μ, hμ, hν⟩, hInvariant⟩
    let (i : Fin n) : IsProbabilityMeasure (μ i) := hμ i
    obtain ⟨v, hv⟩ := maxwell_invariant_product_is_gaussian hn μ
      (fun U => by simpa only [← hν] using hInvariant U)
    refine ⟨v, ?_⟩
    rw [hν, hv]
    rfl
  · rintro ⟨v, rfl⟩
    refine ⟨⟨fun _ => gaussianReal 0 v, fun _ => inferInstance, rfl⟩, ?_⟩
    exact maxwell_gaussian_product_invariant n v

/-- The exact nonnegative standard-deviation parameterization printed in the
source: `σ` is nonnegative by its `NNReal` type and the variance is `σ²`. -/
theorem maxwell_characterization_sigma
    {n : ℕ} (hn : 2 ≤ n) (ν : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure ν] :
    ((∃ μ : Fin n → Measure ℝ, (∀ i, IsProbabilityMeasure (μ i)) ∧
        ν = (Measure.pi μ).map (WithLp.toLp 2)) ∧
      (∀ U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n), ν.map U = ν)) ↔
      ∃ σ : NNReal, ν = maxwellGaussianProductEuclidean n (σ ^ 2) := by
  rw [maxwell_characterization hn ν]
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨NNReal.sqrt v, by simpa only [NNReal.sq_sqrt] using hv⟩
  · rintro ⟨σ, hσ⟩
    exact ⟨σ ^ 2, hσ⟩

end
end ProSto.Gaussian
