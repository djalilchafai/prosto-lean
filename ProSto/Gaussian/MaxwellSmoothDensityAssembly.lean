import ProSto.Gaussian.MaxwellDensityRadialLogProfile
import ProSto.Gaussian.MaxwellProductRadialDerivativeBridge
import ProSto.Gaussian.MaxwellIsotropicGaussianDensity
import ProSto.Gaussian.MaxwellProductGaussianSmoothingDensity
import ProSto.Gaussian.MaxwellSmoothingInvariant

/-!
# Assembling the two representations in Maxwell's smooth argument

Source: `ch-gaussiennes.tex:thm:maxwell`, lines 406–425. Two distinct
coordinates exist because `n ≥ 2`. Setting all remaining coordinates to zero
leaves a constant in the sum of log potentials. Absorb this constant in the
second potential before applying the source derivative and mean-value steps.
The representations are explicit contracts in the first lemma; the later
assembly obtains them from an invariant smooth density of the actual product
Gaussian convolution.
-/

open MeasureTheory ProbabilityTheory
open scoped ContDiff

namespace ProSto.Gaussian
noncomputable section

/-- The radial and coordinate log representations force the full density,
not just its two-dimensional slice, to have an exponential quadratic profile. -/
theorem maxwell_radial_product_log_profile
    {n : ℕ} (hn : 2 ≤ n) (f : (Fin n → ℝ) → ℝ) (hf : ∀ x, 0 < f x)
    (g : ℝ → ℝ) (h : Fin n → ℝ → ℝ)
    (hgcont : ContinuousOn g (Set.Ici 0))
    (hgdiff : ∀ r : ℝ, 0 < r → DifferentiableAt ℝ g r)
    (hhdiff : ∀ i x, DifferentiableAt ℝ (h i) x)
    (hRadial : ∀ x, Real.log (f x) = g (∑ i, (x i) ^ 2))
    (hProduct : ∀ x, Real.log (f x) = ∑ i, h i (x i)) :
    ∃ a b : ℝ, ∀ x, f x = Real.exp (a * (∑ i, (x i) ^ 2) + b) := by
  classical
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j, Fin.ext_iff]
  let z (x y : ℝ) : Fin n → ℝ := Function.update (Function.update 0 i x) j y
  let C : ℝ := ∑ k ∈ (Finset.univ.erase i).erase j, h k 0
  have hSlice (x y : ℝ) : g (x ^ 2 + y ^ 2) = h i x + (h j y + C) := by
    have hz := (hRadial (z x y)).symm.trans (hProduct (z x y))
    have hsumSq : (∑ k, (z x y k) ^ 2) = x ^ 2 + y ^ 2 := by
      calc
        (∑ k, (z x y k) ^ 2) =
            ∑ k, ((if k = i then x ^ 2 else 0) + (if k = j then y ^ 2 else 0)) := by
          apply Finset.sum_congr rfl
          intro k _
          by_cases hki : k = i
          · subst k
            simp [z, hij]
          · by_cases hkj : k = j
            · subst k
              simp [z, hij.symm]
            · simp [z, hki, hkj]
        _ = x ^ 2 + y ^ 2 := by simp [Finset.sum_add_distrib]
    have hsumH : (∑ k, h k (z x y k)) = h i x + (h j y + C) := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
      rw [← Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
      have hrest : (∑ k ∈ (Finset.univ.erase i).erase j, h k (z x y k)) = C := by
        apply Finset.sum_congr rfl
        intro k hk
        have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
        simp [z, hki, hkj]
      rw [hrest]
      simp [z, hij]
      ring
    rw [hsumSq, hsumH] at hz
    exact hz
  have hDepends := maxwell_radial_derivative_independent_of_second_coordinate
    g (h i) (fun y => h j y + C) hSlice hgdiff (hhdiff i)
  obtain ⟨a, b, hab⟩ := maxwell_radial_potential_affine g hDepends hgcont hgdiff
  refine ⟨a, b, ?_⟩
  intro x
  rw [← Real.exp_log (hf x), hRadial x, hab _ (Finset.sum_nonneg fun k _ => sq_nonneg (x k))]

/-- Density mass supplies the analytic hypotheses used to force the sign and
normalization; no integrability premise is added to the probability law. -/
theorem maxwell_probability_density_integral
    {n : ℕ} (ν : Measure (Fin n → ℝ)) [IsProbabilityMeasure ν]
    (f : (Fin n → ℝ) → ℝ) (hf : Continuous f) (hfpos : ∀ x, 0 < f x)
    (hDensity : ν = volume.withDensity (fun x => ENNReal.ofReal (f x))) :
    Integrable f volume ∧ (∫ x, f x) = 1 := by
  have hmass : (∫⁻ x, ENNReal.ofReal (f x)) = 1 := by
    have hm := measure_univ (μ := ν)
    rw [hDensity, withDensity_apply _ MeasurableSet.univ] at hm
    simpa using hm
  have hnonneg : 0 ≤ᵐ[volume] f := Filter.Eventually.of_forall fun x => (hfpos x).le
  have hint : Integrable f volume :=
    (lintegral_ofReal_ne_top_iff_integrable hf.aestronglyMeasurable hnonneg).mp
      (by rw [hmass]; exact ENNReal.one_ne_top)
  refine ⟨hint, ?_⟩
  have heq := ofReal_integral_eq_lintegral_ofReal hint hnonneg
  rw [hmass] at heq
  exact (ENNReal.ofReal_eq_one.mp heq)

/-- The source sign, normalization and law identification follow after the
assembled exponential profile. -/
theorem maxwell_radial_product_density_gaussian
    {n : ℕ} (hn : 2 ≤ n) (ν : Measure (Fin n → ℝ)) [IsProbabilityMeasure ν]
    (f : (Fin n → ℝ) → ℝ) (hfcont : Continuous f) (hf : ∀ x, 0 < f x)
    (hDensity : ν = volume.withDensity (fun x => ENNReal.ofReal (f x)))
    (g : ℝ → ℝ) (h : Fin n → ℝ → ℝ)
    (hgcont : ContinuousOn g (Set.Ici 0))
    (hgdiff : ∀ r : ℝ, 0 < r → DifferentiableAt ℝ g r)
    (hhdiff : ∀ i x, DifferentiableAt ℝ (h i) x)
    (hRadial : ∀ x, Real.log (f x) = g (∑ i, (x i) ^ 2))
    (hProduct : ∀ x, Real.log (f x) = ∑ i, h i (x i)) :
    ∃ a b : ℝ, ∃ ha : a < 0,
      (∀ x, f x = Real.exp (a * (∑ i, (x i) ^ 2) + b)) ∧
      Real.exp b = ((-a / Real.pi) ^ ((n : ℝ) / 2)) ∧
      ν = Measure.pi (fun _ : Fin n => gaussianReal 0 (maxwellIsotropicVariance a ha)) := by
  obtain ⟨a, b, hab⟩ := maxwell_radial_product_log_profile hn f hf g h
    hgcont hgdiff hhdiff hRadial hProduct
  obtain ⟨hint, hmass⟩ := maxwell_probability_density_integral ν f hfcont hf hDensity
  have hfun : f = fun x => Real.exp (a * (∑ i, (x i) ^ 2) + b) := funext hab
  rw [hfun] at hint hmass
  have ha := maxwell_radial_profile_quadratic_coefficient_neg hn a b hint hmass
  have hnorm := maxwell_radial_profile_normalization a b ha hmass
  refine ⟨a, b, ha, hab, hnorm, ?_⟩
  rw [hDensity, hfun]
  exact maxwell_radial_density_measure_eq_pi_gaussianReal hn a b ha hnorm

/-- Coordinate transport of a continuous density along the volume-preserving
Euclidean `toLp` map. This explicitly bridges the two spaces used by the
radial and product arguments. -/
theorem maxwell_density_toEuclidean
    {n : ℕ} (f : (Fin n → ℝ) → ℝ) (hf : Continuous f) :
    (volume.withDensity (fun x => ENNReal.ofReal (f x))).map (WithLp.toLp 2) =
      (volume : Measure (EuclideanSpace ℝ (Fin n))).withDensity
        (fun x => ENNReal.ofReal (f (WithLp.ofLp x))) := by
  refine Measure.ext_of_lintegral _ fun φ hφ => ?_
  rw [lintegral_map hφ (by fun_prop)]
  rw [lintegral_withDensity_eq_lintegral_mul₀ (by fun_prop) (by fun_prop)]
  rw [lintegral_withDensity_eq_lintegral_mul₀ (by fun_prop) hφ.aemeasurable]
  have ht := (PiLp.volume_preserving_toLp (ι := Fin n)).lintegral_comp
    (show Measurable (fun x : EuclideanSpace ℝ (Fin n) =>
      ENNReal.ofReal (f (WithLp.ofLp x)) * φ x) by fun_prop)
  simpa using ht

/-- Derive the radial representation on coordinate functions from invariance
of the law in genuine Euclidean space, rather than postulating radiality. -/
theorem maxwell_coordinate_density_radial_log_profile
    {n : ℕ} (hn : 2 ≤ n) (ν : Measure (Fin n → ℝ))
    (f : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ ∞ f) (hfpos : ∀ x, 0 < f x)
    (hDensity : ν = volume.withDensity (fun x => ENNReal.ofReal (f x)))
    (hInvariant : ∀ U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
      (ν.map (WithLp.toLp 2)).map U = ν.map (WithLp.toLp 2)) :
    ∃ g : ℝ → ℝ, ContinuousOn g (Set.Ici 0) ∧
      (∀ r : ℝ, 0 < r → ContDiffAt ℝ ∞ g r) ∧
      ∀ x : Fin n → ℝ, Real.log (f x) = g (∑ i, (x i) ^ 2) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let fE : EuclideanSpace ℝ (Fin n) → ℝ := fun x => f (WithLp.ofLp x)
  have hfE : ContDiff ℝ ∞ fE :=
    hf.comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).contDiff
  have hdE : ν.map (WithLp.toLp 2) = volume.withDensity
      (fun x => ENNReal.ofReal (fE x)) := by
    rw [hDensity]
    exact maxwell_density_toEuclidean f hf.continuous
  obtain ⟨g, hgc, hgd, hgr⟩ := maxwell_density_radial_log_profile
    (ν.map (WithLp.toLp 2)) fE hfE (fun x => hfpos _) hdE hInvariant
  refine ⟨g, hgc, hgd, ?_⟩
  intro x
  simpa [fE, EuclideanSpace.real_norm_sq_eq] using hgr (WithLp.toLp 2 x)

/-- Maxwell's smooth-density classification applies to the actual convolution
of a product law with independent standard Gaussian coordinates. The only
symmetry premise is invariance of that law in Euclidean space; smoothness,
positivity, radiality and coordinate log separability are all derived. -/
theorem maxwell_product_standard_smoothing_gaussian_of_invariant
    {n : ℕ} (hn : 2 ≤ n) (μ : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)]
    (hInvariant : ∀ U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
      (((Measure.pi μ).conv (Measure.pi (fun _ : Fin n => gaussianReal 0 1))).map
        (WithLp.toLp 2)).map U =
      ((Measure.pi μ).conv (Measure.pi (fun _ : Fin n => gaussianReal 0 1))).map
        (WithLp.toLp 2)) :
    ∃ v : NNReal, 0 < v ∧
      (Measure.pi μ).conv (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) =
        Measure.pi (fun _ : Fin n => gaussianReal 0 v) := by
  let ν := (Measure.pi μ).conv (Measure.pi (fun _ : Fin n => gaussianReal 0 1))
  let f : (Fin n → ℝ) → ℝ := fun x => maxwellStandardGaussianNormalizer ^ n *
    ∏ i, maxwellCoordinateGaussianSmoothing (μ i) 1 (x i)
  have hf : ContDiff ℝ ∞ f := by
    apply contDiff_const.mul
    apply contDiff_prod
    intro i _
    exact (maxwellCoordinateGaussianSmoothing_contDiff (μ i) 1).comp (by fun_prop)
  have hfpos : ∀ x, 0 < f x := by
    intro x
    exact mul_pos (pow_pos maxwellStandardGaussianNormalizer_pos n)
      (Finset.prod_pos fun i _ => maxwellCoordinateGaussianSmoothing_pos (μ i) 1 (x i))
  have hDensity : ν = volume.withDensity (fun x => ENNReal.ofReal (f x)) := by
    dsimp [ν]
    rw [maxwell_product_standard_gaussian_smoothing_has_density]
    congr 1
    funext x
    congr 1
    dsimp [f]
    congr 1
    simpa only [one_mul] using maxwell_product_gaussian_smoothing_factorization μ 1 x
  obtain ⟨g, hgc, hgd, hgr⟩ := maxwell_coordinate_density_radial_log_profile
    hn ν f hf hfpos hDensity hInvariant
  obtain ⟨h, hh, hprod⟩ := maxwell_product_standard_gaussian_density_log_potentials
    hn μ f hf.continuous (fun x => (hfpos x).le) hDensity
  obtain ⟨a, b, ha, _, _, hlaw⟩ := maxwell_radial_product_density_gaussian
    hn ν f hf.continuous hfpos hDensity g h hgc
    (fun r hr => (hgd r hr).differentiableAt (by simp))
    (fun i x => (hh i).differentiable (by simp) x) hgr hprod
  refine ⟨maxwellIsotropicVariance a ha, ?_, hlaw⟩
  change 0 < (-1 / (2 * a) : ℝ)
  exact div_pos_of_neg_of_neg (by norm_num) (mul_neg_of_pos_of_neg (by norm_num) ha)

/-- The preceding classification applies when the original product law is
invariant: standard Gaussian convolution inherits precisely this symmetry.
This closes the regularized-law classification in Maxwell's source order. -/
theorem maxwell_product_standard_smoothing_gaussian
    {n : ℕ} (hn : 2 ≤ n) (μ : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)]
    (hInvariant : ∀ U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
      ((Measure.pi μ).map (WithLp.toLp 2)).map U =
        (Measure.pi μ).map (WithLp.toLp 2)) :
    ∃ v : NNReal, 0 < v ∧
      (Measure.pi μ).conv (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) =
        Measure.pi (fun _ : Fin n => gaussianReal 0 v) := by
  apply maxwell_product_standard_smoothing_gaussian_of_invariant hn μ
  intro U
  have htransport :
      ((Measure.pi μ).conv (Measure.pi (fun _ : Fin n => gaussianReal 0 1))).map
        (WithLp.toLp 2) =
      ((Measure.pi μ).map (WithLp.toLp 2)).conv
        (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
    have hm := Measure.map_conv_continuousLinearMap
      (μ := Measure.pi μ) (ν := Measure.pi (fun _ : Fin n => gaussianReal 0 1))
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.toContinuousLinearMap
    simpa only [PiLp.coe_symm_continuousLinearEquiv, ContinuousLinearEquiv.coe_coe,
      map_pi_eq_stdGaussian] using hm
  rw [htransport]
  exact stdGaussian_conv_invariant_of_isometry _ U (hInvariant U)

end
end ProSto.Gaussian
