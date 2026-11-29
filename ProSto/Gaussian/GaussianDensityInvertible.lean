import ProSto.Gaussian.StandardGaussianProductDensity
import ProSto.Gaussian.AffineDensityChangeOfVariables
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Invertible affine case in the Gaussian density proof

Source: `ch-gaussiennes.tex`, Theorem `gaudens`, nonsingular case,
lines 241–249. The proof first obtains the standard Gaussian density from the
product of its coordinate densities, then maps it by `z ↦ m + A z` using the
affine change-of-variables formula. The final theorem below exposes the
Jacobian and quadratic-form identities needed to rewrite the result in terms
of the covariance operator. The identification with Mathlib's
`multivariateGaussian` parameterization is kept separate.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal RealInnerProductSpace

namespace ProSto.Gaussian

private theorem map_withDensity_measurePreserving_equiv
    {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    (e : E ≃ᵐ F) {μ : Measure E} {ν : Measure F}
    (hμ : MeasurePreserving e μ ν) (f : E → ENNReal) (hf : Measurable f) :
    (μ.withDensity f).map e = ν.withDensity (fun y => f (e.symm y)) := by
  ext s hs
  rw [Measure.map_apply e.measurable hs,
    withDensity_apply _ (hs.preimage e.measurable), withDensity_apply _ hs]
  simpa using hμ.setLIntegral_comp_preimage hs (hf.comp e.symm.measurable)

/-- Mathlib's standard Gaussian on a Euclidean coordinate space has the
radial density obtained by transporting the source's product density through
the volume-preserving coordinate equivalence. -/
theorem standard_gaussian_euclidean_has_density (n : ℕ) :
    stdGaussian (EuclideanSpace ℝ (Fin n)) =
      volume.withDensity (fun z : EuclideanSpace ℝ (Fin n) =>
        ENNReal.ofReal
          ((2 * Real.pi) ^ (-(Fintype.card (Fin n) : ℝ) / 2) *
            Real.exp (-‖z‖ ^ 2 / 2))) := by
  let e := MeasurableEquiv.toLp 2 (Fin n → ℝ)
  let f : (Fin n → ℝ) → ENNReal := fun x => ENNReal.ofReal
    ((2 * Real.pi) ^ (-(Fintype.card (Fin n) : ℝ) / 2) *
      Real.exp (-(∑ i, (x i) ^ 2) / 2))
  calc
    stdGaussian (EuclideanSpace ℝ (Fin n)) =
        (Measure.pi (fun _ : Fin n => gaussianReal 0 1)).map (WithLp.toLp 2) :=
      map_pi_eq_stdGaussian.symm
    _ = (volume.withDensity f).map e := by
      rw [standard_gaussian_product_measure_has_explicit_density]
      rfl
    _ = volume.withDensity (fun z => f (e.symm z)) :=
      map_withDensity_measurePreserving_equiv e
        (PiLp.volume_preserving_toLp (Fin n)) f (by fun_prop)
    _ = volume.withDensity (fun z : EuclideanSpace ℝ (Fin n) =>
        ENNReal.ofReal
          ((2 * Real.pi) ^ (-(Fintype.card (Fin n) : ℝ) / 2) *
            Real.exp (-‖z‖ ^ 2 / 2))) := by
      apply withDensity_congr_ae
      filter_upwards [] with z
      simp [f, e, EuclideanSpace.real_norm_sq_eq]

/-- The real-valued radial density used in the standard Gaussian formula. -/
noncomputable def standardGaussianDensityReal
    (n : ℕ) (z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (2 * Real.pi) ^ (-(Fintype.card (Fin n) : ℝ) / 2) *
    Real.exp (-‖z‖ ^ 2 / 2)

theorem standardGaussianDensityReal_nonneg (n : ℕ)
    (z : EuclideanSpace ℝ (Fin n)) :
    0 ≤ standardGaussianDensityReal n z := by
  exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (le_of_lt (Real.exp_pos _))

/-- The explicit standard Gaussian density is integrable, as follows from its
measure identity and the fact that the standard Gaussian is a probability. -/
theorem standardGaussianDensityReal_integrable (n : ℕ) :
    Integrable (standardGaussianDensityReal n) := by
  have hmass :
      ∫⁻ z, ENNReal.ofReal (standardGaussianDensityReal n z) = 1 := by
    calc
      ∫⁻ z, ENNReal.ofReal (standardGaussianDensityReal n z) =
          (volume.withDensity
            (fun z => ENNReal.ofReal (standardGaussianDensityReal n z))) Set.univ := by
              rw [withDensity_apply _ MeasurableSet.univ]
              simp
      _ = stdGaussian (EuclideanSpace ℝ (Fin n)) Set.univ := by
            simpa [standardGaussianDensityReal] using
              congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin n)) => μ Set.univ)
                (standard_gaussian_euclidean_has_density n).symm
      _ = 1 := measure_univ
  have hnorm :
      ∫⁻ z, ‖standardGaussianDensityReal n z‖ₑ = 1 := by
    rw [lintegral_congr_ae]
    · exact hmass
    · filter_upwards [] with z
      simp [Real.enorm_eq_ofReal
        (standardGaussianDensityReal_nonneg n z)]
  have hfinite : HasFiniteIntegral (standardGaussianDensityReal n) := by
    rw [hasFiniteIntegral_iff_enorm, hnorm]
    norm_num
  exact ⟨(by fun_prop [standardGaussianDensityReal]), hfinite⟩

/-- In the invertible case, the image of the standard Gaussian under
`z ↦ m + A z` has the density obtained by the affine change of variables and
the source's Jacobian and quadratic-form identities. The hypotheses `hJac`
and `hQuadratic` state those two audited algebraic rewrites in the continuous
linear-map coordinates. The bridge from this affine representation to
Mathlib's `multivariateGaussian` parameterization is separate. -/
theorem affine_standard_gaussian_has_density
    (n : ℕ)
    (A K : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (m : EuclideanSpace ℝ (Fin n))
    (hJac : |(A.symm.toContinuousLinearMap).det| =
      (K.toContinuousLinearMap.det) ^ (-(1 : ℝ) / 2))
    (hQuadratic : ∀ v,
      ‖A.symm v‖ ^ 2 = @inner ℝ _ _ (K.symm v) v)
    (s : Set (EuclideanSpace ℝ (Fin n))) (hs : MeasurableSet s) :
    ((stdGaussian (EuclideanSpace ℝ (Fin n))).map
      (fun z => m + A z)) s =
      (volume.withDensity (fun x => ENNReal.ofReal
        ((2 * Real.pi) ^ (-(Fintype.card (Fin n) : ℝ) / 2) *
          (K.toContinuousLinearMap.det) ^ (-(1 : ℝ) / 2) *
          Real.exp (-(@inner ℝ _ _ (K.symm (x - m)) (x - m)) / 2)))) s := by
  let g := standardGaussianDensityReal n
  let T := affineDensityHomeomorph m A
  let jac : ℝ := |(A.symm.toContinuousLinearMap).det|
  let transformed : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x => jac * g (A.symm (x - m))
  have hg_nonneg (z : EuclideanSpace ℝ (Fin n)) : 0 ≤ g z :=
    standardGaussianDensityReal_nonneg n z
  have hg_integrable : Integrable g := standardGaussianDensityReal_integrable n
  have hpre : IntegrableOn g (T.toMeasurableEquiv.symm '' s) volume :=
    hg_integrable.integrableOn.mono_set (Set.subset_univ _)
  have himage : T.toMeasurableEquiv.symm '' s =
      (fun y : EuclideanSpace ℝ (Fin n) => A.symm (y - m)) '' s := by
    congr 1
    funext y
    simp [T, affineDensityHomeomorph, Homeomorph.addLeft]
    abel
  have hderiv (x : EuclideanSpace ℝ (Fin n)) :
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => A.symm (y - m))
        A.symm.toContinuousLinearMap x := by
    have hsub : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => y - m)
        (ContinuousLinearMap.id ℝ _) x := (hasFDerivAt_id x).sub_const m
    have hcomp := A.symm.toContinuousLinearMap.hasFDerivAt.comp x hsub
    convert hcomp using 1 <;> ext v <;> simp
  have hinj : Function.Injective
      (fun x : EuclideanSpace ℝ (Fin n) => A.symm (x - m)) := by
    intro x y hxy
    have hsub : x - m = y - m := A.symm.injective hxy
    have h := congrArg (fun z => z + m) hsub
    simpa using h
  have htransformed_integrable : IntegrableOn transformed s volume := by
    have h :=
      (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
        volume hs (fun x hx => (hderiv x).hasFDerivWithinAt)
          (fun x hx y hy hxy => hinj hxy) g).mp (by rwa [← himage])
    simpa [transformed, jac, smul_eq_mul] using h
  have htransformed_nonneg : ∀ x, 0 ≤ transformed x := by
    intro x
    exact mul_nonneg (abs_nonneg _) (hg_nonneg _)
  have hformula (x : EuclideanSpace ℝ (Fin n)) : transformed x =
      (2 * Real.pi) ^ (-(Fintype.card (Fin n) : ℝ) / 2) *
        (K.toContinuousLinearMap.det) ^ (-(1 : ℝ) / 2) *
          Real.exp (-(@inner ℝ _ _ (K.symm (x - m)) (x - m)) / 2) := by
    simp only [transformed, jac, g, standardGaussianDensityReal]
    rw [hJac, hQuadratic]
    ring
  have hsetIntegral :
      ENNReal.ofReal (∫ x in s, transformed x) =
        ∫⁻ x in s, ENNReal.ofReal (transformed x) := by
    have hfi : Integrable transformed (volume.restrict s) := htransformed_integrable
    have hnn : 0 ≤ᵐ[volume.restrict s] transformed :=
      ae_of_all _ htransformed_nonneg
    change ENNReal.ofReal (∫ x, transformed x ∂volume.restrict s) =
      ∫⁻ x, ENNReal.ofReal (transformed x) ∂volume.restrict s
    exact ofReal_integral_eq_lintegral_ofReal hfi hnn
  rw [standard_gaussian_euclidean_has_density n]
  change ((volume.withDensity (fun z => ENNReal.ofReal (g z))).map
    T.toMeasurableEquiv) s = _
  rw [affine_map_withDensity_apply m A g s hs
    (ae_of_all _ fun z hz => hg_nonneg z) hpre]
  rw [hsetIntegral]
  rw [withDensity_apply _ hs]
  apply lintegral_congr_ae
  filter_upwards [] with x
  rw [hformula]

end ProSto.Gaussian
