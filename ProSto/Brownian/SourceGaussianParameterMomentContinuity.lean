import ProSto.Gaussian.GvecFullSourceTheorem
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric

/-! Continuity of the absolute Gaussian moment in the mean and positive-semidefinite
covariance, including the boundary of the covariance cone (Brownian line 1445). -/

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped ENNReal MatrixOrder Matrix.Norms.L2Operator

noncomputable section
namespace ProSto.Brownian

private abbrev GaussianParameters (d : ℕ) :=
  (EuclideanSpace ℝ (Fin d) × {K : Matrix (Fin d) (Fin d) ℝ // K.PosSemidef})

/-- Absolute moments vary continuously in both Gaussian parameters, including singular
covariance matrices. The q-th power uses an arbitrary finite real exponent q ≥ 1. -/
theorem gaussian_source_absolute_moment_continuous (d : ℕ) (q : ℝ) (hq : 1 ≤ q) :
    Continuous (fun a : (EuclideanSpace ℝ (Fin d) × {K : Matrix (Fin d) (Fin d) ℝ // K.PosSemidef}) =>
      ∫ z, ‖z‖ ^ q ∂(multivariateGaussian a.1 a.2.1)) := by
  have hq₀ : 0 ≤ q := zero_le_one.trans hq
  let γ := stdGaussian (EuclideanSpace ℝ (Fin d))
  let A (a : GaussianParameters d) :=
    toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt a.2.1)
  have hs : Continuous (fun a : GaussianParameters d => CFC.sqrt a.2.1) :=
    CFC.continuousOn_sqrt.comp_continuous (continuous_subtype_val.comp continuous_snd)
      (fun a => a.2.2.nonneg)
  have hA : Continuous A := by
    change Continuous ((toEuclideanCLM (𝕜 := ℝ)) ∘ (fun a : GaussianParameters d => CFC.sqrt a.2.1))
    exact (toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).toAlgEquiv.toLinearEquiv.toLinearMap
      |>.continuous_of_finiteDimensional.comp hs
  have hformula (a : GaussianParameters d) :
      (∫ z, ‖z‖ ^ q ∂(multivariateGaussian a.1 a.2.1)) =
        ∫ z, ‖a.1 + A a z‖ ^ q ∂γ := by
    rw [multivariateGaussian, integral_map (by fun_prop) (by fun_prop)]
  simp_rw [hformula]
  apply continuous_iff_continuousAt.mpr
  intro a
  let u := ‖a.1‖ + 1
  let v := ‖A a‖ + 1
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hlu : ∀ᶠ b : GaussianParameters d in 𝓝 a, ‖b.1‖ < u :=
    (continuous_fst.norm.tendsto a).eventually_lt_const (by dsimp [u]; linarith)
  have hlv : ∀ᶠ b : GaussianParameters d in 𝓝 a, ‖A b‖ < v :=
    (hA.norm.tendsto a).eventually_lt_const (by dsimp [v]; linarith)
  have hm : MemLp (fun z : EuclideanSpace ℝ (Fin d) => u + v * ‖z‖) (ENNReal.ofReal q) γ := by
    have hz : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (ENNReal.ofReal q) γ :=
      IsGaussian.memLp_id γ _ ENNReal.ofReal_ne_top
    exact (memLp_const u).add (hz.norm.const_mul v)
  apply continuousAt_of_dominated (bound := fun z : EuclideanSpace ℝ (Fin d) => (u + v * ‖z‖) ^ q)
  · exact .of_forall fun b => by fun_prop
  · filter_upwards [hlu, hlv] with b hb hc
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    apply Real.rpow_le_rpow (norm_nonneg _) _ (zero_le_one.trans hq)
    exact (norm_add_le _ _).trans (add_le_add hb.le <|
      ((A b).le_opNorm z).trans (mul_le_mul_of_nonneg_right hc.le (norm_nonneg _)))
  · simpa [Real.norm_eq_abs, abs_of_nonneg (add_nonneg hu (mul_nonneg hv (norm_nonneg _))),
      ENNReal.toReal_ofReal (zero_le_one.trans hq)] using hm.integrable_norm_rpow'
  · filter_upwards with z
    apply Continuous.continuousAt
    exact (continuous_fst.add (hA.clm_apply continuous_const)).norm.rpow_const
      (fun _ => Or.inr (zero_le_one.trans hq))

open ProSto.Gaussian

/-- On the original sample space the absolute moments converge to those of the limit,
and in particular are bounded over all indices. -/
theorem gaussian_source_absolute_moment_bound
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {d : ℕ}
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (Y : Ω → EuclideanSpace ℝ (Fin d)) (hX : ∀ n, Measurable (X n)) (hY : Measurable Y)
    (m : ℕ → EuclideanSpace ℝ (Fin d)) (K : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (hG : ∀ n, GaussianCharacteristicParameters (P.map (X n)) (m n) (K n))
    (hY2 : MemLp Y 2 P) (hconv : Tendsto (fun n => eLpNorm (X n - Y) 2 P) atTop (𝓝 0))
    (q : ℝ) (hq : 1 ≤ q) :
    Tendsto (fun n => ∫ ω, ‖X n ω‖ ^ q ∂P) atTop (𝓝 (∫ ω, ‖Y ω‖ ^ q ∂P)) ∧
    BddAbove (Set.range (fun n => ∫ ω, ‖X n ω‖ ^ q ∂P)) := by
  have hq₀ : 0 ≤ q := zero_le_one.trans hq
  obtain ⟨hm, hK, hLaw, -⟩ :=
    gvec_full_source_named_parameters P X Y hX hY m K hG hY2 hconv
  have hGY := gvec_hasGaussianLaw_limit X Y hX hY (fun n =>
    ⟨(hX n).aemeasurable, gaussianScalarTests_isGaussian
      (gaussianAffineIid_scalarTests (gaussianCharacteristic_affineIid (hG n)))⟩) hY2 hconv
  let param (n : ℕ) : GaussianParameters d := (m n, ⟨K n, (hG n).1⟩)
  let limit : GaussianParameters d := (sourceGvecMean P Y, ⟨_, (gvec_gaussian_actual_law Y hY hGY).1.1⟩)
  have hlim : Tendsto param atTop (𝓝 limit) :=
    hm.prodMk_nhds (tendsto_subtype_rng.mpr hK)
  have H := ((gaussian_source_absolute_moment_continuous d q hq).tendsto limit).comp hlim
  have hmoment (Z : Ω → EuclideanSpace ℝ (Fin d)) (hZ : Measurable Z) :
      (∫ z, ‖z‖ ^ q ∂(P.map Z)) = ∫ ω, ‖Z ω‖ ^ q ∂P :=
    integral_map hZ.aemeasurable (by fun_prop)
  have heq (n : ℕ) := hmoment (X n) (hX n)
  simp_rw [gaussianCharacteristic_canonicalLaw (hG _)] at heq
  have hend := hmoment Y hY
  rw [hLaw] at hend
  change Tendsto (fun n => ∫ z, ‖z‖ ^ q ∂(multivariateGaussian (m n) (K n))) atTop
    (𝓝 (∫ z, ‖z‖ ^ q ∂(multivariateGaussian (sourceGvecMean P Y) (sourceGvecCov P Y)))) at H
  simp_rw [heq, hend] at H
  exact ⟨H, H.bddAbove_range⟩

end ProSto.Brownian
