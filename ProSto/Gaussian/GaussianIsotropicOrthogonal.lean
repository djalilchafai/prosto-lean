import ProSto.Gaussian.MaxwellOriginalLawRecovery
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! Gaussian-only orthogonal invariance: no product or diagonal-covariance
hypothesis. Invariance forces centering, and orthogonal transitivity transports
the actual characteristic function to any fixed unit ray. -/
open MeasureTheory ProbabilityTheory InnerProductSpace
noncomputable section
namespace ProSto.Gaussian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem gaussianIsotropic_invariant_mean_zero (μ : Measure E) [IsGaussian μ]
    (hInv : ∀ U : E ≃ₗᵢ[ℝ] E, μ.map U=μ) : (∫ x, x ∂μ)=0 := by
  let U : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.neg ℝ
  have hh : (∫ x, x ∂μ)=-(∫ x, x ∂μ) := by
    calc
      _ = ∫ x, x ∂μ.map U := by rw [hInv U]
      _ = _ := by
        change (∫ x, id x ∂μ.map U)=_
        rw [integral_map U.continuous.measurable.aemeasurable measurable_id.aestronglyMeasurable]
        simpa [U] using (integral_neg (fun x : E => x))
  have hz : (2:ℝ) • (∫ x, x ∂μ)=0 := by
    rw [two_smul]
    calc
      _ = (∫ x, x ∂μ)+(-(∫ x, x ∂μ)) := congrArg (fun z => (∫ x, x ∂μ)+z) hh
      _ = 0 := add_neg_cancel _
  exact (smul_eq_zero.mp hz).resolve_left (by norm_num)

theorem gaussianIsotropic_invariant_charFun (μ : Measure E) [IsFiniteMeasure μ]
    (hInv : ∀ U : E ≃ₗᵢ[ℝ] E, μ.map U=μ) (U : E ≃ₗᵢ[ℝ] E) (t : E) :
    charFun μ (U t)=charFun μ t := by
  calc
    _ = charFun (μ.map U) (U t) := by rw [hInv U]
    _ = _ := by
      rw [charFun_apply,integral_map U.continuous.measurable.aemeasurable (by fun_prop),charFun_apply]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun x => by
        change Complex.exp ((inner ℝ (U x) (U t) : ℝ)*Complex.I)=Complex.exp ((inner ℝ x t : ℝ)*Complex.I)
        rw [U.inner_map_map])

theorem gaussianIsotropic_invariant_charFun_unit_ray (μ : Measure E) [IsGaussian μ]
    (hInv : ∀ U : E ≃ₗᵢ[ℝ] E, μ.map U=μ) (e : E) (he : ‖e‖=1) (t : E) :
    charFun μ t=Complex.exp (-(covarianceBilin μ e e * ‖t‖^2 : ℝ)/2 : ℂ) := by
  have hn : ‖t‖=‖‖t‖ • e‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),he,mul_one]
  let U := (Submodule.span ℝ {t-‖t‖ • e})ᗮ.reflection
  have ht : U t=‖t‖ • e := Submodule.reflection_sub hn
  have hc := gaussianIsotropic_invariant_charFun μ hInv U t
  rw [ht] at hc
  rw [← hc,IsGaussian.charFun_eq']
  have hm : (∫ x, id x ∂μ)=0 := by simpa using gaussianIsotropic_invariant_mean_zero μ hInv
  rw [hm]
  have hcov : covarianceBilin μ (‖t‖ • e) (‖t‖ • e)=covarianceBilin μ e e*‖t‖^2 := by
    simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
    ring
  rw [hcov,inner_zero_right]
  push_cast
  ring_nf

end ProSto.Gaussian
