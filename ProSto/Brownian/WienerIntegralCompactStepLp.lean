import ProSto.Brownian.WienerIntegralStepPaths
import ProSto.Brownian.WienerIntegralContinuousDoob
import ProSto.Brownian.WienerIntegralInnerIdentity

/-! The exact sup-norm Doob control of actual continuous step integrals,
and their membership in L²(Ω; C([0,T])). This is the source uniform-Cauchy
estimate before completion of the continuous step processes. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology InnerProductSpace
set_option autoImplicit false
noncomputable section
namespace ProSto.Brownian
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P) (hBm : ∀ t,Measurable (B t))

def sourceWienerCompactStep (T : ℝ≥0) (a : SourceWienerStepCoefficients) (ω : Ω) : C(Icc (0 : ℝ≥0) T,ℝ) :=
  (sourceWienerStepPath P B hB hBm a ω).comp ⟨Subtype.val,continuous_subtype_val⟩

theorem sourceWienerCompactStep_measurable (T : ℝ≥0) (a : SourceWienerStepCoefficients) :
    Measurable (sourceWienerCompactStep P B hB hBm T a) :=
  ContinuousMap.measurable_iff_eval.mpr fun t => (ContinuousMap.measurable_eval t.val).comp
    (sourceWienerStepPath_measurable P B hB hBm a)

theorem sourceWienerMartingale_second_moment (f : SourceWienerHilbert) (T : ℝ≥0) :
    (∫ ω,(sourceWienerMartingale P B hB hBm f T ω)^2 ∂P) = ‖sourceWienerPast T f‖^2 := by
  rw [← real_inner_self_eq_norm_sq (sourceWienerPast T f),← sourceWienerIntegral_product_integral P B hB]
  apply integral_congr_ae
  filter_upwards [sourceWienerMartingale_ae P B hB hBm f T] with ω hω
  rw [hω,pow_two]

theorem sourceWienerCompactStep_lintegral_bound (T : ℝ≥0) (a : SourceWienerStepCoefficients) :
    ∫⁻ ω,ENNReal.ofReal (‖sourceWienerCompactStep P B hB hBm T a ω‖^2) ∂P ≤
      ENNReal.ofReal (4 * ‖sourceWienerStepIntegrand a‖^2) := by
  letI := hB.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  have hh := sourceWiener_continuous_doob P (sourceWienerIntegralFiltration B hBm)
    (sourceWienerMartingale P B hB hBm (sourceWienerStepIntegrand a))
    (sourceWienerMartingale_isMartingale P B hB hBm _) T (sourceWienerCompactStep P B hB hBm T a)
    (fun t => (sourceWienerStepPath_ae P B hB hBm a t).trans (sourceWienerMartingale_ae P B hB hBm _ t).symm)
    (fun t => (Lp.memLp (sourceWienerIntegral P B hB (sourceWienerStepIntegrand a))).condExp (by norm_num))
  rw [sourceWienerMartingale_second_moment] at hh
  refine hh.trans (ENNReal.ofReal_le_ofReal ?_)
  have hn := sourceWienerRestrict_norm_le (Ioc (0 : ℝ) T) measurableSet_Ioc (sourceWienerStepIntegrand a)
  change ‖sourceWienerPast T (sourceWienerStepIntegrand a)‖ ≤ ‖sourceWienerStepIntegrand a‖ at hn
  exact mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hn) (by norm_num)

theorem sourceWienerCompactStep_memLp (T : ℝ≥0) (a : SourceWienerStepCoefficients) :
    MemLp (sourceWienerCompactStep P B hB hBm T a) 2 P := by
  have hm : AEStronglyMeasurable (sourceWienerCompactStep P B hB hBm T a) P :=
    (sourceWienerCompactStep_measurable P B hB hBm T a).aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  refine ⟨hm.norm.pow 2, (hasFiniteIntegral_iff_ofReal (ae_of_all _ (fun ω => sq_nonneg _))).mpr ?_⟩
  exact lt_of_le_of_lt (sourceWienerCompactStep_lintegral_bound P B hB hBm T a) ENNReal.ofReal_lt_top

def sourceWienerCompactStepLp (T : ℝ≥0) (a : SourceWienerStepCoefficients) : Lp C(Icc (0 : ℝ≥0) T,ℝ) 2 P :=
  (sourceWienerCompactStep_memLp P B hB hBm T a).toLp (sourceWienerCompactStep P B hB hBm T a)

theorem sourceWiener_memLp_norm_sq {E : Type*} [NormedAddCommGroup E] (F : Ω → E) (hF : MemLp F 2 P) :
    (∫ ω,‖F ω‖^2 ∂P) = ‖hF.toLp F‖^2 := by
  let g := hF.norm.toLp (fun ω => ‖F ω‖)
  have hn : ‖g‖ = ‖hF.toLp F‖ := by simp only [g,Lp.norm_toLp,eLpNorm_norm F hF.aestronglyMeasurable]
  rw [← hn,← real_inner_self_eq_norm_sq g,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hF.norm.coeFn_toLp] with ω hω
  simp only [g] at *
  rw [hω]
  simp [pow_two]

theorem sourceWienerCompactStepLp_norm_le (T : ℝ≥0) (a : SourceWienerStepCoefficients) :
    ‖sourceWienerCompactStepLp P B hB hBm T a‖ ≤ 2 * ‖sourceWienerStepIntegrand a‖ := by
  have hb := sourceWienerCompactStep_lintegral_bound P B hB hBm T a
  have hreal := (ofReal_integral_eq_lintegral_ofReal
    ((memLp_two_iff_integrable_sq_norm (sourceWienerCompactStep_measurable P B hB hBm T a).aestronglyMeasurable).mp
      (sourceWienerCompactStep_memLp P B hB hBm T a)) (ae_of_all _ (fun ω => sq_nonneg _)))
  rw [← hreal] at hb
  have hbi := (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ 4 * ‖sourceWienerStepIntegrand a‖^2)).mp hb
  rw [sourceWiener_memLp_norm_sq] at hbi
  change ‖sourceWienerCompactStepLp P B hB hBm T a‖^2 ≤ 4 * ‖sourceWienerStepIntegrand a‖^2 at hbi
  nlinarith [norm_nonneg (sourceWienerCompactStepLp P B hB hBm T a),norm_nonneg (sourceWienerStepIntegrand a)]

end ProSto.Brownian
