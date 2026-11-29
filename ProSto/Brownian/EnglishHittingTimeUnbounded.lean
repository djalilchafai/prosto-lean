import ProSto.Brownian.BmhitActualStoppedExponential
import ProSto.Brownian.BrownianMeasureCompletion
import ProSto.Brownian.BmdensInverseSquareLaw

/-! English 575–595 / French 589–608: essential unboundedness of the actual
first hit requires a nonzero level. Completion is internal, not a source premise. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology
namespace ProSto.Brownian

lemma englishHitting_zero_of_start {Ω : Type*} (B : ℝ≥0 → Ω → ℝ)
    (ω : Ω) (h0 : B 0 ω = 0) : brownianLevelHittingTime B 0 ω = 0 :=
  le_antisymm (brownianLevelHittingTime_le_of_hit B 0 ω 0 h0) bot_le

theorem englishHitting_zero_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) :
    brownianLevelHittingTime B 0 =ᵐ[P] 0 := by
  filter_upwards [hB.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω hω
  exact englishHitting_zero_of_start B ω hω

/-- The actual unmodified hitting time is null measurable on the original
space, even if its ambient sigma algebra is incomplete. -/
lemma englishHitting_nullMeasurable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t)) (a : ℝ) :
    NullMeasurable (brownianLevelHittingTime B a) P := by
  letI : MeasurableSpace (NullMeasurableSpace Ω P) := inferInstance
  letI : IsProbabilityMeasure P.completion := brownian_completion_isProbability P
  exact brownian_level_hit_measurable_complete P.completion B
    (brownian_completion_eval_measurable P B hm)
    (brownian_completion_isBrownian P hB).cont a

private lemma positive_hit_not_bounded_complete {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [P.IsComplete]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t))
    (a : ℝ) (ha : 0 < a) (M : ℝ) (hM : 0 ≤ M) :
    ¬ ∀ᵐ ω ∂P, ((brownianLevelHittingTime B a ω).toNNReal : ℝ) ≤ M := by
  intro hb
  let c := a / (M + 1)
  have hc : 0 < c := div_pos ha (by linarith)
  have hca : c * (M + 1) = a := div_mul_cancel₀ a (by linarith)
  have hs : Real.sqrt (2 * (c ^ 2 / 2)) = c := by
    rw [show 2 * (c ^ 2 / 2) = c ^ 2 by ring, Real.sqrt_sq hc.le]
  have hmeas := brownian_level_hit_real_measurable P B hm hB.cont a
  have hi : Integrable (fun ω => Real.exp (-(c ^ 2 / 2) *
      ((brownianLevelHittingTime B a ω).toNNReal : ℝ))) P := by
    apply Integrable.mono' (integrable_const (1 : ℝ))
      ((Real.continuous_exp.measurable.comp (measurable_const.mul hmeas)).aestronglyMeasurable)
    filter_upwards with ω
    change ‖Real.exp (-(c ^ 2 / 2) * ((brownianLevelHittingTime B a ω).toNNReal : ℝ))‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    have ht : 0 ≤ ((brownianLevelHittingTime B a ω).toNNReal : ℝ) := NNReal.coe_nonneg _
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) ht
  have hiLe := integral_mono_ae (integrable_const (Real.exp (-(c ^ 2 / 2) * M))) hi
    (hb.mono fun ω hω => Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hω (neg_nonpos.mpr (by positivity))))
  rw [integral_const, probReal_univ, one_smul,
    bmhit_actual_laplace hB hm a ha (c ^ 2 / 2) (by positivity), hs] at hiLe
  have hstrict : -(c ^ 2 / 2) * M > -a * c := by
    have hprod : 0 < c * c := mul_pos hc hc
    have : c * M < a := by nlinarith
    have := mul_lt_mul_of_pos_right this hc
    nlinarith
  exact (not_le_of_gt (Real.exp_lt_exp.mpr hstrict)) hiLe

/-- Actual original-space first-hit time is not essentially bounded at any
nonzero level. No completeness, pathwise-zero-start or hitting-law premise. -/
theorem frenchHitting_nonzero_not_bounded {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t))
    (a : ℝ) (ha : a ≠ 0) (M : ℝ≥0) :
    ¬ ∀ᵐ ω ∂P, brownianLevelHittingTime B a ω ≤ (M : ℝ≥0∞) := by
  intro hb
  letI : MeasurableSpace (NullMeasurableSpace Ω P) := inferInstance
  letI : IsProbabilityMeasure P.completion := brownian_completion_isProbability P
  have hBc := brownian_completion_isBrownian P hB
  have hmc := brownian_completion_eval_measurable P B hm
  have hb' : ∀ᵐ ω ∂P.completion,
      ((brownianLevelHittingTime B a ω).toNNReal : ℝ) ≤ (M : ℝ) := by
    have hbcomp : ∀ᵐ ω ∂P.completion, brownianLevelHittingTime B a ω ≤ (M : ℝ≥0∞) := hb
    filter_upwards [hbcomp] with ω hω
    exact_mod_cast (ENNReal.toNNReal_mono (by simp) hω)
  rcases lt_or_gt_of_ne ha with hneg | hpos
  · have hs : brownianLevelHittingTime (fun t ω => -B t ω) (-a) =
        brownianLevelHittingTime B a := by
      funext ω
      have hset : {t : ℝ≥0 | -B t ω = -a} = {t : ℝ≥0 | B t ω = a} := by
        ext t
        exact neg_inj
      unfold brownianLevelHittingTime
      rw [hset]
    apply positive_hit_not_bounded_complete hBc.neg (fun t => (hmc t).neg)
      (-a) (by linarith) (M : ℝ) M.coe_nonneg
    change ∀ᵐ ω ∂P.completion, ((brownianLevelHittingTime (fun t ω => -B t ω) (-a) ω).toNNReal : ℝ) ≤ (M : ℝ)
    rw [hs]
    exact hb'
  · exact positive_hit_not_bounded_complete hBc hmc a hpos (M : ℝ) M.coe_nonneg hb'

/-- Positive outer probability of exceeding every finite bound, including
M=0. This is stronger than merely the absence of a pointwise bound. -/
theorem frenchHitting_nonzero_tail_pos {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t))
    (a : ℝ) (ha : a ≠ 0) (M : ℝ≥0) :
    0 < P {ω | (M : ℝ≥0∞) < brownianLevelHittingTime B a ω} := by
  apply bot_lt_iff_ne_bot.mpr
  intro hz
  change P {ω | (M : ℝ≥0∞) < brownianLevelHittingTime B a ω} = 0 at hz
  apply frenchHitting_nonzero_not_bounded hB hm a ha M
  apply ae_iff.mpr
  simpa only [not_le] using hz

end ProSto.Brownian
