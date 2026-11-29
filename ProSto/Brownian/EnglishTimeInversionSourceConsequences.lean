import ProSto.Brownian.BmTimeInversionFirstZeroInfimum
import ProSto.Brownian.SourceArchivedLevelRecurrence
import ProSto.Brownian.MBSLLNAllPositiveMomentsLp

/-! Time inversion at the original Brownian path: accumulation of its zeros,
the reciprocal converse to the strong law, and positive finite Lᵖ modes. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

theorem english_time_inversion_original_zeros {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P)
    (hm : ∀ t, Measurable (B t)) :
    ∀ᵐ ω ∂P, (∀ R : ℝ≥0, ∃ u, R < u ∧ B u ω = 0) ∧
      (∀ ε : ℝ≥0, 0 < ε → ∃ t, 0 < t ∧ t < ε ∧ B t ω = 0) ∧
      (⨅ t : ℝ≥0, ⨅ (_ : 0 < t ∧ B t ω = 0), (t:ℝ≥0∞)) = 0 := by
  let Y := timeInvertedPath B
  have hmY (t : ℝ≥0) : Measurable (Y t) := measurable_const.mul (hm _)
  filter_upwards [brownian_hits_every_level_after_cutoffs hB hm,
    brownian_hits_every_level_after_cutoffs (timeInverted_isBrownianReal hB) hmY] with ω h₁ h₂
  have hz (ε : ℝ≥0) (he : 0 < ε) : ∃ t, 0 < t ∧ t < ε ∧ B t ω = 0 := by
    obtain ⟨t,ht,hε,hY⟩ := timeInverted_zeros_arbitrarily_close (B := Y) ω (h₂ 0) ε he
    refine ⟨t,ht,hε,?_⟩
    simpa [Y,timeInvertedPath,NNReal.coe_inv,inv_inv,← mul_assoc,ht.ne'] using hY
  refine ⟨h₁ 0,hz,le_antisymm ?_ bot_le⟩
  apply le_of_forall_gt
  intro a ha
  obtain ⟨b,hb,hba⟩ := exists_between ha
  have hbt : b ≠ ∞ := (hba.trans_le le_top).ne
  obtain ⟨t,ht,hlt,hzero⟩ := hz b.toNNReal (ENNReal.toNNReal_pos hb.ne' hbt)
  apply lt_of_le_of_lt (iInf_le_of_le t (iInf_le_of_le ⟨ht,hzero⟩ le_rfl))
  exact ((ENNReal.coe_lt_coe.mpr hlt).trans (by rw [ENNReal.coe_toNNReal hbt]; exact hba))

theorem english_time_inversion_continuous_zero_iff_ratio {Ω : Type*}
    (B : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    ContinuousAt (timeInvertedPath B · ω) 0 ↔
      Tendsto (fun t : ℝ≥0 => B t ω / (t:ℝ)) atTop (𝓝 0) := by
  refine ⟨fun hc => ?_,timeInvertedPath_continuousAt_zero_of_ratio_tendsto B ω⟩
  have h := hc.tendsto.comp (tendsto_inv_atTop_zero (𝕜 := ℝ≥0))
  simpa only [Function.comp_def,timeInvertedPath,NNReal.coe_inv,inv_inv,NNReal.coe_zero,
    zero_mul,mul_zero,div_eq_mul_inv,mul_comm] using h

theorem english_time_inversion_small_time_moments {Ω : Type*} [MeasurableSpace Ω]
    (B : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (hB : IsBrownianReal B P) (p : ℝ) (hp : 0 < p) :
    (∀ t : ℝ≥0, MemLp (timeInvertedPath B t) (ENNReal.ofReal p) P) ∧
    Tendsto (fun t => lpNorm (timeInvertedPath B t) (ENNReal.ofReal p) P)
      (𝓝[>] (0:ℝ≥0)) (𝓝 0) ∧
    TendstoInMeasure P (timeInvertedPath B) (𝓝[>] (0:ℝ≥0)) (fun _ => 0) := by
  have he (t : ℝ≥0) : timeInvertedPath B t = fun ω => B t⁻¹ ω / ((t⁻¹ : ℝ≥0):ℝ) := by
    funext ω
    simp only [timeInvertedPath,NNReal.coe_inv,div_eq_mul_inv,inv_inv,mul_comm]
  refine ⟨fun t => ?_,?_,?_⟩
  · by_cases ht : t = 0
    · subst t
      rw [show timeInvertedPath B 0 = (0 : Ω → ℝ) from funext (fun ω => by simp [timeInvertedPath])]
      exact MemLp.zero
    · rw [he]
      exact brownian_ratio_memLp hB t⁻¹ (inv_ne_zero ht) p hp
  · simpa only [he,Function.comp_def] using
      ((brownian_ratio_lpNorm_tendsto_zero hB p hp).comp tendsto_inv_nhdsGT_zero)
  · intro ε hε
    simpa only [he,Function.comp_def] using
      ((brownian_ratio_tendstoInMeasure hB p hp ε hε).comp tendsto_inv_nhdsGT_zero)

theorem english_time_inversion_product_expectation {Ω : Type*} [MeasurableSpace Ω]
    (B : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (hB : IsBrownianReal B P) (s t : ℝ≥0) :
    (∫ ω, timeInvertedPath B s ω * timeInvertedPath B t ω ∂P) = min (s:ℝ) t := by
  have h := timeInverted_covariance hB.toIsPreBrownianReal s t
  simpa only [covariance,timeInverted_mean_zero hB.toIsPreBrownianReal,sub_zero] using h

end ProSto.Brownian
