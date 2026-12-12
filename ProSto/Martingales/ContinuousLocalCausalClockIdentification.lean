import ProSto.Martingales.ContinuousLocalCausalClockEnvelope
import ProSto.Martingales.ContinuousLocalSourceQuadraticVariation

/-! Identification of the causally adapted past envelope on continuous
increasing nonnegative source clocks. This is not a raw continuous-clock
regularization: the envelope may have right jumps on exceptional paths. -/
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
noncomputable section

 theorem continuousLocal_causalClockEnvelope_eq {Ω : Type*} (A : ℝ≥0 → Ω → ℝ)
    (K : ℝ) (hK : 0 ≤ K) (ω : Ω) (hc : Continuous (fun t  => A t ω))
    (hm : Monotone (fun t  => A t ω)) (h0 : A 0 ω = 0) (t : ℝ≥0) :
    continuousLocal_causalClockEnvelope A K t ω = ENNReal.ofReal (min K (A t ω)) :=  by
  have hnonneg (s : ℝ≥0) : 0 ≤ A s ω :=  by
    have h :=  hm (show (0 : ℝ≥0) ≤ s from bot_le)
    simpa only [h0] using h
  apply le_antisymm
  · apply iSup_le
    intro q
    by_cases hq : 0 ≤ (q : ℝ) ∧ (q : ℝ) < t
    · rw [ite_eq_left hq,max_eq_right (hnonneg _)]
      apply ENNReal.ofReal_le_ofReal
      exact min_le_min_left K (hm (Real.toNNReal_le_iff_le_coe.mpr hq.2.le))
    · rw [ite_eq_right hq]
      exact bot_le
  · by_cases ht : t = 0
    · subst t
      simp [continuousLocal_causalClockEnvelope_zero,h0,hK]
    · have htpos : (0 : ℝ) < t :=  by exact_mod_cast pos_iff_ne_zero.mpr ht
      let v : ℝ → ℝ≥0∞ :=  fun s  => ENNReal.ofReal (min K (A s.toNNReal ω))
      have hv : Continuous v :=  ENNReal.continuous_ofReal.comp
        (continuous_const.min (hc.comp continuous_real_toNNReal))
      have hvlim : Tendsto v (𝓝[<] (t : ℝ)) (𝓝 (ENNReal.ofReal (min K (A t ω)))) :=  by
        simpa only [v,Real.toNNReal_coe] using (hv.tendsto (t : ℝ)).mono_left (show 𝓝[<] (t : ℝ) ≤ 𝓝 (t : ℝ) from inf_le_left)
      apply le_of_tendsto hvlim
      filter_upwards [self_mem_nhdsWithin] with s hs
      change s < (t : ℝ) at hs
      by_cases hs0 : s ≤ 0
      · simp only [v,Real.toNNReal_of_nonpos hs0,h0,min_eq_right hK,ENNReal.ofReal_zero]
        exact bot_le
      · have hp : 0 < s :=  lt_of_not_ge hs0
        obtain ⟨q,hqs,hqt⟩ :=  exists_rat_btwn hs
        have hq0 : 0 ≤ (q : ℝ) :=  (hp.trans hqs).le
        have hb : v s  ≤  ENNReal.ofReal (min K (max 0 (A (q : ℝ).toNNReal ω))) :=  by
          apply ENNReal.ofReal_le_ofReal
          rw [max_eq_right (hnonneg _)]
          exact min_le_min_left K (hm (Real.toNNReal_mono hqs.le))
        exact hb.trans (le_iSup_of_le q (by rw [ite_eq_left ⟨hq0,hqt⟩]))

 theorem continuousLocal_causalClockEnvelope_eq_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)}
    {M A : ℝ≥0 → Ω → ℝ} (hA : IsSourceContinuousQuadraticVariation F P M A)
    (K : ℝ) (hK : 0 ≤ K) : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      continuousLocal_causalClockEnvelope A K t ω = ENNReal.ofReal (min K (A t ω)) :=  by
  filter_upwards [hA.continuous_ae,hA.monotone_ae,hA.zero_ae] with ω hc hm h0
  exact continuousLocal_causalClockEnvelope_eq A K hK ω hc hm h0

end
end ProSto.Martingales
