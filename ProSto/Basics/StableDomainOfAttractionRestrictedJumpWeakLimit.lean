import ProSto.Basics.StableLevyTruncatedCdf
import ProSto.Basics.StableDomainOfAttractionWeakFromCdf

/-! Actual weak convergence of original-law jumps conditioned to lie
away from zero. All tail/CDF/atom limits are derived from the original
regular-variation hypotheses. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology ENNReal
noncomputable section
namespace ProSto.Basics

def stableLevyTruncatedJumpProbabilityMeasure (α p ε : ℝ)
    (hα : 0 < α) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hε : 0 < ε) : ProbabilityMeasure ℝ :=
  ⟨stableLevyTruncatedJumpLaw α p ε,
    stableLevyTruncatedJumpLaw_probability α p ε hα hp0 hp1 hε⟩

theorem stableLevyTruncatedJumpLaw_real_cdf (α p ε x : ℝ)
    (hα : 0 < α) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hε : 0 < ε) :
    (stableLevyTruncatedJumpLaw α p ε).real (Iic x) =
      (ε^(-α))⁻¹*stableDomainRestrictedLimitCdf α p ε x := by
  rw [measureReal_def,stableLevyTruncatedJumpLaw,Measure.smul_apply,smul_eq_mul,
    ENNReal.toReal_mul,ENNReal.toReal_inv,
    stableLevyTruncatedJumpMeasure_mass α p ε hα hp0 hp1 hε,
    ENNReal.toReal_ofReal (rpow_pos_of_pos hε _).le]
  change (ε^(-α))⁻¹*(stableLevyTruncatedJumpMeasure α p ε).real (Iic x) = _
  rw [stableLevyTruncatedJumpMeasure_cdf α p ε x hα hp0 hp1 hε]

theorem stableDomain_restricted_jump_weak_limit (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {α p : ℝ} (h : StableDomainOfAttractionTails μ α p) (a : ℕ → ℝ)
    (ha : StableDomainOfAttractionNormalization μ a) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (stableDomainRestrictedJumpProbability μ a ε) atTop
      (𝓝 (stableLevyTruncatedJumpProbabilityMeasure α p ε h.alpha_pos
        h.balance_nonneg h.balance_le_one hε)) := by
  apply stableDomain_probability_weak_of_cdf_real
  intro x
  have hmass : Tendsto (fun n => ((stableDomainRestrictedJumpFiniteMeasure μ a ε n).mass : ℝ))
      atTop (𝓝 (ε^(-α))) := by
    simp_rw [stableDomainRestrictedJumpFiniteMeasure_mass μ a ε _ (ha.positive _)]
    exact stableDomain_scaled_tail_limit μ h a ha ε hε
  have hh := (hmass.inv₀ (rpow_pos_of_pos hε (-α)).ne').mul
    (stableDomain_restricted_cdf_limit μ h a ha ε x hε)
  change Tendsto (fun n => (stableDomainRestrictedJumpProbability μ a ε n : Measure ℝ).real (Iic x))
    atTop (𝓝 ((stableLevyTruncatedJumpLaw α p ε).real (Iic x)))
  rw [stableLevyTruncatedJumpLaw_real_cdf α p ε x h.alpha_pos
    h.balance_nonneg h.balance_le_one hε]
  apply hh.congr'
  filter_upwards [stableDomainRestrictedJumpFiniteMeasure_nonzero_eventually μ h a ha ε hε] with n hn
  exact (stableDomainRestrictedJumpProbability_measureReal μ a ε n hn (Iic x)).symm

end ProSto.Basics
