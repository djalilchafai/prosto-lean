import ProSto.Basics.StableDomainOfAttractionRestrictedFourierLimit
import ProSto.Basics.StableDomainOfAttractionScaledSecondMoment
import ProSto.Basics.StableLevyFourierCutoffError
import ProSto.Basics.StableLevyTruncatedSecondMoment

/-! The actual original-law compensated Fourier exponent limit. The
away-from-zero and small-jump interfaces are derived in preceding stages,
not assumed in the hypotheses of this theorem. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
noncomputable section
namespace ProSto.Basics

theorem stableDomain_fourier_exponent_limit (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {α p : ℝ} (h : StableDomainOfAttractionTails μ α p) (a : ℕ → ℝ)
    (ha : StableDomainOfAttractionNormalization μ a) (t : ℝ) :
    Tendsto (fun n => ∫ x, stableLevyContinuousCharacteristicKernel t x
      ∂stableDomainScaledJumpMeasure μ a n) atTop
      (𝓝 (stableLevyContinuousCharacteristicExponent α p t)) := by
  let C := stableLevyFourierQuadraticConstant t
  have hC : 0 < C := stableLevyFourierQuadraticConstant_pos t
  apply Metric.tendsto_nhds.mpr
  intro η hη
  obtain ⟨δ,hδ,hδ1,hsmall⟩ := stableDomain_small_jump_second_moment_uniform μ h a ha
    (η/(3*C)) (by positivity)
  let e : ℕ → ℝ := fun m => δ/((m : ℝ)+1)
  have hepos (m : ℕ) : 0 < e m := by dsimp [e]; positivity
  have hele (m : ℕ) : e m ≤ δ := by
    dsimp [e]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  have helim : Tendsto e atTop (𝓝 0) := tendsto_const_nhds.div_atTop
    (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have hβ : 0 < 2-α := sub_pos.mpr h.alpha_lt_two
  have hmoment : Tendsto (fun m => C*(α/(2-α))*(e m)^(2-α)) atTop (𝓝 0) := by
    have hh := ((Real.continuous_rpow_const hβ.le).tendsto 0).comp helim
    simpa only [Function.comp_def,zero_rpow hβ.ne',mul_zero] using hh.const_mul (C*(α/(2-α)))
  obtain ⟨m,hm⟩ := (hmoment.eventually (eventually_lt_nhds (show (0 : ℝ) < η/3 by positivity))).exists
  let ε := e m
  let G : ℕ → ℂ := fun n => ∫ x in {y : ℝ | ε < |y|},
    stableLevyContinuousCharacteristicKernel t x ∂stableDomainScaledJumpMeasure μ a n
  let L : ℂ := ∫ x, stableLevyContinuousCharacteristicKernel t x ∂stableLevyTruncatedJumpMeasure α p ε
  have hGL : Tendsto G atTop (𝓝 L) :=
    stableDomain_restricted_fourier_limit μ h a ha ε t (hepos m)
  have hlimiterr : ‖stableLevyContinuousCharacteristicExponent α p t-L‖ < η/3 := by
    have hs := stableLevy_truncated_second_moment α p ε h.alpha_pos h.alpha_lt_two
      h.balance_nonneg h.balance_le_one (hepos m)
    have hb := stableLevy_fourier_cutoff_error (stableLevyJumpMeasure α p) t ε
      (stableLevyContinuousCharacteristicKernel_integrable α p t h.alpha_pos h.alpha_lt_two
        h.balance_nonneg h.balance_le_one) hs.1
    rw [hs.2] at hb
    exact hb.trans_lt (by simpa only [mul_assoc] using hm)
  filter_upwards [hsmall ε (hepos m) (hele m),
    (Metric.tendsto_nhds.mp hGL) (η/3) (by positivity)] with n hn hgn
  have hKn : Integrable (stableLevyContinuousCharacteristicKernel t)
      (stableDomainScaledJumpMeasure μ a n) :=
    (stableLevyContinuousCharacteristicTest t).integrable (μ := stableDomainScaledJumpMeasure μ a n)
  have hBn := stableLevy_fourier_cutoff_error (stableDomainScaledJumpMeasure μ a n) t ε hKn
    (stableDomainTruncateSquare_integrable_finite _ ε (hepos m).le)
  rw [stableDomain_scaled_second_moment μ a n (ha.positive n) ε] at hBn
  have hB : ‖(∫ x, stableLevyContinuousCharacteristicKernel t x
      ∂stableDomainScaledJumpMeasure μ a n)-G n‖ ≤ η/3 := by
    apply hBn.trans
    change C*stableDomainScaledSmallSecondMoment μ a ε n ≤ _
    calc
      _ ≤ C*(η/(3*C)) := mul_le_mul_of_nonneg_left hn hC.le
      _ = η/3 := by field_simp
  have htriangle := dist_triangle
    (∫ x, stableLevyContinuousCharacteristicKernel t x ∂stableDomainScaledJumpMeasure μ a n)
    (G n) (stableLevyContinuousCharacteristicExponent α p t)
  have htriangle' := dist_triangle (G n) L (stableLevyContinuousCharacteristicExponent α p t)
  simp only [dist_eq_norm] at htriangle htriangle' hgn ⊢
  have hrev : ‖L-stableLevyContinuousCharacteristicExponent α p t‖ < η/3 := by
    rw [norm_sub_rev]
    exact hlimiterr
  linarith

end ProSto.Basics
