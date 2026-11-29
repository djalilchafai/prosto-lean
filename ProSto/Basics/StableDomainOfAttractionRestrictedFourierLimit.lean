import ProSto.Basics.StableDomainOfAttractionRestrictedJumpWeakLimit
import ProSto.Basics.StableLevyContinuousCharacteristicKernel
import ProSto.Basics.StableLevyTruncatedProbabilityApproximation

/-! Convergence of the actual compensated Fourier integrals away from
zero, derived from the original restricted-jump weak limit. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

theorem stableDomain_finite_integral_normalize (Q : FiniteMeasure ℝ) (f : ℝ → ℂ) :
    (∫ x, f x ∂(Q : Measure ℝ)) =
      ((Q.mass : ℝ) : ℂ)*(∫ x, f x ∂(Q.normalize : Measure ℝ)) := by
  have he := congrArg (fun M : FiniteMeasure ℝ => (M : Measure ℝ)) Q.self_eq_mass_smul_normalize
  rw [FiniteMeasure.toMeasure_smul] at he
  change (Q : Measure ℝ) = Q.mass • (Q.normalize : Measure ℝ) at he
  rw [he,integral_smul_nnreal_measure,NNReal.smul_def,Complex.real_smul]

theorem stableDomain_restricted_fourier_limit (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {α p : ℝ} (h : StableDomainOfAttractionTails μ α p) (a : ℕ → ℝ)
    (ha : StableDomainOfAttractionNormalization μ a) (ε t : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => ∫ x, stableLevyContinuousCharacteristicKernel t x
      ∂(stableDomainRestrictedJumpFiniteMeasure μ a ε n : Measure ℝ)) atTop
      (𝓝 (∫ x, stableLevyContinuousCharacteristicKernel t x ∂stableLevyTruncatedJumpMeasure α p ε)) := by
  have hw := stableDomain_restricted_jump_weak_limit μ h a ha ε hε
  have ht := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hw
    (stableLevyContinuousCharacteristicTest t)
  have hm : Tendsto (fun n => ((stableDomainRestrictedJumpFiniteMeasure μ a ε n).mass : ℝ))
      atTop (𝓝 (ε^(-α))) := by
    simp_rw [stableDomainRestrictedJumpFiniteMeasure_mass μ a ε _ (ha.positive _)]
    exact stableDomain_scaled_tail_limit μ h a ha ε hε
  have hmc := Complex.continuous_ofReal.continuousAt.tendsto.comp hm
  have hh := hmc.mul ht
  have hr : (stableLevyTruncatedIntensity α p ε : ℝ) = ε^(-α) := by
    change (stableLevyTruncatedJumpMeasure α p ε univ).toReal = _
    rw [stableLevyTruncatedJumpMeasure_mass α p ε h.alpha_pos
      h.balance_nonneg h.balance_le_one hε,ENNReal.toReal_ofReal (rpow_pos_of_pos hε _).le]
  have he : (∫ x, stableLevyContinuousCharacteristicKernel t x ∂stableLevyTruncatedJumpMeasure α p ε) =
      ((ε^(-α) : ℝ) : ℂ)*(∫ x, stableLevyContinuousCharacteristicKernel t x
        ∂stableLevyTruncatedJumpLaw α p ε) := by
    rw [← stableLevyTruncatedJumpLaw_recover_measure α p ε h.alpha_pos
      h.balance_nonneg h.balance_le_one hε,integral_smul_nnreal_measure,
      NNReal.smul_def,Complex.real_smul,hr]
  rw [he]
  have he' (n : ℕ) := stableDomain_finite_integral_normalize
    (stableDomainRestrictedJumpFiniteMeasure μ a ε n) (stableLevyContinuousCharacteristicKernel t)
  simp_rw [he']
  exact hh

end ProSto.Basics
