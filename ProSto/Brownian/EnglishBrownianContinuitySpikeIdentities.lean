import ProSto.Brownian.EnglishBrownianContinuitySpikeModel
import ProSto.Brownian.EnglishBrownianContinuityFixedTimeTransfer

/-! All four printed fixed-time characterization clauses hold for the actual
spiked model, while its paths fail continuity everywhere. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

theorem englishBrownianSpiked_bare_filtered :
    IsEnglishFilteredBrownianBare 1 englishBrownianSpikeLaw englishBrownianSpikeFiltration englishBrownianSpiked :=
  englishFilteredBrownian_bare_of_fixed_time_modification (brownian_source_vector_model 1)
    englishBrownianSpiked_adapted englishBrownianSpiked_fixed_time_ae

theorem englishBrownianSpiked_fourier_martingale (freq : Fin 1 → ℝ) :
    Martingale (sourceBrownianFourierExponential englishBrownianSpiked freq)
      englishBrownianSpikeFiltration englishBrownianSpikeLaw :=
  englishFilteredBrownian_fourier_of_fixed_time_modification (brownian_source_vector_model 1)
    englishBrownianSpiked_adapted englishBrownianSpiked_fixed_time_ae freq

theorem englishBrownianSpiked_laplace_martingale (freq : Fin 1 → ℝ) :
    Martingale (sourceBrownianLaplaceExponential englishBrownianSpiked freq)
      englishBrownianSpikeFiltration englishBrownianSpikeLaw :=
  englishFilteredBrownian_laplace_of_fixed_time_modification (brownian_source_vector_model 1)
    englishBrownianSpiked_adapted englishBrownianSpiked_fixed_time_ae freq

theorem englishBrownianSpiked_conditional_fourier :
    sourceBrownianConditionalFourierCondition englishBrownianSpikeLaw englishBrownianSpikeFiltration
      englishBrownianSpiked := by
  intro s t hst freq
  exact source_fourier_martingale_conditional englishBrownianSpikeLaw englishBrownianSpikeFiltration
    englishBrownianSpiked englishBrownianSpiked_adapted freq
    (englishBrownianSpiked_fourier_martingale freq) s t hst.le

theorem englishBrownianSpiked_path_differs (ω : EnglishBrownianSpikeSample) :
    ∃ t, englishBrownianSpiked t ω ≠ brownianSourceVectorModel 1 t ω := by
  refine ⟨englishBrownianSpikeClock ω,?_⟩
  intro he
  have hh := congrFun he (0 : Fin 1)
  simp only [englishBrownianSpiked,englishBrownianSingleSpike,ite_true,Pi.add_apply,Pi.one_apply] at hh
  linarith

theorem englishBrownianSpiked_not_indistinguishable :
    ¬ (∀ᵐ ω ∂englishBrownianSpikeLaw, ∀ t, englishBrownianSpiked t ω = brownianSourceVectorModel 1 t ω) := by
  intro h
  obtain ⟨ω,hω⟩ := h.exists
  obtain ⟨t,ht⟩ := englishBrownianSpiked_path_differs ω
  exact ht (hω t)

theorem englishBrownianSpiked_not_ae_continuous :
    ¬ (∀ᵐ ω ∂englishBrownianSpikeLaw, Continuous (fun t => englishBrownianSpiked t ω)) := by
  intro h
  obtain ⟨ω,hω⟩ := h.exists
  exact englishBrownianSpiked_not_continuous ω hω

theorem englishBrownianSpiked_not_source_filtered :
    ¬ IsSourceFilteredBrownian 1 englishBrownianSpikeLaw englishBrownianSpikeFiltration englishBrownianSpiked :=
  fun h => englishBrownianSpiked_not_ae_continuous h.continuous_ae

end ProSto.Brownian
