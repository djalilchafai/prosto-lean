import ProSto.Brownian.EnglishBrownianContinuityNaturalFiltration

/-! D07 is a source-reading distinction, not an unqualified claim that the
English text is false. English387–394 can inherit the explicit continuous
standing hypothesis of English322–326; French401–407 repeats it explicitly.
The bare-clause reading alone admits this actual discontinuous countermodel.
The inherited-continuity reading is retained by the labelled companion and
accepted original characterization theorem. No Markov or whole-region closure. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

theorem englishFilteredBrownian_bare_continuity_source_counterexample :
    IsProbabilityMeasure englishBrownianSpikeLaw ∧
    IsEnglishFilteredBrownianBare 1 englishBrownianSpikeLaw englishBrownianSpikedNaturalFiltration
      englishBrownianSpiked ∧
    sourceBrownianConditionalFourierCondition englishBrownianSpikeLaw englishBrownianSpikedNaturalFiltration
      englishBrownianSpiked ∧
    (∀ freq, Martingale (sourceBrownianFourierExponential englishBrownianSpiked freq)
      englishBrownianSpikedNaturalFiltration englishBrownianSpikeLaw) ∧
    (∀ freq, Martingale (sourceBrownianLaplaceExponential englishBrownianSpiked freq)
      englishBrownianSpikedNaturalFiltration englishBrownianSpikeLaw) ∧
    (∀ ω, ¬ Continuous (fun t => englishBrownianSpiked t ω)) ∧
    ¬ (∀ᵐ ω ∂englishBrownianSpikeLaw, Continuous (fun t => englishBrownianSpiked t ω)) :=
  ⟨inferInstance,englishBrownianSpiked_natural_bare_filtered,englishBrownianSpiked_natural_conditional_fourier,
    englishBrownianSpiked_natural_fourier_martingale,englishBrownianSpiked_natural_laplace_martingale,
    englishBrownianSpiked_not_continuous,englishBrownianSpiked_not_ae_continuous⟩

theorem englishFilteredBrownian_modification_not_indistinguishability_source :
    (∀ t, englishBrownianSpiked t =ᵐ[englishBrownianSpikeLaw] brownianSourceVectorModel 1 t) ∧
    (∀ ω, Continuous (fun t => brownianSourceVectorModel 1 t ω)) ∧
    ¬ (∀ᵐ ω ∂englishBrownianSpikeLaw, ∀ t,
      englishBrownianSpiked t ω = brownianSourceVectorModel 1 t ω) :=
  ⟨englishBrownianSpiked_fixed_time_ae,brownianSourceVectorModel_continuous 1,
    englishBrownianSpiked_not_indistinguishable⟩

theorem englishFilteredBrownian_inherited_continuity_companion
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → Fin d → ℝ}
    (hb : IsEnglishFilteredBrownianBare d P F B)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => B t ω)) : IsSourceFilteredBrownian d P F B :=
  englishFilteredBrownian_continuous_companion_iff.mpr ⟨hb,hc⟩

theorem englishFilteredBrownian_inherited_continuity_natural_characterization
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → Fin d → ℝ)
    (hm : ∀ t, Measurable (B t)) (h0 : ∀ᵐ ω ∂P, B 0 ω=0)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => B t ω)) :
    let F := Filtration.natural B (fun r => (hm r).stronglyMeasurable)
    List.TFAE [sourceBrownianFiniteIncrementCondition P B,
      sourceBrownianPastIncrementCondition P F B,sourceBrownianConditionalFourierCondition P F B,
      ∀ freq, Martingale (sourceBrownianFourierExponential B freq) F P,
      ∀ freq, Martingale (sourceBrownianLaplaceExponential B freq) F P] :=
  bmfourierlaplace_full_source_theorem P B hm h0 hc
end ProSto.Brownian
