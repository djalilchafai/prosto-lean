import ProSto.Brownian.EnglishBrownianContinuitySpikeIdentities

/-! The same countermodel satisfies the bare clauses even for its own actual
natural filtration. The natural sigma spaces are derived from the actual
adapted process; no equality of raw sigma spaces under modification is assumed. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

def englishBrownianSpikedNaturalFiltration :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace EnglishBrownianSpikeSample) :=
  Filtration.natural englishBrownianSpiked (fun t =>
    ((englishBrownianSpiked_adapted t).mono (englishBrownianSpikeFiltration.le t) le_rfl).stronglyMeasurable)

theorem englishBrownianSpiked_natural_adapted (t : ℝ≥0) :
    Measurable[englishBrownianSpikedNaturalFiltration t] (englishBrownianSpiked t) :=
  (Filtration.stronglyAdapted_natural (fun t =>
    ((englishBrownianSpiked_adapted t).mono (englishBrownianSpikeFiltration.le t) le_rfl).stronglyMeasurable) t).measurable

theorem englishBrownianSpiked_natural_le (t : ℝ≥0) :
    englishBrownianSpikedNaturalFiltration t ≤ englishBrownianSpikeFiltration t := by
  change (⨆ s ≤ t, MeasurableSpace.comap (englishBrownianSpiked s) inferInstance) ≤ _
  refine iSup₂_le (fun s hst => ?_)
  exact (measurable_iff_comap_le.mp (englishBrownianSpiked_adapted s)).trans
    (englishBrownianSpikeFiltration.mono hst)

theorem englishBrownianSpiked_natural_bare_filtered :
    IsEnglishFilteredBrownianBare 1 englishBrownianSpikeLaw englishBrownianSpikedNaturalFiltration
      englishBrownianSpiked := by
  refine ⟨englishBrownianSpiked_natural_adapted,englishBrownianSpiked_bare_filtered.zero_ae,
    englishBrownianSpiked_bare_filtered.increment_law,?_⟩
  intro s t hst
  exact indep_of_indep_of_le_right (englishBrownianSpiked_bare_filtered.increment_indep s t hst)
    (englishBrownianSpiked_natural_le s)

theorem englishBrownian_martingale_restrict_filtration
    {Ω E : Type*} [mΩ : MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {F G : Filtration ℝ≥0 mΩ}
    {M : ℝ≥0 → Ω → E} (hM : Martingale M F P) (hG : StronglyAdapted G M)
    (hle : ∀ t, G t ≤ F t) : Martingale M G P := by
  refine ⟨hG,fun s t hst => ?_⟩
  calc
    P[M t | G s] =ᵐ[P] P[P[M t | F s] | G s] :=
      (condExp_condExp_of_le (hle s) (F.le s)).symm
    _ =ᵐ[P] P[M s | G s] := condExp_congr_ae (hM.condExp_ae_eq hst)
    _ =ᵐ[P] M s := Filter.EventuallyEq.of_eq
      (condExp_of_stronglyMeasurable (G.le s) (hG s) (hM.integrable s))

theorem englishBrownianSpiked_natural_fourier_martingale (freq : Fin 1 → ℝ) :
    Martingale (sourceBrownianFourierExponential englishBrownianSpiked freq)
      englishBrownianSpikedNaturalFiltration englishBrownianSpikeLaw := by
  apply englishBrownian_martingale_restrict_filtration (englishBrownianSpiked_fourier_martingale freq)
    _ englishBrownianSpiked_natural_le
  intro t
  have hm : Measurable (fun x : Fin 1 → ℝ => Complex.exp
      ((sourceBrownianDot freq x : ℂ)*Complex.I+
        ((sourceBrownianFrequencySquare freq*(t:ℝ)/2:ℝ):ℂ))) := by
    unfold sourceBrownianDot
    fun_prop
  exact (hm.comp (englishBrownianSpiked_natural_adapted t)).stronglyMeasurable

theorem englishBrownianSpiked_natural_laplace_martingale (freq : Fin 1 → ℝ) :
    Martingale (sourceBrownianLaplaceExponential englishBrownianSpiked freq)
      englishBrownianSpikedNaturalFiltration englishBrownianSpikeLaw := by
  apply englishBrownian_martingale_restrict_filtration (englishBrownianSpiked_laplace_martingale freq)
    _ englishBrownianSpiked_natural_le
  intro t
  have hm : Measurable (fun x : Fin 1 → ℝ => Real.exp
      (sourceBrownianDot freq x-sourceBrownianFrequencySquare freq*(t:ℝ)/2)) := by
    unfold sourceBrownianDot
    fun_prop
  exact (hm.comp (englishBrownianSpiked_natural_adapted t)).stronglyMeasurable

theorem englishBrownianSpiked_natural_conditional_fourier :
    sourceBrownianConditionalFourierCondition englishBrownianSpikeLaw englishBrownianSpikedNaturalFiltration
      englishBrownianSpiked := by
  intro s t hst freq
  exact source_fourier_martingale_conditional englishBrownianSpikeLaw englishBrownianSpikedNaturalFiltration
    englishBrownianSpiked englishBrownianSpiked_natural_adapted freq
    (englishBrownianSpiked_natural_fourier_martingale freq) s t hst.le

end ProSto.Brownian
