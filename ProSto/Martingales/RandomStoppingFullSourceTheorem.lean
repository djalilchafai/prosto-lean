import ProSto.Martingales.RandomStoppingSourceUniformIntegrability
import ProSto.Martingales.RandomStoppingTimeMartingaleExtensionUIAlmostSureFinite

/-!
# Full source random-time martingale identity under every stopping alternative

Source: `ch-martingales.tex:1289–1340`. Actual original stopping times and
the exact stopped sigma-algebra are retained. The source UI truncation and
moving-event proof is reused after both other alternatives have supplied
constructed integrable majorants; no stopped-value measurability is assumed.
-/
open MeasureTheory Filter
noncomputable section
namespace ProSto.Martingales

/-- The legacy source finite truncation is the actual stopped process. -/
theorem source_randomTimeTruncation_process_eq
    {Ω : Type*} (M : ℕ → Ω → ℝ) (R : Ω → WithTop ℕ) :
    (fun n ω => M (randomTimeTruncation R n ω) ω) = stoppedProcess M R := by
  funext n ω
  cases ht : R ω with
  | top =>
    rw [stoppedProcess_eq_of_le (by simp [ht])]
    simp only [randomTimeTruncation, ht, WithTop.untopD_top, min_self]
  | coe r =>
    rw [sourceStoppedProcess_of_finite_value M R n ω r (by simpa only [Nat.cast_withTop] using ht)]
    simp only [randomTimeTruncation, stoppedAt, ht, WithTop.untopD_coe]

/-- Finite extensions agree AE without asserting that they are stopping times. -/
theorem source_randomTimeFiniteExtension_ae_eq_stoppedValue
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (M : ℕ → Ω → ℝ) (R : Ω → WithTop ℕ)
    (hf : ∀ᵐ ω ∂μ, R ω ≠ ⊤) :
    (fun ω => M (randomTimeFiniteExtension R ω) ω) =ᵐ[μ] stoppedValue M R := by
  filter_upwards [hf] with ω hω
  cases ht : R ω with
  | top => exact (hω ht).elim
  | coe r => simp only [randomTimeFiniteExtension, stoppedValue, ht, WithTop.untopA, WithTop.untopD_coe]

/-- Complete active source theorem: both times may satisfy any of the
original bounded/UI/integrable-time alternatives, with no extra contracts. -/
theorem randomStopping_full_source_theorem
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ μ)
    (S T : Ω → WithTop ℕ) (hS : IsStoppingTime ℱ S) (hT : IsStoppingTime ℱ T)
    (hST : ∀ᵐ ω ∂μ, S ω ≤ T ω)
    (hSa : SourceDoobStoppingAlternative μ ℱ M S)
    (hTa : SourceDoobStoppingAlternative μ ℱ M T) :
    Integrable (stoppedValue M S) μ ∧ Integrable (stoppedValue M T) μ ∧
      μ[stoppedValue M T | hS.measurableSpace] =ᵐ[μ] stoppedValue M S := by
  have hm (n : ℕ) : Measurable (M n) :=
    ((hM.stronglyMeasurable n).mono (ℱ.le n)).measurable
  obtain ⟨hfS, huiS⟩ := source_stopping_alternatives_ae_finite_uniformIntegrable
    μ ℱ M hM.integrable hm S hS hSa
  obtain ⟨hfT, huiT⟩ := source_stopping_alternatives_ae_finite_uniformIntegrable
    μ ℱ M hM.integrable hm T hT hTa
  have hsui : randomTimeStoppedUI μ M S := by
    change UniformIntegrable (fun n ω => M (randomTimeTruncation S n ω) ω) 1 μ
    rw [source_randomTimeTruncation_process_eq]
    exact huiS
  have htui : randomTimeStoppedUI μ M T := by
    change UniformIntegrable (fun n ω => M (randomTimeTruncation T n ω) ω) 1 μ
    rw [source_randomTimeTruncation_process_eq]
    exact huiT
  have hc := randomStopping_condExp_ui_aeFinite μ ℱ M hM S T hS hT hfS hfT hST hsui htui
  have hsae := source_randomTimeFiniteExtension_ae_eq_stoppedValue μ M S hfS
  have htae := source_randomTimeFiniteExtension_ae_eq_stoppedValue μ M T hfT
  have hsi := (source_stopping_uniformIntegrable_limit μ M S hfS huiS).1
  have hti := (source_stopping_uniformIntegrable_limit μ M T hfT huiT).1
  exact ⟨hsi, hti, (condExp_congr_ae (m := hS.measurableSpace) htae).symm.trans (hc.trans hsae)⟩

end ProSto.Martingales
