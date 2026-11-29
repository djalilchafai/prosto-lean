import ProSto.Martingales.ClosedMartingaleSourceEquivalence
import ProSto.Martingales.StoppingUILimitConsequences

/-!
# The source stopping theorem from the original UI premise

Source: `ch-martingales.tex:stoppingui`, lines 2346–2400. First derive
`marfer` from the actual UI hypothesis, then apply the proved atom sum,
stopped measurability, conditional-expectation characterization, and tower.
The choice of a genuinely F∞ measurable terminal representative also gives
the literal sampled-process martingale for all increasing stopping times.
-/

open MeasureTheory Filter
open scoped Topology

namespace ProSto.Martingales

/-- All clauses of `stoppingui` from its original martingale+UI premises.
Stopping times may take infinity. The same terminal limit works for every
stopping time, ordered pair, and increasing sequence of stopping times. -/
theorem stoppingUI_source_theorem
    {Ω : Type*} {mΩ : MeasurableSpace Ω} [MeasureSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ μ)
    (hUI : UniformIntegrable M 1 μ) :
    ∃ L : Ω → ℝ, Integrable L μ ∧ Measurable[⨆ n, ℱ n] L ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n => M n ω) atTop (𝓝 (L ω))) ∧
      Tendsto (fun n => eLpNorm (M n - L) 1 μ) atTop (𝓝 0) ∧
      (∀ (T : Ω → WithTop ℕ) (hT : IsStoppingTime ℱ T),
        Integrable (stoppingUIValue M L T) μ ∧
        μ[L | hT.measurableSpace] =ᵐ[μ] stoppingUIValue M L T ∧
        (∫ ω, stoppingUIValue M L T ω ∂μ) = ∫ ω, L ω ∂μ ∧
        ∀ n, (∫ ω, stoppingUIValue M L T ω ∂μ) = ∫ ω, M n ω ∂μ) ∧
      (∀ (S T : Ω → WithTop ℕ) (hS : IsStoppingTime ℱ S)
          (_hT : IsStoppingTime ℱ T), (∀ ω, S ω ≤ T ω) →
        μ[stoppingUIValue M L T | hS.measurableSpace] =ᵐ[μ]
          stoppingUIValue M L S) ∧
      (∀ (T : ℕ → Ω → WithTop ℕ) (hT : ∀ n, IsStoppingTime ℱ (T n))
          (hIncreasing : ∀ n ω, T n ω ≤ T (n + 1) ω),
        Martingale (fun n => stoppingUIValue M L (T n))
          (stoppingUISampledFiltration ℱ T hT hIncreasing) μ) := by
  obtain ⟨L, hL, hMeas, hAE, hL1, hClosed, _hTerminal⟩ :=
    closedMartingale_source_terminal_representation μ ℱ M hM hUI
  refine ⟨L, hL, hMeas, hAE, hL1, ?_, ?_, ?_⟩
  · intro T hT
    obtain ⟨hInt, hExpect, hExpectN⟩ :=
      stoppingUI_integrable_and_expectations_of_L1_limit μ ℱ M hM L hL hAE hL1 T hT
    exact ⟨hInt, stoppingUIValue_ae_eq_condExp_of_L1_limit μ ℱ M hM L hAE hL hL1 T hT,
      hExpect, hExpectN⟩
  · intro S T hS hT hST
    exact stoppingUI_stopped_tower_of_le μ ℱ M hM L hAE hL hL1 S T hS hT hST
  · intro T hT hIncreasing
    exact stoppingUI_raw_sampled_process_martingale μ ℱ M hM L hL hMeas
      hClosed T hT hIncreasing

end ProSto.Martingales
