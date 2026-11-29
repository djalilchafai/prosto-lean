import ProSto.Martingales.DoobKrickebergConvergence
import ProSto.Martingales.ClosedMartingaleConvergenceImplications
import ProSto.Martingales.ClosedMartingaleMeasurableLimit

/-!
# The three source closed-martingale conditions

Source: `ch-martingales.tex:marfer`, lines 2225–2333. UI supplies the L¹
bound, the source Krickeberg/positive-supermartingale convergence proof
supplies an integrable AE limit, and the general UI criterion yields L¹
convergence. The other implications and terminal identification were proved
independently following their respective source arguments.
-/

open MeasureTheory Filter
open scoped Topology

namespace ProSto.Martingales

/-- Source implication (iii)→(i), from the original UI premise alone. -/
theorem closedMartingale_source_limit_of_uniformIntegrable
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ μ)
    (hUI : UniformIntegrable M 1 μ) :
    ∃ L : Ω → ℝ, Integrable L μ ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n => M n ω) atTop (𝓝 (L ω))) ∧
      Tendsto (fun n => eLpNorm (M n - L) 1 μ) atTop (𝓝 0) := by
  have hBound := closedMartingale_abs_integrals_bddAbove_of_uniformIntegrable
    μ M hM.integrable hUI
  obtain ⟨L, hInt, hAE, hIff⟩ :=
    submartingale_L1_bounded_source_convergence ℱ M hM.submartingale hBound
  exact ⟨L, hInt, hAE, hIff.mpr hUI⟩

/-- The three conditions (i), (ii), (iii) of the source are equivalent.
The two iff statements share condition (ii), retaining the source order. -/
theorem closedMartingale_source_equivalence
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ μ) :
    ((∃ L : Ω → ℝ, Integrable L μ ∧
        (∀ᵐ ω ∂μ, Tendsto (fun n => M n ω) atTop (𝓝 (L ω))) ∧
        Tendsto (fun n => eLpNorm (M n - L) 1 μ) atTop (𝓝 0)) ↔
      (∃ X : Ω → ℝ, Integrable X μ ∧ ∀ n, μ[X | ℱ n] =ᵐ[μ] M n)) ∧
    ((∃ X : Ω → ℝ, Integrable X μ ∧ ∀ n, μ[X | ℱ n] =ᵐ[μ] M n) ↔
      UniformIntegrable M 1 μ) := by
  have hClosedUI : (∃ X : Ω → ℝ, Integrable X μ ∧
      ∀ n, μ[X | ℱ n] =ᵐ[μ] M n) → UniformIntegrable M 1 μ := by
    rintro ⟨X, hX, hClosed⟩
    exact closedMartingale_uniformIntegrable_of_closed μ ℱ M X hX hClosed
  constructor
  · constructor
    · rintro ⟨L, hL, hAE, hL1⟩
      exact ⟨L, hL, stoppingUI_terminal_closed_of_L1_limit μ ℱ M hM L hL hL1⟩
    · rintro ⟨X, hX, hClosed⟩
      have hBound : BddAbove (Set.range fun n => ∫ ω, |M n ω| ∂μ) := by
        refine ⟨∫ ω, |X ω| ∂μ, ?_⟩
        rintro r ⟨n, rfl⟩
        calc
          ∫ ω, |M n ω| ∂μ = ∫ ω, |μ[X | ℱ n] ω| ∂μ := by
            apply integral_congr_ae
            filter_upwards [hClosed n] with ω hω using congrArg abs hω.symm
          _ ≤ ∫ ω, |X ω| ∂μ := integral_abs_condExp_le X
      obtain ⟨L, hL, hAE, hIff⟩ :=
        submartingale_L1_bounded_source_convergence ℱ M hM.submartingale hBound
      have hUI := closedMartingale_uniformIntegrable_of_closed μ ℱ M X hX hClosed
      exact ⟨L, hL, hAE, hIff.mpr hUI⟩
  · constructor
    · exact hClosedUI
    · intro hUI
      obtain ⟨L, hL, hAE, hL1⟩ :=
        closedMartingale_source_limit_of_uniformIntegrable μ ℱ M hM hUI
      exact ⟨L, hL, stoppingUI_terminal_closed_of_L1_limit μ ℱ M hM L hL hL1⟩

/-- The full terminal representation from the original UI premise. The
chosen terminal limit is genuinely F∞ measurable; every integrable closing
variable X has conditional expectation at F∞ equal to that same limit. -/
theorem closedMartingale_source_terminal_representation
    {Ω : Type*} {mΩ : MeasurableSpace Ω} [MeasureSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ μ)
    (hUI : UniformIntegrable M 1 μ) :
    ∃ L : Ω → ℝ, Integrable L μ ∧ Measurable[⨆ n, ℱ n] L ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n => M n ω) atTop (𝓝 (L ω))) ∧
      Tendsto (fun n => eLpNorm (M n - L) 1 μ) atTop (𝓝 0) ∧
      (∀ n, μ[L | ℱ n] =ᵐ[μ] M n) ∧
      (∀ X : Ω → ℝ, Integrable X μ →
        (∀ n, μ[X | ℱ n] =ᵐ[μ] M n) → μ[X | ⨆ n, ℱ n] =ᵐ[μ] L) := by
  obtain ⟨L0, hL0, hAE0, hL10⟩ :=
    closedMartingale_source_limit_of_uniformIntegrable μ ℱ M hM hUI
  obtain ⟨L, hMeas, _hEq, hL, hAE, hL1, hClosed⟩ :=
    closedMartingale_exists_measurable_terminal_limit μ ℱ M hM L0 hL0 hAE0 hL10
  refine ⟨L, hL, hMeas, hAE, hL1, hClosed, ?_⟩
  intro X hX hXClosed
  exact closedMartingale_terminal_ae_eq_condExp μ ℱ M hM X L hX hL hXClosed hAE hL1

end ProSto.Martingales
