import ProSto.Martingales.ClosedMartingaleConvergenceImplications
import ProSto.Martingales.StoppingUISampling

/-!
# Stopping consequences once `marfer` condition (i) holds

Source: `ch-martingales.tex:stoppingui`, lines 2346–2400. This module derives
stopped integrability, the terminal and finite-time expectation equalities,
and UI of an arbitrary stopped family from the source's convergent-martingale
condition. The original UI premise still awaits the separate source
`doobsousmartborL1` convergence assembly. Closure and stopped measurability
are conclusions of the existing source limit bridge, not added assumptions.
-/

open MeasureTheory Filter
open scoped Topology

namespace ProSto.Martingales

/-- Integrability and both expectation equalities in `stoppingui`, starting
from the convergent-martingale condition (i) of `marfer`. -/
theorem stoppingUI_integrable_and_expectations_of_L1_limit
    {Ω : Type*} {mΩ : MeasurableSpace Ω} [MeasureSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (ℱ : Filtration ℕ mΩ)
    (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ μ)
    (L : Ω → ℝ) (hL : Integrable L μ)
    (hAE : ∀ᵐ ω ∂μ, Tendsto (fun n => M n ω) atTop (𝓝 (L ω)))
    (hL1 : Tendsto (fun n => eLpNorm (M n - L) 1 μ) atTop (𝓝 0))
    (T : Ω → WithTop ℕ) (hT : IsStoppingTime ℱ T) :
    Integrable (stoppingUIValue M L T) μ ∧
      (∫ ω, stoppingUIValue M L T ω ∂μ) = ∫ ω, L ω ∂μ ∧
      ∀ n, (∫ ω, stoppingUIValue M L T ω ∂μ) = ∫ ω, M n ω ∂μ := by
  have hClosed := stoppingUI_terminal_closed_of_L1_limit μ ℱ M hM L hL hL1
  have hStoppedMeas := stoppingUIValue_aestronglyMeasurable_of_terminal_limit
    μ ℱ M hM.stronglyAdapted L hAE T hT
  have hStopInt := stoppingUIValue_integrable_of_closed μ ℱ M L T hT
    hL hClosed hStoppedMeas
  have hStopEq := stoppingUIValue_ae_eq_condExp_of_L1_limit μ ℱ M hM L
    hAE hL hL1 T hT
  have hExpectation : (∫ ω, stoppingUIValue M L T ω ∂μ) = ∫ ω, L ω ∂μ := by
    calc
      (∫ ω, stoppingUIValue M L T ω ∂μ) =
          ∫ ω, μ[L | hT.measurableSpace] ω ∂μ := integral_congr_ae hStopEq.symm
      _ = ∫ ω, L ω ∂μ := integral_condExp hT.measurableSpace_le
  refine ⟨hStopInt, hExpectation, ?_⟩
  intro n
  calc
    (∫ ω, stoppingUIValue M L T ω ∂μ) = ∫ ω, L ω ∂μ := hExpectation
    _ = ∫ ω, μ[L | ℱ n] ω ∂μ := (integral_condExp (ℱ.le n)).symm
    _ = ∫ ω, M n ω ∂μ := integral_congr_ae (hClosed n)

/-- Any family of stopped values shares the source conditional-expectation
UI bound, without requiring its stopping times to increase or be finite. -/
theorem stoppingUI_uniformIntegrable_family_of_L1_limit
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [MeasureSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ μ)
    (L : Ω → ℝ) (hL : Integrable L μ)
    (hAE : ∀ᵐ ω ∂μ, Tendsto (fun n => M n ω) atTop (𝓝 (L ω)))
    (hL1 : Tendsto (fun n => eLpNorm (M n - L) 1 μ) atTop (𝓝 0))
    (T : ι → Ω → WithTop ℕ) (hT : ∀ i, IsStoppingTime ℱ (T i)) :
    UniformIntegrable (fun i => stoppingUIValue M L (T i)) 1 μ := by
  have hUI := closedMartingale_uniformIntegrable_condExp μ
    (fun i => (hT i).measurableSpace) (fun i => (hT i).measurableSpace_le) L hL
  exact hUI.ae_eq (fun i => stoppingUIValue_ae_eq_condExp_of_L1_limit
    μ ℱ M hM L hAE hL hL1 (T i) (hT i))

end ProSto.Martingales
