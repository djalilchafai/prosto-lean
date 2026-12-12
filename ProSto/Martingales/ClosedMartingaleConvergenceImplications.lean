import ProSto.Martingales.ClosedMartingaleUniformIntegrability
import ProSto.Martingales.ClosedMartingaleTerminalIdentification
import ProSto.Martingales.DoobAlmostSureL1UniformIntegrability

/-!
# Convergence implications and the UI bound for `marfer`

Source: `ch-martingales.tex:marfer`, lines 2251–2265 and 2318–2322.
These are the immediate implications (i)→(ii), (i)→(iii), and the UI→L¹
boundedness step before applying the course's bounded-submartingale theorem.
They assume no convergence in the UI→boundedness direction.
-/

open MeasureTheory Filter
open scoped Topology ENNReal

namespace ProSto.Martingales

/-- Condition (i) yields the closing terminal variable and UI. -/
theorem closedMartingale_convergence_implies_closed_and_ui
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsFiniteMeasure μ] (ℱ : Filtration ℕ mΩ)
    (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ μ)
    (L : Ω → ℝ) (hL : Integrable L μ)
    (hAE : ∀ᵐ ω ∂μ, Tendsto (fun n => M n ω) atTop (𝓝 (L ω)))
    (hL1 : Tendsto (fun n => eLpNorm (M n - L) 1 μ) atTop (𝓝 0)) :
    (∀ n, μ[L | ℱ n] =ᵐ[μ] M n) ∧ UniformIntegrable M 1 μ := by
  refine ⟨stoppingUI_terminal_closed_of_L1_limit μ ℱ M hM L hL hL1, ?_⟩
  exact (tendsto_L1_iff_uniformIntegrable_of_ae_tendsto M L
    (fun n => memLp_one_iff_integrable.mpr (hM.integrable n))
    (memLp_one_iff_integrable.mpr hL) hAE).mp hL1

/-- The UI→L¹ boundedness step used before `doobsousmartborL1`. -/
theorem closedMartingale_abs_integrals_bddAbove_of_uniformIntegrable
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) (M : ℕ → Ω → ℝ)
    (hInt : ∀ n, Integrable (M n) μ) (hUI : UniformIntegrable M 1 μ) :
    BddAbove (Set.range fun n => ∫ ω, |M n ω| ∂μ) := by
  have hlt := hUI.iSup_eLpNorm_lt
  refine ⟨(⨆ i, eLpNorm (M i) 1 μ).toReal, ?_⟩
  rintro r ⟨n, rfl⟩
  have hNorm : ENNReal.ofReal (∫ ω, |M n ω| ∂μ) = eLpNorm (M n) 1 μ := by
    rw [eLpNorm_one_eq_lintegral_eNorm (hInt n).aestronglyMeasurable]
    simpa [Real.norm_eq_abs] using ofReal_integral_norm_eq_lintegral_eNorm (hInt n)
  refine (ENNReal.ofReal_le_iff_le_toReal hlt.ne).mp ?_
  rw [hNorm]
  exact le_iSup (fun i => eLpNorm (M i) 1 μ) n

end ProSto.Martingales
