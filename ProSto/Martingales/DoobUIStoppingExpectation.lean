import ProSto.Martingales.DoobStoppedProcess
import Mathlib.MeasureTheory.Function.UniformIntegrable

/-!
# Expectation at an almost surely finite stopping time under uniform integrability

Source: `ch-martingales.tex`, Doob stopping theorem, item (ii)(b), lines
655–658. The course uses almost-sure convergence of `M_{n∧T}` to `M_T`, then
the generalized dominated convergence theorem for uniformly integrable
families to obtain integrability of `M_T` and convergence of expectations.
Here `T : Ω → ℕ` is finite-valued, so finiteness is pointwise. We apply
Mathlib's UI-to-`L¹` convergence theorem and then its consequence for
convergence of integrals. This module does not cover extended-valued stopping
times or item (ii)(c), which uses an integrable dominating variable.
-/

open MeasureTheory
open Filter
open Topology

namespace ProSto.Martingales

/-- Item (ii)(b) of Doob's stopping theorem for a finite-valued discrete
stopping time. The UI hypothesis is on the full stopped process
`n ↦ M_{n∧T}`; its generalized dominated-convergence consequence gives both
integrability of `M_T` and convergence of expectations. The stopped-martingale
property from item (i) then makes these expectations equal to `E(M₀)`. -/
theorem ui_stopping_integral_eq
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ)
    (M : ℕ → Ω → ℝ)
    (hM : Martingale M ℱ μ)
    (T : Ω → ℕ)
    (hT : ∀ n, MeasurableSet[ℱ n] {ω | T ω ≤ n})
    (hUI : UniformIntegrable (fun n ω => stoppedAt M T n ω) 1 μ) :
    Integrable (fun ω => M (T ω) ω) μ ∧
      (∫ ω, M (T ω) ω ∂μ) = ∫ ω, M 0 ω ∂μ := by
  let Y : ℕ → Ω → ℝ := fun n ω => stoppedAt M T n ω
  have hY : Martingale Y ℱ μ := stopped_martingale_of_stoppingTime μ ℱ M hM T hT
  have hpointwise (ω : Ω) :
      Filter.Tendsto (fun n => Y n ω) atTop (𝓝 (M (T ω) ω)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [Filter.eventually_atTop.2 ⟨T ω, fun n hn => hn⟩] with n hn
    simp [Y, stoppedAt, Nat.min_eq_right hn]
  have hAE : ∀ᵐ ω ∂μ, Filter.Tendsto (fun n => Y n ω) atTop (𝓝 (M (T ω) ω)) :=
    Filter.Eventually.of_forall hpointwise
  have hterminal_integrable : Integrable (fun ω => M (T ω) ω) μ :=
    hUI.integrable_of_ae_tendsto hAE
  have hL1 : Filter.Tendsto (fun n => eLpNorm (Y n - fun ω => M (T ω) ω) 1 μ)
      atTop (𝓝 0) :=
    tendsto_Lp_finite_of_tendsto_ae (by norm_num) (by norm_num)
      (fun n => (hY.integrable n).aestronglyMeasurable)
      (memLp_one_iff_integrable.mpr hterminal_integrable) hUI.unifIntegrable hAE
  have hIntegralLimit :
      Filter.Tendsto (fun n => ∫ ω, Y n ω ∂μ) atTop
        (𝓝 (∫ ω, M (T ω) ω ∂μ)) :=
    tendsto_integral_of_L1' (fun ω => M (T ω) ω)
      (Filter.Eventually.of_forall fun n => hY.integrable n) hL1
  have hIntegralConstant (n : ℕ) :
      (∫ ω, Y n ω ∂μ) = ∫ ω, M 0 ω ∂μ := by
    have hset := hY.setIntegral_eq (show 0 ≤ n by omega)
      (s := Set.univ) MeasurableSet.univ
    have hzero : (fun ω => Y 0 ω) = fun ω => M 0 ω := by
      funext ω
      simp [Y, stoppedAt]
    simpa only [setIntegral_univ, hzero] using hset.symm
  have hConstLimit :
      Filter.Tendsto (fun _ : ℕ => ∫ ω, M 0 ω ∂μ) atTop
        (𝓝 (∫ ω, M 0 ω ∂μ)) := tendsto_const_nhds
  have hEq := tendsto_nhds_unique (hIntegralLimit.congr' <| Filter.Eventually.of_forall
    fun n => hIntegralConstant n) hConstLimit
  exact ⟨hterminal_integrable, hEq⟩

end ProSto.Martingales
