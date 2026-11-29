import ProSto.Martingales.StoppingUIMeasurable
import Mathlib.Probability.Martingale.Convergence

/-!
# The terminal variable of a convergent martingale

Source: `ch-martingales.tex`, theorem `marfer`, implication (i) → (ii),
lines 2225–2265. The source assumes almost-sure and L¹ convergence. This module
uses the almost-sure convergence directly to derive AEStronglyMeasurable with
respect to `F∞`, and uses L¹ convergence to derive the conditional-expectation
identity. It does not use uniform integrability, which would import the other
direction of `marfer` and risk circularity.
-/

open MeasureTheory
open Filter
open Topology

namespace ProSto.Martingales

/-- An almost-sure limit of an adapted sequence is almost-everywhere strongly
measurable with respect to the terminal filtration. -/
theorem stoppingUI_terminal_aestronglyMeasurable
    {Ω : Type*} {mΩ : MeasurableSpace Ω} [MeasureSpace Ω]
    (μ : Measure Ω)
    (ℱ : Filtration ℕ mΩ)
    (M : ℕ → Ω → ℝ)
    (hM : StronglyAdapted ℱ M)
    (Mlimit : Ω → ℝ)
    (hLimit : ∀ᵐ ω ∂μ,
      Tendsto (fun n => M n ω) atTop (𝓝 (Mlimit ω))) :
    AEStronglyMeasurable[⨆ n, ℱ n] Mlimit μ := by
  let g : Ω → ℝ := fun ω => limsup (fun n => M n ω) atTop
  have hgSeq (n : ℕ) : Measurable[⨆ n, ℱ n] (M n) :=
    (hM n).mono (le_iSup (fun n => ℱ n) n) |>.measurable
  have hgMeas : Measurable[⨆ n, ℱ n] g := by
    change Measurable[⨆ n, ℱ n] (fun ω => limsup (fun n => M n ω) atTop)
    exact Measurable.limsup hgSeq
  have hgStrong : StronglyMeasurable[⨆ n, ℱ n] g := hgMeas.stronglyMeasurable
  have hEq : Mlimit =ᵐ[μ] g := by
    filter_upwards [hLimit] with ω hω
    change Mlimit ω = limsup (fun n => M n ω) atTop
    exact hω.limsup_eq.symm
  exact ⟨g, hgStrong, hEq⟩

/-- Almost-everywhere strong measurability of the stopped value follows by
choosing a genuinely `F∞`-measurable representative of the terminal limit,
using the fiberwise `F_T` measurability theorem, then transferring back across
the terminal AE equality. This does not assume completeness of `F_T`. -/
theorem stoppingUIValue_aestronglyMeasurable_of_terminal_limit
    {Ω : Type*} {mΩ : MeasurableSpace Ω} [MeasureSpace Ω]
    (μ : Measure Ω)
    (ℱ : Filtration ℕ mΩ)
    (M : ℕ → Ω → ℝ) (hM : StronglyAdapted ℱ M)
    (Mlimit : Ω → ℝ)
    (hLimit : ∀ᵐ ω ∂μ,
      Tendsto (fun n => M n ω) atTop (𝓝 (Mlimit ω)))
    (T : Ω → WithTop ℕ) (hT : IsStoppingTime ℱ T) :
    AEStronglyMeasurable[hT.measurableSpace]
      (stoppingUIValue M Mlimit T) μ := by
  obtain ⟨g, hg, hTerminalEq⟩ :=
    stoppingUI_terminal_aestronglyMeasurable μ ℱ M hM Mlimit hLimit
  have hgMeas : Measurable[⨆ n, ℱ n] g := hg.measurable
  have hRepStoppedMeas :
      Measurable[hT.measurableSpace] (stoppingUIValue M g T) :=
    stoppingUIValue_measurable ℱ M hM g hgMeas T hT
  have hStoppedEq : stoppingUIValue M Mlimit T =ᵐ[μ]
      stoppingUIValue M g T := by
    filter_upwards [hTerminalEq] with ω hEq
    by_cases htop : T ω = ⊤
    · simp [stoppingUIValue, htop, hEq]
    · simp [stoppingUIValue, htop]
  exact hRepStoppedMeas.aestronglyMeasurable (μ := μ) |>.congr hStoppedEq.symm

/-- The L¹ convergence half of `marfer` implies the closed-martingale
conditional-expectation identity. -/
theorem stoppingUI_terminal_closed_of_L1_limit
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω)
    (ℱ : Filtration ℕ mΩ)
    (M : ℕ → Ω → ℝ)
    (hM : Martingale M ℱ μ)
    (Mlimit : Ω → ℝ)
    (hLimitInt : Integrable Mlimit μ)
    (hL1 : Tendsto (fun n => eLpNorm (M n - Mlimit) 1 μ) atTop (𝓝 0)) :
    ∀ n, μ[Mlimit | ℱ n] =ᵐ[μ] M n := by
  intro n
  exact (hM.eq_condExp_of_tendsto_eLpNorm hLimitInt hL1 n).symm

/-- Source-case-(i) closure for `stoppingui`: the terminal limit is L¹ and
the martingale converges to it in L¹. The module derives the `F_T` measurability
of the stopped value and the closed-martingale identity before applying the
integrated atom argument. -/
theorem stoppingUIValue_ae_eq_condExp_of_L1_limit
    {Ω : Type*} {mΩ : MeasurableSpace Ω} [MeasureSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (ℱ : Filtration ℕ mΩ)
    (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ μ)
    (Mlimit : Ω → ℝ)
    (hLimit : ∀ᵐ ω ∂μ,
      Tendsto (fun n => M n ω) atTop (𝓝 (Mlimit ω)))
    (hLimitInt : Integrable Mlimit μ)
    (hL1 : Tendsto (fun n => eLpNorm (M n - Mlimit) 1 μ) atTop (𝓝 0))
    (T : Ω → WithTop ℕ) (hT : IsStoppingTime ℱ T) :
    μ[Mlimit | hT.measurableSpace] =ᵐ[μ] stoppingUIValue M Mlimit T := by
  have hClosed : ∀ n, μ[Mlimit | ℱ n] =ᵐ[μ] M n :=
    stoppingUI_terminal_closed_of_L1_limit μ ℱ M hM Mlimit hLimitInt hL1
  exact stoppingUIValue_ae_eq_condExp μ ℱ M Mlimit T hT hLimitInt hClosed
    (stoppingUIValue_aestronglyMeasurable_of_terminal_limit μ ℱ M
      hM.stronglyAdapted Mlimit hLimit T hT)

end ProSto.Martingales
