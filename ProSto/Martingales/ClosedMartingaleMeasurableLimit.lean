import ProSto.Martingales.StoppingUISampledRawMartingale

/-!
# Choosing the terminal measurable limit in `marfer`

Source: `ch-martingales.tex:marfer`, lines 2324–2327. An adapted AE limit
has a genuinely terminal-sigma-algebra-measurable representative. Choosing
that representative preserves all convergence and closure conclusions, and
makes the raw stopped process adapted without completeness assumptions on
stopped sigma algebras. No measurability of the supplied AE limit in F∞ is
assumed.
-/

open MeasureTheory Filter
open scoped Topology

namespace ProSto.Martingales

/-- Choose the measurable terminal representative needed for the literal
sampled-process martingale, while preserving the source limit properties. -/
theorem closedMartingale_exists_measurable_terminal_limit
    {Ω : Type*} {mΩ : MeasurableSpace Ω} [MeasureSpace Ω]
    (μ : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ μ)
    (L : Ω → ℝ) (hL : Integrable L μ)
    (hAE : ∀ᵐ ω ∂μ, Tendsto (fun n => M n ω) atTop (𝓝 (L ω)))
    (hL1 : Tendsto (fun n => eLpNorm (M n - L) 1 μ) atTop (𝓝 0)) :
    ∃ Lr : Ω → ℝ,
      Measurable[⨆ n, ℱ n] Lr ∧ L =ᵐ[μ] Lr ∧ Integrable Lr μ ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n => M n ω) atTop (𝓝 (Lr ω))) ∧
      Tendsto (fun n => eLpNorm (M n - Lr) 1 μ) atTop (𝓝 0) ∧
      (∀ n, μ[Lr | ℱ n] =ᵐ[μ] M n) := by
  have hTerminal := stoppingUI_terminal_aestronglyMeasurable μ ℱ M
    hM.stronglyAdapted L hAE
  obtain ⟨Lr, hLr, hEq⟩ := hTerminal
  have hLrInt : Integrable Lr μ := hL.congr hEq
  have hLrAE : ∀ᵐ ω ∂μ, Tendsto (fun n => M n ω) atTop (𝓝 (Lr ω)) := by
    filter_upwards [hAE, hEq] with ω hω heq
    rwa [heq] at hω
  have hLrL1 : Tendsto (fun n => eLpNorm (M n - Lr) 1 μ) atTop (𝓝 0) := by
    apply hL1.congr'
    filter_upwards with n
    apply eLpNorm_congr_ae
    filter_upwards [hEq] with ω hω
    simp only [Pi.sub_apply, hω]
  exact ⟨Lr, hLr.measurable, hEq, hLrInt, hLrAE, hLrL1,
    stoppingUI_terminal_closed_of_L1_limit μ ℱ M hM Lr hLrInt hLrL1⟩

/-- Condition (i) permits one choice of terminal representative for which
all increasing sampled processes are literal martingales. -/
theorem closedMartingale_exists_limit_with_sampled_martingales
    {Ω : Type*} {mΩ : MeasurableSpace Ω} [MeasureSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (ℱ : Filtration ℕ mΩ)
    (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ μ)
    (L : Ω → ℝ) (hL : Integrable L μ)
    (hAE : ∀ᵐ ω ∂μ, Tendsto (fun n => M n ω) atTop (𝓝 (L ω)))
    (hL1 : Tendsto (fun n => eLpNorm (M n - L) 1 μ) atTop (𝓝 0)) :
    ∃ Lr : Ω → ℝ, L =ᵐ[μ] Lr ∧
      ∀ (T : ℕ → Ω → WithTop ℕ) (hT : ∀ n, IsStoppingTime ℱ (T n))
        (hIncreasing : ∀ n ω, T n ω ≤ T (n + 1) ω),
        Martingale (fun n => stoppingUIValue M Lr (T n))
          (stoppingUISampledFiltration ℱ T hT hIncreasing) μ := by
  obtain ⟨Lr, hMeas, hEq, hInt, _hAE, _hL1, hClosed⟩ :=
    closedMartingale_exists_measurable_terminal_limit μ ℱ M hM L hL hAE hL1
  exact ⟨Lr, hEq, fun T hT hIncreasing =>
    stoppingUI_raw_sampled_process_martingale μ ℱ M hM Lr hInt hMeas
      hClosed T hT hIncreasing⟩

end ProSto.Martingales
