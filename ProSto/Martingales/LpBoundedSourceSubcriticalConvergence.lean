import ProSto.Martingales.LpBoundedSourceSubcriticalUI
import ProSto.Basics.CVduiLpConverse

/-!
# The source subcritical `cvdui` argument in `martborLp`

Source: `ch-martingales.tex:1967–1974`. Apply the explicit power
Vallée–Poussin UI result to the source `cvdui` theorem. This stage is
independent of the maximal inequality: it consumes only the source finite
p-moment bound and the already obtained AE limit.
-/

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace ProSto.Martingales

/-- The source tail UI criterion implies its event criterion, including
nonmeasurable events via the measurable hull. -/
theorem lpSource_UI_to_uniformAbsoluteContinuity
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : ι → Ω → ℝ≥0) (hA : ∀ i, Measurable (A i))
    (hUI : ProSto.Basics.IsUniformlyIntegrable μ A) :
    ProSto.Basics.HasUniformAbsoluteContinuity μ A := by
  have h := ProSto.Basics.UIBoundsFromTails.tailCriterion_implies_boundedAndAbsolutelyContinuous hA hUI
  refine ⟨h.1, ?_⟩
  intro ε hε
  obtain ⟨δ, hδ, hEvent⟩ := h.2 ε hε
  refine ⟨δ, hδ, ?_⟩
  intro E hE i
  let F := toMeasurable μ E
  have hEF : E ⊆ F := subset_toMeasurable μ E
  have hFsmall : μ F ≤ δ := by simpa [F] using hE
  calc
    ProSto.Basics.uiEventMoment μ (A i) E ≤
        ProSto.Basics.uiEventMoment μ (A i) F := by
      apply lintegral_mono
      intro ω
      by_cases hω : ω ∈ E
      · simp [hω, hEF hω]
      · simp [hω]
    _ ≤ ε := hEvent F (measurableSet_toMeasurable μ E) hFsmall i

/-- The entire missing source paragraph: power L^(p/r) bound, explicit
Vallée–Poussin UI, and source `cvdui` Lʳ convergence for 1≤r<p. -/
theorem lpSource_subcritical_convergence_of_ae_limit
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (M : ℕ → Ω → ℝ) (hMeas : ∀ n, Measurable (M n))
    (L : Ω → ℝ) (hLMeas : AEStronglyMeasurable L μ)
    (hAE : ∀ᵐ ω ∂μ, Tendsto (fun n => M n ω) atTop (𝓝 (L ω)))
    (p r : ℝ) (hr : 1 ≤ r) (hrp : r < p)
    (hBound : (⨆ n, ∫⁻ ω, ENNReal.ofReal (|M n ω| ^ p) ∂μ) < ∞) :
    (∃ C : ℝ≥0, ∀ n,
      eLpNorm (fun ω => |M n ω| ^ r) (ENNReal.ofReal (p / r)) μ ≤ C) ∧
    ProSto.Basics.IsUniformlyIntegrable μ (fun n ω => ‖M n ω‖₊ ^ r) ∧
    MemLp L (ENNReal.ofReal r) μ ∧
    Tendsto (fun n => eLpNorm (M n - L) (ENNReal.ofReal r) μ) atTop (𝓝 0) := by
  obtain ⟨hPowerBound, _hConvex, _hPotential, hUI⟩ :=
    lpSource_subcritical_power_UI M hMeas p r hr hrp hBound
  have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) hr
  have hPowMeas (n : ℕ) : Measurable (fun ω => ‖M n ω‖₊ ^ r) :=
    (NNReal.continuous_rpow_const hr0.le).measurable.comp (hMeas n).nnnorm
  have hUAC := lpSource_UI_to_uniformAbsoluteContinuity _ hPowMeas hUI
  let Lr := hLMeas.mk L
  have hLrMeas : Measurable Lr := hLMeas.stronglyMeasurable_mk.measurable
  have hEq : L =ᵐ[μ] Lr := hLMeas.ae_eq_mk
  have hLrAE : ∀ᵐ ω ∂μ, Tendsto (fun n => M n ω) atTop (𝓝 (Lr ω)) := by
    filter_upwards [hAE, hEq] with ω hω hEqω
    rwa [hEqω] at hω
  have hProb := tendstoInMeasure_of_tendsto_ae (fun n => (hMeas n).aestronglyMeasurable) hLrAE
  obtain ⟨hFinite, hError⟩ :=
    ProSto.Basics.CVduiLpConverse.finite_moment_and_error_moments_tendsto_zero
      M hMeas hr hUAC Lr hLrMeas (by
        intro ε hε
        simpa [Real.norm_eq_abs] using (tendstoInMeasure_iff_norm.mp hProb ε hε))
  have hrENN : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr0).ne'
  have hMem : MemLp Lr (ENNReal.ofReal r) μ := by
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_enorm_toReal hrENN ENNReal.ofReal_ne_top
      hLrMeas.aestronglyMeasurable, ENNReal.toReal_ofReal hr0.le]
    apply ENNReal.rpow_lt_top_of_nonneg (by positivity)
    simpa only [enorm_eq_nnnorm] using hFinite.ne
  have hRoot := (ENNReal.continuous_rpow_const (y := 1 / r)).continuousAt.tendsto.comp hError
  have hLpR : Tendsto (fun n => eLpNorm (M n - Lr) (ENNReal.ofReal r) μ) atTop (𝓝 0) := by
    simp only [ENNReal.zero_rpow_of_pos (one_div_pos.mpr hr0)] at hRoot
    apply hRoot.congr'
    filter_upwards with n
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hrENN ENNReal.ofReal_ne_top
      ((hMeas n).aestronglyMeasurable.sub hLrMeas.aestronglyMeasurable),
      ENNReal.toReal_ofReal hr0.le]
    rfl
  refine ⟨hPowerBound, hUI, hMem.ae_eq hEq.symm, ?_⟩
  apply hLpR.congr'
  filter_upwards with n
  exact eLpNorm_congr_ae (hEq.symm.mono fun ω h => by simp [Pi.sub_apply, h])

end ProSto.Martingales
