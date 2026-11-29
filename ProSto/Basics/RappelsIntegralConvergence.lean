import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! ch-rappels.tex:22–24: monotone convergence, Fatou and dominated convergence
with actual measurable/integrable inputs and actual integral conclusions. -/
open MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Basics

theorem rappels_monotone_convergence {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (F : ℕ → Ω → ℝ≥0∞)
    (hm : ∀ n, AEMeasurable (F n) μ)
    (hmono : ∀ᵐ ω ∂μ, Monotone (fun n => F n ω)) :
    (∫⁻ ω, ⨆ n, F n ω ∂μ) = ⨆ n, ∫⁻ ω, F n ω ∂μ := lintegral_iSup' hm hmono

theorem rappels_fatou {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (F : ℕ → Ω → ℝ≥0∞) (hm : ∀ n, AEMeasurable (F n) μ) :
    (∫⁻ ω, liminf (fun n => F n ω) atTop ∂μ) ≤
      liminf (fun n => ∫⁻ ω, F n ω ∂μ) atTop := lintegral_liminf_le' hm

theorem rappels_dominated_convergence {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (F : ℕ → Ω → ℝ) (f g : Ω → ℝ)
    (hm : ∀ n, AEStronglyMeasurable (F n) μ) (hg : Integrable g μ)
    (hbound : ∀ n, ∀ᵐ ω ∂μ, ‖F n ω‖ ≤ g ω)
    (hconv : ∀ᵐ ω ∂μ, Tendsto (fun n => F n ω) atTop (𝓝 (f ω))) :
    (∀ n, Integrable (F n) μ) ∧ Integrable f μ ∧
      Tendsto (fun n => ∫ ω,F n ω ∂μ) atTop (𝓝 (∫ ω,f ω ∂μ)) := by
  have hfm := aestronglyMeasurable_of_tendsto_ae atTop hm hconv
  have hfb : ∀ᵐ ω ∂μ, ‖f ω‖ ≤ g ω := by
    filter_upwards [hconv,ae_all_iff.mpr hbound] with ω ht hb
    exact le_of_tendsto ht.norm (Filter.Eventually.of_forall hb)
  exact ⟨fun n => hg.mono' (hm n) (hbound n),hg.mono' hfm hfb,
    tendsto_integral_of_dominated_convergence g hm hg hbound hconv⟩

end ProSto.Basics
