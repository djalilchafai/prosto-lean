import ProSto.Brownian.KolmogorovHorizonGluing

/-! Source `kolcon` (1459–1614): the same-space global continuous modification
with simultaneous local subcritical Hölder paths. Every local regularity and
compatibility hypothesis used by the generic gluing stage is derived here
from the original all-time moment inequality. -/
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
noncomputable section
namespace ProSto.Brownian

theorem kolcon_global_continuous_modification_holder_paths
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → E)
    (p ε : ℝ) (hp : 1 ≤ p) (hε : 0 < ε) (c : ℝ≥0) (_hc : 0 < c)
    (hX : ∀ t, Measurable (X t))
    (hm : ∀ s t, AEMeasurable (fun ω => edist (X s ω) (X t ω)^p) P)
    (hbound : ∀ s t, (∫⁻ ω, edist (X s ω) (X t ω)^p ∂P) ≤ c*(edist s t)^(1+ε)) :
    ∃ Y : ℝ≥0 → Ω → E, (∀ t, Measurable (Y t)) ∧
      (∀ ω, Continuous (fun t => Y t ω)) ∧ (∀ t, Y t =ᵐ[P] X t) ∧
      (∀ᵐ ω ∂P, ∀ T : ℝ≥0, ∀ γ : ℝ, 0 < γ → γ < ε/p →
        ∃ C : ℝ≥0, ∀ s t : ℝ≥0, s ≤ T → t ≤ T →
          edist (Y s ω) (Y t ω) ≤ C*edist s t^γ) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hlocal (n : ℕ) : ∃ Y : unitInterval → Ω → E,
      (∀ u, Measurable (Y u)) ∧ (∀ ω, Continuous (fun u => Y u ω)) ∧
      (∀ u, Y u =ᵐ[P] X (kolconScaleTime n u)) ∧
      (∀ᵐ ω ∂P, ∀ γ : ℝ, 0 < γ → γ < ε/p →
        ∃ C : ℝ≥0, HolderWith C γ.toNNReal (fun u => Y u ω)) := by
    let cn : ℝ≥0∞ := c*(kolconHorizon n : ℝ≥0∞)^(1+ε)
    have hcn : cn ≠ ∞ := by dsimp [cn]; finiteness
    have hh := kolcon_unit_all_exponents P (fun t => X (kolconHorizon n*t)) p ε hp0 hε cn hcn
      (fun t => hX _) (fun s t => hm _ _)
      (kolcon_scaled_moment_bound P X p ε hε c hbound n)
    simpa only [kolconScaleTime] using hh
  choose Y hYm hYc hYeq hYHolder using hlocal
  exact kolcon_glue_unit_modifications P X (ε/p) Y hYm hYc hYeq hYHolder

end ProSto.Brownian
