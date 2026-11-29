import Mathlib

/-!
# Convex increasing transformations of submartingales

Source: `ch-martingales.tex`, Lemma `marcvx`, part (ii), lines 300–303;
the proof at line 327 invokes conditional Jensen.

For each `i ≤ j`, the source's Jensen argument is combined with the
submartingale inequality `Xᵢ ≤ E[Xⱼ | ℱᵢ]`: monotonicity of `φ` gives
`φ(Xᵢ) ≤ φ(E[Xⱼ | ℱᵢ])`, and conditional Jensen bounds the latter by
`E[φ(Xⱼ) | ℱᵢ]`. Adaptation and integrability are then the fields in the
definition of a submartingale.
-/

open MeasureTheory

namespace ProSto.Martingales

/-- A convex, increasing transformation of a submartingale is a submartingale
when every transformed coordinate is integrable. This is part (ii) of
`ch-martingales.tex`, Lemma `marcvx`. -/
theorem convex_increasing_transform_of_submartingale
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ)
    (X : ℕ → Ω → ℝ)
    (φ : ℝ → ℝ)
    (hX : Submartingale X ℱ μ)
    (hφ_convex : ConvexOn ℝ Set.univ φ)
    (hφ_monotone : Monotone φ)
    (hφX_integrable : ∀ n : ℕ, Integrable (fun ω => φ (X n ω)) μ) :
    Submartingale (fun n ω => φ (X n ω)) ℱ μ := by
  have hφ_continuousOn : ContinuousOn φ Set.univ :=
    hφ_convex.continuousOn isOpen_univ
  have hφ_continuous : Continuous φ := continuousOn_univ.mp hφ_continuousOn

  refine ⟨?_, ?_, hφX_integrable⟩
  · intro i
    exact hφ_continuous.comp_stronglyMeasurable (hX.1 i)
  · intro i j hij
    have h_order := hX.2.1 i j hij
    have h_jensen := hφ_convex.map_condExp_le_univ (ℱ.le i)
      hφ_continuous.lowerSemicontinuous (hX.2.2 j) (hφX_integrable j)
    filter_upwards [h_order, h_jensen] with ω h_submartingale h_conditional_jensen
    change X i ω ≤ μ[X j | ℱ i] ω at h_submartingale
    change φ (μ[X j | ℱ i] ω) ≤ μ[fun ω => φ (X j ω) | ℱ i] ω
      at h_conditional_jensen
    exact (hφ_monotone h_submartingale).trans h_conditional_jensen

end ProSto.Martingales
