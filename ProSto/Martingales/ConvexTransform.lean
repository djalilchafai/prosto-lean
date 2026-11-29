import Mathlib

/-!
# Convex transformations of martingales

Source: `ch-martingales.tex`, Lemma `marcvx`, part (i), lines 295–299 and
proof line 327.

The source proof says this follows from conditional Jensen. At each pair of
times `i ≤ j`, Jensen gives
`φ (E[Xⱼ | ℱᵢ]) ≤ E[φ(Xⱼ) | ℱᵢ]`; the martingale identity replaces the
conditional expectation on the left by `Xᵢ`. Adaptedness and integrability
are then the corresponding fields in the definition of a submartingale.

This module proves part (i) only. It does not formalize the increasing-convex
transformation of a submartingale in part (ii), nor the listed special cases.
-/

open MeasureTheory

namespace ProSto.Martingales

/-- Applying a convex function to a martingale gives a submartingale when each
transformed coordinate is integrable. This is part (i) of `marcvx`, whose
one-line source proof invokes conditional Jensen. -/
theorem convex_transform_of_martingale
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ)
    (X : ℕ → Ω → ℝ)
    (φ : ℝ → ℝ)
    (hX : Martingale X ℱ μ)
    (hφ_convex : ConvexOn ℝ Set.univ φ)
    (hφX_integrable : ∀ n : ℕ, Integrable (fun ω => φ (X n ω)) μ) :
    Submartingale (fun n ω => φ (X n ω)) ℱ μ := by
  have hφ_continuousOn : ContinuousOn φ Set.univ :=
    hφ_convex.continuousOn isOpen_univ
  have hφ_continuous : Continuous φ := continuousOn_univ.mp hφ_continuousOn

  refine ⟨?_, ?_, hφX_integrable⟩
  · intro i
    exact hφ_continuous.comp_stronglyMeasurable (hX.stronglyAdapted i)
  · intro i j hij
    have h_jensen := hφ_convex.map_condExp_le_univ (ℱ.le i)
      hφ_continuous.lowerSemicontinuous (hX.integrable j) (hφX_integrable j)
    filter_upwards [h_jensen, hX.condExp_ae_eq hij] with ω hJensen hMartingale
    change φ (μ[X j | ℱ i] ω) ≤ μ[fun ω => φ (X j ω) | ℱ i] ω at hJensen
    rw [hMartingale] at hJensen
    exact hJensen

end ProSto.Martingales
