import Mathlib.Topology.ContinuousMap.CompactlySupported

/-!
# Heine's uniform-continuity step for compactly supported tests

Source: `ch-rappels.tex`, proof that convergence in probability implies
convergence in law, lines 329–332. The course takes a continuous test function
with compact support (or periodic) and invokes Heine's theorem to obtain
uniform continuity before applying `ProbabilityToLaw`. This module formalizes
the compact-support branch of that exact class. It does not claim the periodic
branch.
-/

namespace ProSto.Basics

/-- A continuous compactly supported real test function is uniformly
continuous, by the cocompact form of Heine–Cantor. -/
theorem continuous_compactSupport_uniformContinuous
    (f : ℝ → ℝ) (hf : Continuous f) (hSupport : HasCompactSupport f) :
    UniformContinuous f :=
  hf.uniformContinuous_of_tendsto_cocompact hSupport.is_zero_at_infty

/-- The explicit modulus used by `ProbabilityToLaw`: for every tolerance,
continuity and compact support provide a distance threshold. -/
theorem continuous_compactSupport_uniform_modulus
    (f : ℝ → ℝ) (hf : Continuous f) (hSupport : HasCompactSupport f)
    (η : ℝ) (hη : 0 < η) :
    ∃ δ > 0, ∀ x y : ℝ, |x - y| ≤ δ → |f x - f y| ≤ η := by
  obtain ⟨δ, hδ, hmod⟩ :=
    Metric.uniformContinuous_iff_le.mp
      (continuous_compactSupport_uniformContinuous f hf hSupport) η hη
  refine ⟨δ, hδ, ?_⟩
  intro x y hxy
  simpa only [Real.dist_eq] using hmod hxy

end ProSto.Basics
