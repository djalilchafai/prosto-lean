import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.ContinuousMap.CompactlySupported

/-!
# Boundedness of continuous compactly supported tests

Source: `ch-rappels.tex`, “convergence en probabilité ⇒ convergence en loi”,
lines 329–345. For the compact-support test-function branch, continuity and
compact support give a global norm bound, which is restated in the real form
`|f x| ≤ B` needed by `ProbabilityToLaw`. This module does not prove a
convergence result.
-/

namespace ProSto.Basics

/-- Every continuous real function with compact support is bounded in the
absolute-value form used in the test-function expectation estimate. -/
theorem continuous_compactSupport_abs_bounded
    (f : ℝ → ℝ) (hf : Continuous f) (hSupport : HasCompactSupport f) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, |f x| ≤ B := by
  obtain ⟨C, hC⟩ := hf.bounded_above_of_compact_support hSupport
  refine ⟨max C 0, le_max_right C 0, ?_⟩
  intro x
  calc
    |f x| = ‖f x‖ := by rw [Real.norm_eq_abs]
    _ ≤ C := hC x
    _ ≤ max C 0 := le_max_left C 0

end ProSto.Basics
