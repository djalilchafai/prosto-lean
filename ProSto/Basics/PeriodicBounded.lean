import Mathlib

/-!
# Boundedness of continuous periodic tests

Source: `ch-rappels.tex`, “convergence en probabilité ⇒ convergence en loi”,
lines 329–345. A positive period identifies the range with the image of one
compact period interval; continuity makes that image compact and hence
bounded. The resulting absolute-value bound is in the form required by
`ProbabilityToLaw`. This module proves no convergence theorem.
-/

namespace ProSto.Basics

/-- A continuous real function with positive period has a global absolute
bound, obtained from the compact image of one period interval. -/
theorem continuous_periodic_abs_bounded
    (f : ℝ → ℝ) (c : ℝ) (hc : 0 < c)
    (hperiod : Function.Periodic f c) (hf : Continuous f) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, |f x| ≤ B := by
  have hcompact : IsCompact (Set.range f) :=
    hperiod.compact_of_continuous hc.ne' hf
  obtain ⟨B, hB⟩ := hcompact.isBounded.exists_norm_le
  refine ⟨max B 0, le_max_right B 0, ?_⟩
  intro x
  calc
    |f x| = ‖f x‖ := by exact (Real.norm_eq_abs (f x)).symm
    _ ≤ B := hB (f x) ⟨x, rfl⟩
    _ ≤ max B 0 := le_max_left B 0

end ProSto.Basics
