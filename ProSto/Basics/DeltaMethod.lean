import Mathlib.Analysis.Calculus.MeanValue

/-!
# Delta method: the mean-value step

Source: `ch-rappels.tex`, theorem `delta`, lines 627–665.

This module formalizes one elementary step used in the source proof: a point
between two real numbers is no farther from the centering endpoint than the
endpoints are from each other. The mean-value theorem itself, the probabilistic
limit argument, and the source footnote's measurable choice of mean-value
point are not formalized here. The higher-order Taylor extension is also not
formalized.
-/

namespace ProSto.Basics

/-- The interval property in the source's mean-value argument bounds the
intermediate point's distance from the centering point. -/
theorem dist_intermediate_le
    {x b y : ℝ} (h₁ : min x b ≤ y) (h₂ : y ≤ max x b) :
    dist y b ≤ dist x b := by
  rcases le_total x b with h | h
  · have hy₁ : x ≤ y := by simpa [min_eq_left h] using h₁
    have hy₂ : y ≤ b := by simpa [max_eq_right h] using h₂
    simp [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hy₂),
      abs_of_nonpos (sub_nonpos.mpr h)]
    linarith
  · have hy₁ : b ≤ y := by simpa [min_eq_right h] using h₁
    have hy₂ : y ≤ x := by simpa [max_eq_left h] using h₂
    simp [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hy₁),
      abs_of_nonneg (sub_nonneg.mpr h)]
    linarith

end ProSto.Basics
