import ProSto.Basics.StableLevyM1OriginalNormalizedPaths

/-! Actual original polygon/step M1 error on every physical horizon.
The genuine ordered graph construction derives a mesh term 1/n plus
only the actual final increment; no bound on earlier jumps is imposed. -/
open MeasureTheory Set Filter Function
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

def stableLevyM1OriginalLastIncrement {Ω : Type*} (X : ℕ → Ω → ℝ) (μ : Measure ℝ)
    (a : ℕ → ℝ) (n : ℕ) (H : ℝ≥0) (ω : Ω) : ℝ :=
  stableLevyM1OriginalCenteredIncrement X μ a n ω (ProSto.Brownian.donskerFloorClock n H)

theorem stableLevyM1_original_horizon_polygon_bound {Ω : Type*} (X : ℕ → Ω → ℝ) (μ : Measure ℝ)
    (a : ℕ → ℝ) (n : ℕ) (hn : 0 < n) (H : ℝ≥0) (hH : 0 < H) (ω : Ω) :
    stableLevyLocalM1PhysicalHorizonDistance (stableLevyOriginalLocalJ1Trajectory X μ a n ω)
      (stableLevyOriginalPolygonalLocalJ1Trajectory X μ a n ω) H ≤
      1/(n : ℝ)+|stableLevyM1OriginalLastIncrement X μ a n H ω| := by
  have hHR : (0 : ℝ) < H := hH
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  unfold stableLevyLocalM1PhysicalHorizonDistance stableLevyLocalM1PhysicalRestriction
  rw [stableLevyM1_original_physical_step_normalized X μ a n hn H hH ω,
    stableLevyM1_original_physical_polygon_normalized X μ a n hn H hH ω]
  apply (mul_le_mul_of_nonneg_left (stableLevyM1_normalized_polygon_step_dist_bound _ _
    (stableLevyM1OriginalHorizonSize_pos n hn H hH)) hH.le).trans_eq
  change (H : ℝ)*(1/((n : ℝ)*(H : ℝ))+|(H : ℝ)⁻¹*stableLevyM1OriginalLastIncrement X μ a n H ω|) = _
  rw [mul_add,abs_mul,abs_of_pos (inv_pos.mpr hHR),← mul_assoc,mul_inv_cancel₀ hHR.ne',one_mul]
  congr 1
  field_simp

theorem stableLevyM1_original_horizon_capped_bound {Ω : Type*} (X : ℕ → Ω → ℝ) (μ : Measure ℝ)
    (a : ℕ → ℝ) (n : ℕ) (hn : 0 < n) (H : ℝ≥0) (ω : Ω) :
    stableLevyLocalM1Integrand (stableLevyOriginalLocalJ1Trajectory X μ a n ω)
      (stableLevyOriginalPolygonalLocalJ1Trajectory X μ a n ω) H ≤
      1/(n : ℝ)+min 1 |stableLevyM1OriginalLastIncrement X μ a n H ω| := by
  by_cases hH : H = 0
  · subst H
    change min 1 (0*dist _ _) ≤ _
    simp only [zero_mul,min_eq_right (by norm_num : (0 : ℝ) ≤ 1)]
    positivity
  · apply (stableLevyM1_min_one_triangle (1/(n : ℝ)) |stableLevyM1OriginalLastIncrement X μ a n H ω| _
      (by positivity) (abs_nonneg _) (stableLevyM1_original_horizon_polygon_bound X μ a n hn H (pos_iff_ne_zero.mpr hH) ω)).trans
    exact add_le_add (min_le_right _ _) le_rfl

end ProSto.Basics
