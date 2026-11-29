import ProSto.Basics.StableLevyLocalJ1PhysicalMetricSpace

/-! Exact infimal clock formula for the physical-time horizon distance.
The term H times the unit clock error is the supremum physical-time
clock displacement on [0,H]; the value error is unscaled. -/
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal
noncomputable section
namespace ProSto.Basics

theorem stableLevyLocalJ1PhysicalHorizonDistance_clock_formula
    (x y : StableLevyLocalJ1Path) (H : ℝ≥0) (hH : 0 < H) :
    ENNReal.ofReal (stableLevyLocalJ1PhysicalHorizonDistance x y H) =
      ⨅ σ : StableLevyJ1TimeChange,
        max (ENNReal.ofReal (H : ℝ)*stableLevyJ1TimeError σ)
          (stableLevyJ1SpaceError (stableLevyLocalJ1Restriction x H).val
            (stableLevyLocalJ1Restriction y H).val σ) := by
  have hHR : (0 : ℝ) ≤ (H : ℝ) := H.property
  have hpoint (a b : ℝ) : ENNReal.ofReal (H : ℝ)*edist ((H : ℝ)⁻¹*a) ((H : ℝ)⁻¹*b) = edist a b := by
    simp only [edist_dist,Real.dist_eq]
    rw [← ENNReal.ofReal_mul hHR]
    congr 1
    rw [← mul_sub,abs_mul,abs_of_pos (inv_pos.mpr (show (0 : ℝ) < H from hH)),← mul_assoc,
      mul_inv_cancel₀ (show (H : ℝ) ≠ 0 from ne_of_gt hH),one_mul]
  unfold stableLevyLocalJ1PhysicalHorizonDistance
  rw [ENNReal.ofReal_mul hHR,← edist_dist]
  change ENNReal.ofReal (H : ℝ)*stableLevyJ1EDist _ _ = _
  unfold stableLevyJ1EDist
  rw [ENNReal.mul_iInf (by simp)]
  congr 1
  funext σ
  unfold stableLevyJ1Cost
  rw [mul_max]
  congr 1
  unfold stableLevyJ1SpaceError
  rw [ENNReal.mul_iSup]
  congr 1
  funext t
  exact hpoint _ _

end ProSto.Basics
