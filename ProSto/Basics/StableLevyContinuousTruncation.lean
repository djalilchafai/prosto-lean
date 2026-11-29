import ProSto.Basics.StableLevyCharacteristicKernel

/-! A standard continuous compensation function, equal to the identity
near zero and zero outside a compact interval. This allows bounded
continuous test functions in the original jump-law weak limit. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
noncomputable section
namespace ProSto.Basics

def stableLevyContinuousCutoff (x : ℝ) : ℝ := min 1 (max 0 (2-2*|x|))
def stableLevyContinuousTruncation (x : ℝ) : ℝ := x*stableLevyContinuousCutoff x

theorem stableLevyContinuousCutoff_bounds (x : ℝ) :
    0 ≤ stableLevyContinuousCutoff x ∧ stableLevyContinuousCutoff x ≤ 1 := by
  unfold stableLevyContinuousCutoff
  exact ⟨le_min (by norm_num) (le_max_left _ _),min_le_left _ _⟩

theorem stableLevyContinuousTruncation_continuous : Continuous stableLevyContinuousTruncation := by
  unfold stableLevyContinuousTruncation stableLevyContinuousCutoff
  fun_prop

theorem stableLevyContinuousTruncation_small (x : ℝ) (hx : |x| ≤ 1/2) :
    stableLevyContinuousTruncation x = x := by
  have he : 1 ≤ max 0 (2-2*|x|) := by
    exact le_trans (by linarith : (1 : ℝ) ≤ 2-2*|x|) (le_max_right _ _)
  simp only [stableLevyContinuousTruncation,stableLevyContinuousCutoff,min_eq_left he,mul_one]

theorem stableLevyContinuousTruncation_large (x : ℝ) (hx : 1 ≤ |x|) :
    stableLevyContinuousTruncation x = 0 := by
  have he : 2-2*|x| ≤ 0 := by linarith
  simp only [stableLevyContinuousTruncation,stableLevyContinuousCutoff,max_eq_left he]
  norm_num

theorem stableLevyContinuousTruncation_abs_le_abs (x : ℝ) :
    |stableLevyContinuousTruncation x| ≤ |x| := by
  rw [stableLevyContinuousTruncation,abs_mul,
    abs_of_nonneg (stableLevyContinuousCutoff_bounds x).1]
  exact mul_le_of_le_one_right (abs_nonneg x) (stableLevyContinuousCutoff_bounds x).2

theorem stableLevyContinuousTruncation_abs_le_one (x : ℝ) :
    |stableLevyContinuousTruncation x| ≤ 1 := by
  by_cases hx : |x| ≤ 1
  · exact (stableLevyContinuousTruncation_abs_le_abs x).trans hx
  · rw [stableLevyContinuousTruncation_large x (le_of_not_ge hx),abs_zero]
    norm_num

end ProSto.Basics
