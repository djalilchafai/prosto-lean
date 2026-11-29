import ProSto.Basics.StableLevyOriginalLargeJumpDefinitions
import ProSto.Basics.StableLevyOriginalSmallJumpMaximum

/-! Exact pointwise decomposition of the original compensated walk. Only
bounded compensations are integrated; no original first moment is used.
The equalities include row zero, cutoff zero, and all sample points. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace ProSto.Basics

theorem stableLevyOriginal_transform_decomposition (a : ℕ → ℝ) (ε : ℝ) (n : ℕ) (x : ℝ) :
    x/a n = stableLevyOriginalSmallTransform a ε n x+stableLevyOriginalLargeTransform a ε n x := by
  by_cases h : ε < |x/a n|
  · simp [stableLevyOriginalSmallTransform,stableDomainTruncate,stableLevyOriginalLargeTransform,
      stableLevyLargeJumpEvent, h,not_le.mpr h]
  · simp [stableLevyOriginalSmallTransform,stableDomainTruncate,stableLevyOriginalLargeTransform,
      stableLevyLargeJumpEvent,h,le_of_not_gt h]

theorem stableLevyOriginal_compensation_decomposition (a : ℕ → ℝ) (ε : ℝ)
    (hε : ε ≤ 1/2) (n : ℕ) (x : ℝ) :
    stableLevyContinuousTruncation (x/a n) =
      stableLevyOriginalSmallTransform a ε n x+stableLevyOriginalLargeCompensation a ε n x := by
  by_cases h : ε < |x/a n|
  · simp [stableLevyOriginalSmallTransform,stableDomainTruncate,stableLevyOriginalLargeCompensation,
      stableLevyLargeJumpEvent,h,not_le.mpr h]
  · have hx := (le_of_not_gt h).trans hε
    simp [stableLevyOriginalSmallTransform,stableDomainTruncate,stableLevyOriginalLargeCompensation,
      stableLevyLargeJumpEvent,h,le_of_not_gt h,stableLevyContinuousTruncation_small _ hx]

theorem stableLevyOriginal_mean_decomposition (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (a : ℕ → ℝ) (ε : ℝ) (hε0 : 0 ≤ ε) (hε : ε ≤ 1/2) (n : ℕ) :
    stableDomainContinuousCenteringMean μ a n =
      stableLevyOriginalSmallMean μ a ε n+stableLevyOriginalLargeMean μ a ε n := by
  unfold stableDomainContinuousCenteringMean stableLevyOriginalSmallMean stableLevyOriginalLargeMean
  simp_rw [stableLevyOriginal_compensation_decomposition a ε hε n]
  exact integral_add ((stableLevyOriginalSmallTransform_memLp μ a ε hε0 n).integrable (by norm_num))
    (stableLevyOriginalLargeCompensation_integrable μ a ε n)

theorem stableLevyOriginal_walk_decomposition {Ω : Type*} (X : ℕ → Ω → ℝ)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (a : ℕ → ℝ) (ε : ℝ)
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1/2) (n : ℕ) (t : ℝ≥0) (ω : Ω) :
    stableLevyOriginalWalk X μ a n t ω =
      stableLevyOriginalLargeWalk X μ a ε n t ω+stableLevyOriginalSmallWalk X μ a ε n t ω := by
  unfold stableLevyOriginalWalk stableLevyOriginalLargeWalk stableLevyOriginalSmallWalk
  simp_rw [stableLevyOriginalSmallIncrement]
  rw [Finset.sum_div]
  simp_rw [stableLevyOriginal_transform_decomposition a ε n]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,
    stableLevyOriginal_mean_decomposition μ a ε hε0 hε n]
  simp only [nsmul_eq_mul]
  ring

end ProSto.Basics
