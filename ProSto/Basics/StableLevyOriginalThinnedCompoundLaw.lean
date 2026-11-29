import ProSto.Basics.StableLevyOriginalLargeJumpCharacteristic
import ProSto.Basics.StableLevyJointFourierTrajectoryLawUniqueness
import ProSto.Basics.StableLevyJ1ActualTrajectoryLaws
import ProSto.Basics.StableLevyCompoundPathJointFourier

/-! Actual whole J1 path-law thinning at a fixed cutoff. The zeroed
original mark law and its actual conditional nonzero mark law give the
same compound trajectory after multiplying the rate by the actual event
probability. No path reconstruction or Poisson-thinning contract is used. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal BigOperators
noncomputable section
namespace ProSto.Basics

theorem stableLevyOriginal_thinned_compound_J1_law (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (a : ℕ → ℝ) (ε : ℝ) (n : ℕ) (r : ℝ) (hr : 0 < r)
    (hp : 0 < (stableLevyRareJumpProbability μ a ε n : ℝ)) (T : ℝ≥0) :
    (stableLevyCompoundPathInput (stableLevyOriginalLargeTransformLaw μ a ε n) r).map
      (stableLevyCompoundJ1Trajectory T) =
    (stableLevyCompoundPathInput (stableLevyLargeJumpMarkProbability μ a ε n)
      (r*(stableLevyRareJumpProbability μ a ε n : ℝ))).map (stableLevyCompoundJ1Trajectory T) := by
  haveI := stableLevyCompoundPathInput_probability (stableLevyOriginalLargeTransformLaw μ a ε n) r hr
  haveI := stableLevyCompoundPathInput_probability (stableLevyLargeJumpMarkProbability μ a ε n)
    (r*(stableLevyRareJumpProbability μ a ε n : ℝ)) (mul_pos hr hp)
  apply stableLevyJ1_process_law_eq_of_joint_fourier _ _ (fun t ω => stableLevyCompoundPath ω t)
    (fun t ω => stableLevyCompoundPath ω t) stableLevyCompoundPath_measurable stableLevyCompoundPath_measurable
    stableLevyCompoundPath_isCadlag stableLevyCompoundPath_isCadlag stableLevyCompoundPath_zero stableLevyCompoundPath_zero
  intro k u hu θ
  rw [stableLevyCompoundPath_joint_fourier _ r hr u hu θ,
    stableLevyCompoundPath_joint_fourier _ _ (mul_pos hr hp) u hu θ]
  apply Finset.prod_congr rfl
  intro j hj
  have hdt : 0 ≤ (u j.succ : ℝ)-(u j.castSucc : ℝ) := sub_nonneg.mpr (hu (Fin.castSucc_le_succ j))
  rw [stableLevyOriginalLargeTransformLaw_characteristic]
  have h₁ : 0 ≤ r*((u j.succ : ℝ)-(u j.castSucc : ℝ)) := mul_nonneg hr.le hdt
  have h₂ : 0 ≤ r*(stableLevyRareJumpProbability μ a ε n : ℝ)*((u j.succ : ℝ)-(u j.castSucc : ℝ)) :=
    mul_nonneg (mul_nonneg hr.le hp.le) hdt
  congr 1
  simp only [NNReal.coe_mk,Real.coe_toNNReal _ h₁,Real.coe_toNNReal _ h₂]
  push_cast
  ring

end ProSto.Basics
