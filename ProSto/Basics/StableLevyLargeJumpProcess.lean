import ProSto.Basics.StableLevyDriftedCompoundJointFourier
import ProSto.Basics.StableLevyLargeJumpExponent
import ProSto.Basics.StableLevyCompoundPathScalarLaws

/-! The actual large-jump process with bounded canonical compensation.
Unbounded mark laws and alpha <= 1 are allowed; no mark first moment is
used to define or identify this process. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace ProSto.Basics

def stableLevyLargeJumpInput (α p ε : ℝ) : Measure StableLevyCompoundPathSample :=
  stableLevyCompoundPathInput (stableLevyTruncatedJumpLaw α p ε) (stableLevyLargeJumpRate α ε)

def stableLevyLargeJumpProcess (α p ε : ℝ) (ω : StableLevyCompoundPathSample) (t : ℝ≥0) : ℝ :=
  stableLevyDriftedCompoundPath (stableLevyLargeJumpDrift α p ε) (stableLevyLargeJumpRate α ε) ω t

theorem stableLevyLargeJumpInput_probability (α p ε : ℝ)
    (hα : 0 < α) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hε : 0 < ε) :
    IsProbabilityMeasure (stableLevyLargeJumpInput α p ε) := by
  haveI := stableLevyTruncatedJumpLaw_probability α p ε hα hp0 hp1 hε
  exact stableLevyCompoundPathInput_probability _ _ (rpow_pos_of_pos hε _)

theorem stableLevyLargeJumpProcess_measurable (α p ε : ℝ) (t : ℝ≥0) :
    Measurable (fun ω => stableLevyLargeJumpProcess α p ε ω t) :=
  (stableLevyCompoundPath_measurable t).sub_const _

theorem stableLevyLargeJumpProcess_isCadlag (α p ε : ℝ) (ω : StableLevyCompoundPathSample) :
    IsCadlag (stableLevyLargeJumpProcess α p ε ω) := by
  exact (stableLevyCompoundPath_isCadlag ω).continuous_comp₂
    (show Continuous (fun t : ℝ≥0 => stableLevyLargeJumpRate α ε*(t : ℝ)*stableLevyLargeJumpDrift α p ε) by fun_prop).isCadlag continuous_sub

theorem stableLevyLargeJumpProcess_zero (α p ε : ℝ) (ω : StableLevyCompoundPathSample) :
    stableLevyLargeJumpProcess α p ε ω 0 = 0 := by
  simp [stableLevyLargeJumpProcess,stableLevyDriftedCompoundPath,stableLevyCompoundPath_zero]

theorem stableLevyLargeJumpProcess_joint_fourier (α p ε : ℝ)
    (hα : 0 < α) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hε : 0 < ε)
    {k : ℕ} (u : Fin (k+1) → ℝ≥0) (hu : Monotone u) (θ : Fin k → ℝ) :
    (∫ ω,∏ j : Fin k,Complex.exp ((((stableLevyLargeJumpProcess α p ε ω (u j.succ)-
      stableLevyLargeJumpProcess α p ε ω (u j.castSucc))*θ j : ℝ) : ℂ)*Complex.I)
      ∂stableLevyLargeJumpInput α p ε) =
      ∏ j : Fin k,Complex.exp ((((u j.succ : ℝ)-(u j.castSucc : ℝ) : ℝ) : ℂ)*stableLevyLargeJumpExponent α p ε (θ j)) := by
  haveI := stableLevyTruncatedJumpLaw_probability α p ε hα hp0 hp1 hε
  change (∫ ω,∏ j : Fin k,Complex.exp ((((stableLevyDriftedCompoundPath (stableLevyLargeJumpDrift α p ε)
    (stableLevyLargeJumpRate α ε) ω (u j.succ)-stableLevyDriftedCompoundPath (stableLevyLargeJumpDrift α p ε)
    (stableLevyLargeJumpRate α ε) ω (u j.castSucc))*θ j : ℝ) : ℂ)*Complex.I)
    ∂stableLevyCompoundPathInput (stableLevyTruncatedJumpLaw α p ε) (stableLevyLargeJumpRate α ε)) = _
  rw [stableLevyDriftedCompoundPath_joint_fourier (stableLevyTruncatedJumpLaw α p ε) (stableLevyLargeJumpRate α ε)
    (rpow_pos_of_pos hε _) (stableLevyLargeJumpDrift α p ε) u hu θ]
  apply Finset.prod_congr rfl
  intro j hj
  rw [← stableLevyLargeJumpExponent_normalized α p ε (θ j) hα hp0 hp1 hε]
  congr 1
  push_cast
  ring

end ProSto.Basics
