import ProSto.Basics.StableLevyCompoundDriftedTrajectoryWeakConvergence
import ProSto.Basics.StableLevyOriginalLargeJumpCentering
import ProSto.Basics.StableLevyDyadicCompoundTrajectoryLimit

/-! Actual auxiliary rare-jump compound paths converge in J1 using the
original-law conditional marks and bounded compensations. The positive
rate convention at exceptional rows is explicit and eventually agrees
with n times the actual large-jump probability. This is not yet the
trajectory limit of the original discrete-time walk. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

def stableLevyOriginalRareCompoundRate (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (a : ℕ → ℝ) (ε : ℝ) (n : ℕ) : ℝ :=
  if 0 < (n : ℝ)*(stableLevyRareJumpProbability μ a ε n : ℝ)
    then (n : ℝ)*(stableLevyRareJumpProbability μ a ε n : ℝ) else 1

theorem stableLevyOriginalRareCompoundRate_positive (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (a : ℕ → ℝ) (ε : ℝ) (n : ℕ) : 0 < stableLevyOriginalRareCompoundRate μ a ε n := by
  unfold stableLevyOriginalRareCompoundRate
  split_ifs with h
  · exact h
  · norm_num

theorem stableLevyOriginalRareCompoundRate_eventually_eq (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {α p : ℝ} (h : StableDomainOfAttractionTails μ α p) (a : ℕ → ℝ)
    (ha : StableDomainOfAttractionNormalization μ a) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,stableLevyOriginalRareCompoundRate μ a ε n =
      (n : ℝ)*(stableLevyRareJumpProbability μ a ε n : ℝ) := by
  filter_upwards [(tendsto_order.mp (stableLevyRareJumpProbability_rate μ h a ha ε hε)).1 0
    (rpow_pos_of_pos hε (-α))] with n hn
  exact ite_eq_left hn

theorem stableLevyOriginalRareCompoundRate_limit (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {α p : ℝ} (h : StableDomainOfAttractionTails μ α p) (a : ℕ → ℝ)
    (ha : StableDomainOfAttractionNormalization μ a) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (stableLevyOriginalRareCompoundRate μ a ε) atTop (𝓝 (stableLevyLargeJumpRate α ε)) :=
  (stableLevyRareJumpProbability_rate μ h a ha ε hε).congr'
    ((stableLevyOriginalRareCompoundRate_eventually_eq μ h a ha ε hε).mono (fun _ hn => hn.symm))

theorem stableLevy_original_rare_compound_J1_distribution (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {α p : ℝ} (h : StableDomainOfAttractionTails μ α p) (a : ℕ → ℝ)
    (ha : StableDomainOfAttractionNormalization μ a) (ε : ℝ) (hε : 0 < ε) (T : ℝ≥0) (hT : 0 < T) :
    letI (n : ℕ) := stableLevyCompoundPathInput_probability
      (stableLevyLargeJumpMarkProbability μ a ε n) (stableLevyOriginalRareCompoundRate μ a ε n)
      (stableLevyOriginalRareCompoundRate_positive μ a ε n)
    letI := stableLevyLargeJumpInput_probability α p ε h.alpha_pos h.balance_nonneg h.balance_le_one hε
    TendstoInDistribution
      (fun n : ℕ => stableLevyCompoundDriftedJ1Trajectory ((n : ℝ)*stableLevyOriginalLargeMean μ a ε n) T)
      atTop (stableLevyLargeJumpJ1Trajectory α p ε T)
      (fun n : ℕ => stableLevyCompoundPathInput (stableLevyLargeJumpMarkProbability μ a ε n)
        (stableLevyOriginalRareCompoundRate μ a ε n)) (stableLevyLargeJumpInput α p ε) := by
  haveI (n : ℕ) := stableLevyCompoundPathInput_probability
    (stableLevyLargeJumpMarkProbability μ a ε n) (stableLevyOriginalRareCompoundRate μ a ε n)
    (stableLevyOriginalRareCompoundRate_positive μ a ε n)
  haveI := stableLevyLargeJumpInput_probability α p ε h.alpha_pos h.balance_nonneg h.balance_le_one hε
  haveI := stableLevyCompoundPathInput_probability
    (stableLevyTruncatedJumpProbabilityMeasure α p ε h.alpha_pos h.balance_nonneg h.balance_le_one hε)
    (stableLevyLargeJumpRate α ε) (rpow_pos_of_pos hε _)
  have hh := stableLevyCompound_drifted_J1_distribution T hT (stableLevyLargeJumpMarkProbability μ a ε)
    (stableLevyTruncatedJumpProbabilityMeasure α p ε h.alpha_pos h.balance_nonneg h.balance_le_one hε)
    (stableLevyOriginalRareCompoundRate μ a ε) (stableLevyOriginalRareCompoundRate_positive μ a ε)
    (stableLevyLargeJumpRate α ε) (rpow_pos_of_pos hε _)
    (stableLevyLargeJumpMarkProbability_weak_limit μ h a ha ε hε)
    (stableLevyOriginalRareCompoundRate_limit μ h a ha ε hε)
    (fun n : ℕ => (n : ℝ)*stableLevyOriginalLargeMean μ a ε n)
    (stableLevyLargeJumpRate α ε*stableLevyLargeJumpDrift α p ε)
    (stableLevyOriginalLargeMean_scaled_limit μ h a ha ε hε)
  apply hh.congr (fun _ => Eventually.of_forall (fun _ => rfl))
  apply Eventually.of_forall
  intro ω
  apply StableLevyJ1Path.ext
  funext t
  rw [stableLevyCompoundDriftedJ1Trajectory_apply]
  change stableLevyCompoundPath ω (stableLevyJ1ScaledTime T t)-
      (stableLevyLargeJumpRate α ε*stableLevyLargeJumpDrift α p ε)*(stableLevyJ1ScaledTime T t : ℝ) =
    stableLevyCompoundPath ω (stableLevyJ1ScaledTime T t)-
      stableLevyLargeJumpRate α ε*(stableLevyJ1ScaledTime T t : ℝ)*stableLevyLargeJumpDrift α p ε
  ring

end ProSto.Basics
