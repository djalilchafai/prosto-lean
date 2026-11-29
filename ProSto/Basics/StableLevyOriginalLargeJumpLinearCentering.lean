import ProSto.Basics.StableLevyOriginalLargeJumpCentering
import ProSto.Basics.StableLevyOriginalLargeJumpApproximation

/-! Replacing the actual floor-index compensation by linear time costs
at most one bounded compensation mean, which tends to zero. This does
not require integrability of the original large increments. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal BigOperators
noncomputable section
namespace ProSto.Basics

def stableLevyOriginalLargeLinearWalk {Ω : Type*} (X : ℕ → Ω → ℝ) (μ : Measure ℝ)
    (a : ℕ → ℝ) (ε : ℝ) (n : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  (∑ k ∈ Finset.range (ProSto.Brownian.donskerFloorClock n t),stableLevyOriginalLargeTransform a ε n (X k ω))-
    (n : ℝ)*(t : ℝ)*stableLevyOriginalLargeMean μ a ε n

theorem stableLevyOriginalLargeMean_tendsto_zero (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {α p : ℝ} (h : StableDomainOfAttractionTails μ α p) (a : ℕ → ℝ)
    (ha : StableDomainOfAttractionNormalization μ a) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (stableLevyOriginalLargeMean μ a ε) atTop (𝓝 0) := by
  have ht := (stableLevyOriginalLargeMean_scaled_limit μ h a ha ε hε).div_atTop
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  exact mul_div_cancel_left₀ _ (show (n : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr hn.ne')

theorem stableLevyOriginalLargeLinearWalk_measurable {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → ℝ) (hm : ∀ k,Measurable (X k)) (μ : Measure ℝ)
    (a : ℕ → ℝ) (ε : ℝ) (n : ℕ) (t : ℝ≥0) :
    Measurable (stableLevyOriginalLargeLinearWalk X μ a ε n t) :=
  (Finset.measurable_sum _ (fun k _ => (stableLevyOriginalLargeTransform_measurable a ε n).comp (hm k))).sub_const _

theorem stableLevyOriginalLargeLinearWalk_isCadlag {Ω : Type*}
    (X : ℕ → Ω → ℝ) (μ : Measure ℝ) (a : ℕ → ℝ) (ε : ℝ) (n : ℕ) (ω : Ω) :
    IsCadlag (fun t => stableLevyOriginalLargeLinearWalk X μ a ε n t ω) := by
  exact (stableLevy_floor_step_isCadlag
    (fun m => ∑ k ∈ Finset.range m,stableLevyOriginalLargeTransform a ε n (X k ω)) n).continuous_comp₂
    (show Continuous (fun t : ℝ≥0 => (n : ℝ)*(t : ℝ)*stableLevyOriginalLargeMean μ a ε n) by fun_prop).isCadlag continuous_sub

theorem stableLevyOriginalLargeLinearWalk_floor_error {Ω : Type*}
    (X : ℕ → Ω → ℝ) (μ : Measure ℝ) (a : ℕ → ℝ) (ε : ℝ) (n : ℕ) (t : ℝ≥0) (ω : Ω) :
    dist (stableLevyOriginalLargeWalk X μ a ε n t ω)
      (stableLevyOriginalLargeLinearWalk X μ a ε n t ω) ≤ |stableLevyOriginalLargeMean μ a ε n| := by
  let m := ProSto.Brownian.donskerFloorClock n t
  have hfloor : (m : ℝ) ≤ (n : ℝ)*(t : ℝ) := Nat.floor_le (by positivity)
  have hlt : (n : ℝ)*(t : ℝ) < (m : ℝ)+1 := Nat.lt_floor_add_one _
  have hfrac : |(n : ℝ)*(t : ℝ)-(m : ℝ)| ≤ 1 := by rw [abs_of_nonneg (sub_nonneg.mpr hfloor)];linarith
  rw [Real.dist_eq]
  have he : stableLevyOriginalLargeWalk X μ a ε n t ω-stableLevyOriginalLargeLinearWalk X μ a ε n t ω =
      ((n : ℝ)*(t : ℝ)-(m : ℝ))*stableLevyOriginalLargeMean μ a ε n := by
    unfold stableLevyOriginalLargeWalk stableLevyOriginalLargeLinearWalk
    dsimp only [m]
    ring
  rw [he,abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) hfrac

def stableLevyOriginalLargeLinearJ1Trajectory {Ω : Type*} (X : ℕ → Ω → ℝ) (μ : Measure ℝ)
    (a : ℕ → ℝ) (ε : ℝ) (n : ℕ) (T : ℝ≥0) : Ω → StableLevyJ1Path :=
  stableLevyJ1ProcessTrajectory (stableLevyOriginalLargeLinearWalk X μ a ε n)
    (stableLevyOriginalLargeLinearWalk_isCadlag X μ a ε n) T

theorem stableLevyOriginalLargeLinearJ1Trajectory_floor_error {Ω : Type*}
    (X : ℕ → Ω → ℝ) (μ : Measure ℝ) (a : ℕ → ℝ) (ε : ℝ) (n : ℕ) (T : ℝ≥0) (ω : Ω) :
    dist (stableLevyOriginalLargeJ1Trajectory X μ a ε n T ω)
      (stableLevyOriginalLargeLinearJ1Trajectory X μ a ε n T ω) ≤ |stableLevyOriginalLargeMean μ a ε n| :=
  stableLevyJ1_dist_le_of_uniform_bound _ _ _ (abs_nonneg _)
    (fun t => stableLevyOriginalLargeLinearWalk_floor_error X μ a ε n _ ω)

end ProSto.Basics
