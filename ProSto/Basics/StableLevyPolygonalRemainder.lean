import ProSto.Basics.StableLevyOriginalPolygonalWalk
import ProSto.Basics.StableLevyMovingIncrementNegligible

/-! The actual printed interpolation remainder vanishes at each fixed
observation time under the original law, without any moment assumption.
This is not a uniform or J1 approximation by the step process. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

theorem stableLevy_original_polygonal_remainder_inMeasure {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hm : ∀ k, Measurable (X k)) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hl : ∀ k, HasLaw (X k) μ P) (a : ℕ → ℝ)
    (ha : StableDomainOfAttractionNormalization μ a) (t : ℝ≥0) :
    TendstoInMeasure P (fun n ω => stableLevyOriginalPolygonalWalk X μ a n t ω-
      stableLevyOriginalWalk X μ a n t ω) atTop (fun _ => 0) := by
  let b : ℕ → ℝ := fun n => stableLevyOriginalFraction n t
  have hb (n : ℕ) : 0 ≤ b n ∧ b n ≤ 1 := stableLevyOriginalFraction_bounds n t
  have hc : Tendsto (fun n => b n/a n) atTop (𝓝 0) :=
    squeeze_zero (fun n => div_nonneg (hb n).1 (ha.positive n).le)
      (fun n => div_le_div_of_nonneg_right (hb n).2 (ha.positive n).le)
      (tendsto_const_nhds.div_atTop ha.diverges)
  have hr := stableDomainContinuousCenteringMean_tendsto_zero μ a ha.diverges
  have hbound (n : ℕ) : ‖b n*stableDomainContinuousCenteringMean μ a n‖ ≤
      ‖stableDomainContinuousCenteringMean μ a n‖ := by
    rw [norm_mul]
    have hn : ‖b n‖ ≤ 1 := by simpa only [Real.norm_eq_abs,abs_of_nonneg (hb n).1] using (hb n).2
    exact mul_le_of_le_one_left (norm_nonneg _) hn
  have hd : Tendsto (fun n => -(b n*stableDomainContinuousCenteringMean μ a n)) atTop (𝓝 0) := by
    simpa only [neg_zero] using (squeeze_zero_norm hbound (by simpa only [norm_zero] using hr.norm)).neg
  have hh := stableLevy_moving_affine_increment_inMeasure P X hm
    (fun k => (hl k).identDistrib (hl 0)) (fun n => ProSto.Brownian.donskerFloorClock n t)
    (fun n => b n/a n) (fun n => -(b n*stableDomainContinuousCenteringMean μ a n)) hc hd
  apply TendstoInMeasure.congr_left (h_tendsto := hh)
  intro n
  apply Eventually.of_forall
  intro ω
  dsimp only
  rw [stableLevyOriginalPolygonalWalk_sub_step]
  dsimp only [b]
  ring

end ProSto.Basics
