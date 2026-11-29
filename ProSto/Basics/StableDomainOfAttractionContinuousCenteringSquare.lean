import ProSto.Basics.StableDomainOfAttractionContinuousCentering
import ProSto.Basics.StableDomainOfAttractionScaledSecondMoment

/-! The actual continuous-compensation phase has negligible squared
error at the iid array scale, including the alpha-one case. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
noncomputable section
namespace ProSto.Basics

theorem stableDomainCompensationDifferenceMean_bound (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (a : ℕ → ℝ) (n : ℕ) (hn : 0 < a n) :
    |stableDomainCompensationDifferenceMean μ a n| ≤ 2*stableDomainAbsoluteTail μ ((1/2)*a n) := by
  let B : ℝ → ℝ := {x : ℝ | (1/2)*a n < |x|}.indicator (fun _ => 2)
  have hB : Integrable B μ := (integrable_const 2).indicator (by measurability)
  have hb : ∀ᵐ x ∂μ, ‖stableLevyCompensationDifference (x/a n)‖ ≤ B x := by
    filter_upwards [] with x
    by_cases hx : (1/2)*a n < |x|
    · rw [show B x = 2 from Set.indicator_of_mem
        (show x ∈ {y : ℝ | (1/2)*a n < |y|} from hx) (fun _ : ℝ => 2)]
      exact stableLevyCompensationDifference_abs_bound _
    · have hx' : |x/a n| ≤ 1/2 := by
        rw [abs_div,abs_of_pos hn]
        exact (div_le_iff₀ hn).mpr (le_of_not_gt hx)
      rw [stableLevyCompensationDifference_small _ hx',norm_zero]
      have he : B x = 0 := Set.indicator_of_notMem
        (show x ∉ {y : ℝ | (1/2)*a n < |y|} from hx) _
      rw [he]
  have hh := norm_integral_le_of_norm_le hB hb
  change |stableDomainCompensationDifferenceMean μ a n| ≤ _ at hh
  have he : (∫ x, B x ∂μ) = 2*stableDomainAbsoluteTail μ ((1/2)*a n) := by
    change (∫ x, {y : ℝ | (1/2)*a n < |y|}.indicator (fun _ : ℝ => 2) x ∂μ) = _
    rw [integral_indicator_const (2 : ℝ) (by measurability)]
    change μ.real {y : ℝ | (1/2)*a n < |y|}*2 = _
    unfold stableDomainAbsoluteTail
    ring
  rw [he] at hh
  exact hh

theorem stableDomainCompensationDifferenceMean_square_zero (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {α p : ℝ} (h : StableDomainOfAttractionTails μ α p) (a : ℕ → ℝ)
    (ha : StableDomainOfAttractionNormalization μ a) :
    Tendsto (fun n : ℕ => (n : ℝ)*(stableDomainCompensationDifferenceMean μ a n)^2)
      atTop (𝓝 0) := by
  have ht := (stableDomain_scaled_tail_square_zero μ h a ha (1/2) (by norm_num)).const_mul 4
  simp only [mul_zero] at ht
  apply squeeze_zero (fun n => by positivity) (fun n => ?_) ht
  have hb := stableDomainCompensationDifferenceMean_bound μ a n (ha.positive n)
  have hH := stableDomain_absolute_tail_nonneg μ ((1/2)*a n)
  have hs : (stableDomainCompensationDifferenceMean μ a n)^2 ≤
      4*(stableDomainAbsoluteTail μ ((1/2)*a n))^2 := by
    nlinarith [sq_abs (stableDomainCompensationDifferenceMean μ a n),
      abs_nonneg (stableDomainCompensationDifferenceMean μ a n)]
  have hh := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg n)
  nlinarith only [hh]

theorem stableDomainContinuousCenteringMean_square_zero (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {α p : ℝ} (h : StableDomainOfAttractionTails μ α p) (a : ℕ → ℝ)
    (ha : StableDomainOfAttractionNormalization μ a) :
    Tendsto (fun n : ℕ => (n : ℝ)*(stableDomainContinuousCenteringMean μ a n)^2)
      atTop (𝓝 0) := by
  have hm : Tendsto (fun n : ℕ => (n : ℝ)*(stableDomainTruncatedMean μ (a n)/a n)^2)
      atTop (𝓝 0) := by
    apply (stableDomain_centering_square_zero μ h a ha).congr'
    filter_upwards [] with n
    field_simp
  have ht := (hm.const_mul 2).add
    ((stableDomainCompensationDifferenceMean_square_zero μ h a ha).const_mul 2)
  simp only [mul_zero,add_zero] at ht
  apply squeeze_zero (fun n => by positivity) (fun n => ?_) ht
  rw [stableDomainContinuousCenteringMean_identity μ a n (ha.positive n)]
  have hs := sq_nonneg (stableDomainTruncatedMean μ (a n)/a n+
    stableDomainCompensationDifferenceMean μ a n)
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith [mul_nonneg hn hs]

end ProSto.Basics
