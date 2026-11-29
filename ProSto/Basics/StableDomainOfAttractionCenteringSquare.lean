import ProSto.Basics.StableDomainOfAttractionTruncatedMeanBound

/-! The squared canonical centering per summand is negligible at the iid
array scale. This is derived, including alpha one and infinite ordinary
means, from the original tail normalization and small-jump control. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
noncomputable section
namespace ProSto.Basics

theorem stableDomain_scaled_tail_square_zero (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {α p : ℝ} (h : StableDomainOfAttractionTails μ α p) (a : ℕ → ℝ)
    (ha : StableDomainOfAttractionNormalization μ a) (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun n : ℕ => (n : ℝ)*(stableDomainAbsoluteTail μ (δ*a n))^2) atTop (𝓝 0) := by
  have ht := stableDomain_scaled_tail_limit μ h a ha δ hδ
  have hh : Tendsto (fun n => stableDomainAbsoluteTail μ (δ*a n)) atTop (𝓝 0) := by
    have hh := ht.mul tendsto_one_div_atTop_nhds_zero_nat
    simp only [mul_zero] at hh
    apply hh.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    field_simp
  have hh' := ht.mul hh
  simpa only [mul_zero,mul_assoc,pow_two] using hh'

theorem stableDomain_centering_square_bound (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (a : ℕ → ℝ) (ha : ∀ n, 0 < a n) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (n : ℕ) :
    (n : ℝ)/(a n)^2*(stableDomainTruncatedMean μ (a n))^2 ≤
      2*stableDomainScaledSmallSecondMoment μ a δ n+
        2*(n : ℝ)*(stableDomainAbsoluteTail μ (δ*a n))^2 := by
  let m := stableDomainTruncatedMean μ (a n)
  let z := stableDomainTruncatedMean μ (δ*a n)
  let H := stableDomainAbsoluteTail μ (δ*a n)
  have hz := stableDomain_truncated_mean_square_bound μ (δ*a n) (mul_pos hδ (ha n)).le
  have hd := stableDomain_truncated_mean_difference_bound μ (a n) (δ*a n)
    (mul_pos hδ (ha n)).le (by nlinarith [ha n])
  change |m-z| ≤ a n*H at hd
  have hH : 0 ≤ H := stableDomain_absolute_tail_nonneg μ _
  have hds : (m-z)^2 ≤ (a n)^2*H^2 := by
    have hds := sq_le_sq₀ (abs_nonneg (m-z)) (mul_nonneg (ha n).le hH) |>.mpr hd
    nlinarith [sq_abs (m-z)]
  have hm : m^2 ≤ 2*stableDomainTruncatedSecondMoment μ (δ*a n)+2*(a n)^2*H^2 := by
    change z^2 ≤ _ at hz
    nlinarith [sq_nonneg (m-2*z)]
  have hh := mul_le_mul_of_nonneg_left hm
    (div_nonneg (Nat.cast_nonneg n) (sq_nonneg (a n)))
  apply hh.trans_eq
  dsimp [stableDomainScaledSmallSecondMoment,H]
  field_simp [(ha n).ne']
  <;> ring

theorem stableDomain_centering_square_zero (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {α p : ℝ} (h : StableDomainOfAttractionTails μ α p) (a : ℕ → ℝ)
    (ha : StableDomainOfAttractionNormalization μ a) :
    Tendsto (fun n : ℕ => (n : ℝ)/(a n)^2*(stableDomainTruncatedMean μ (a n))^2)
      atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro η hη
  obtain ⟨δ,hδ,hδ1,hsmall⟩ := stableDomain_small_jump_second_moment_uniform μ h a ha
    (η/8) (by positivity)
  have ht := stableDomain_scaled_tail_square_zero μ h a ha δ hδ
  filter_upwards [hsmall δ hδ le_rfl,ht.eventually (eventually_lt_nhds (show (0 : ℝ) < η/4 by positivity))]
    with n hn htn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  have hb := stableDomain_centering_square_bound μ a ha.positive δ hδ hδ1 n
  linarith

end ProSto.Basics
