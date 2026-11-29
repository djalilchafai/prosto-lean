import ProSto.Basics.StableDomainOfAttractionScaledTails

/-! Actual rescaled jump measures from the original law. Their masses on
positive and negative tails and on intervals away from zero are derived,
not assumed vague-convergence or characteristic-exponent contracts. -/
open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace ProSto.Basics

def stableDomainScaledJumpMeasure (μ : Measure ℝ) (a : ℕ → ℝ) (n : ℕ) : Measure ℝ :=
  n • μ.map (fun x => x/a n)

instance stableDomainScaledJumpMeasure_finite (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (a : ℕ → ℝ) (n : ℕ) : IsFiniteMeasure (stableDomainScaledJumpMeasure μ a n) := by
  unfold stableDomainScaledJumpMeasure
  infer_instance

theorem stableDomain_scaled_positive_mass (μ : Measure ℝ) (a : ℕ → ℝ)
    (n : ℕ) (hn : 0 < a n) (r : ℝ) :
    (stableDomainScaledJumpMeasure μ a n).real (Ioi r) =
      (n : ℝ)*stableDomainPositiveTail μ (r*a n) := by
  have hm : Measurable (fun x : ℝ => x/a n) := measurable_id.div_const _
  have he : (fun x : ℝ => x/a n) ⁻¹' Ioi r = Ioi (r*a n) := by
    ext x
    exact lt_div_iff₀ hn
  simp only [measureReal_def,stableDomainScaledJumpMeasure,Measure.smul_apply,nsmul_eq_mul,
    Measure.map_apply hm measurableSet_Ioi,he,ENNReal.toReal_mul,ENNReal.toReal_natCast,
    stableDomainPositiveTail]

theorem stableDomain_scaled_negative_mass (μ : Measure ℝ) (a : ℕ → ℝ)
    (n : ℕ) (hn : 0 < a n) (r : ℝ) :
    (stableDomainScaledJumpMeasure μ a n).real (Iio (-r)) =
      (n : ℝ)*stableDomainNegativeTail μ (r*a n) := by
  have hm : Measurable (fun x : ℝ => x/a n) := measurable_id.div_const _
  have he : (fun x : ℝ => x/a n) ⁻¹' Iio (-r) = Iio (-(r*a n)) := by
    ext x
    change x/a n < -r ↔ x < -(r*a n)
    rw [div_lt_iff₀ hn,neg_mul]
  simp only [measureReal_def,stableDomainScaledJumpMeasure,Measure.smul_apply,nsmul_eq_mul,
    Measure.map_apply hm measurableSet_Iio,he,ENNReal.toReal_mul,ENNReal.toReal_natCast,
    stableDomainNegativeTail]

theorem stableDomain_scaled_absolute_mass (μ : Measure ℝ) (a : ℕ → ℝ)
    (n : ℕ) (hn : 0 < a n) (r : ℝ) :
    (stableDomainScaledJumpMeasure μ a n).real {x : ℝ | r < |x|} =
      (n : ℝ)*stableDomainAbsoluteTail μ (r*a n) := by
  have hm : Measurable (fun x : ℝ => x/a n) := measurable_id.div_const _
  have he : (fun x : ℝ => x/a n) ⁻¹' {x : ℝ | r < |x|} =
      {x : ℝ | r*a n < |x|} := by
    ext x
    change r < |x/a n| ↔ r*a n < |x|
    rw [abs_div,abs_of_pos hn]
    exact lt_div_iff₀ hn
  simp only [measureReal_def,stableDomainScaledJumpMeasure,Measure.smul_apply,nsmul_eq_mul,
    Measure.map_apply hm (by measurability : MeasurableSet {x : ℝ | r < |x|}),he,
    ENNReal.toReal_mul,ENNReal.toReal_natCast,stableDomainAbsoluteTail]

theorem stableDomain_scaled_positive_interval_limit (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {α p : ℝ} (h : StableDomainOfAttractionTails μ α p) (a : ℕ → ℝ)
    (ha : StableDomainOfAttractionNormalization μ a) (r s : ℝ) (hr : 0 < r) (hrs : r < s) :
    Tendsto (fun n => (stableDomainScaledJumpMeasure μ a n).real (Ioc r s))
      atTop (𝓝 (p*(r^(-α)-s^(-α)))) := by
  have hh := (stableDomain_scaled_positive_tail_limit μ h a ha r hr).sub
    (stableDomain_scaled_positive_tail_limit μ h a ha s (hr.trans hrs))
  have he (n : ℕ) : (stableDomainScaledJumpMeasure μ a n).real (Ioc r s) =
      (n : ℝ)*stableDomainPositiveTail μ (r*a n)-(n : ℝ)*stableDomainPositiveTail μ (s*a n) := by
    rw [← Ioi_sdiff_Ioi,measureReal_sdiff (Ioi_subset_Ioi hrs.le) measurableSet_Ioi,
      stableDomain_scaled_positive_mass μ a n (ha.positive n),
      stableDomain_scaled_positive_mass μ a n (ha.positive n)]
  rw [mul_sub] 
  simpa only [he] using hh

theorem stableDomain_scaled_negative_interval_limit (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {α p : ℝ} (h : StableDomainOfAttractionTails μ α p) (a : ℕ → ℝ)
    (ha : StableDomainOfAttractionNormalization μ a) (r s : ℝ) (hr : 0 < r) (hrs : r < s) :
    Tendsto (fun n => (stableDomainScaledJumpMeasure μ a n).real (Ico (-s) (-r)))
      atTop (𝓝 ((1-p)*(r^(-α)-s^(-α)))) := by
  have hh := (stableDomain_scaled_negative_tail_limit μ h a ha r hr).sub
    (stableDomain_scaled_negative_tail_limit μ h a ha s (hr.trans hrs))
  have he (n : ℕ) : (stableDomainScaledJumpMeasure μ a n).real (Ico (-s) (-r)) =
      (n : ℝ)*stableDomainNegativeTail μ (r*a n)-(n : ℝ)*stableDomainNegativeTail μ (s*a n) := by
    rw [← Iio_sdiff_Iio,measureReal_sdiff (Iio_subset_Iio (neg_le_neg hrs.le)) measurableSet_Iio,
      stableDomain_scaled_negative_mass μ a n (ha.positive n),
      stableDomain_scaled_negative_mass μ a n (ha.positive n)]
  rw [mul_sub]
  simpa only [he] using hh

end ProSto.Basics
