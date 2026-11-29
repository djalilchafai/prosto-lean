import ProSto.Basics.StableDomainOfAttractionIntegerNormalization

/-! Existence of a full tail normalization from the original regularly
varying probability law. Integer quantiles need no density or continuity
of the original distribution and remain positive at index zero. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
noncomputable section
namespace ProSto.Basics

theorem stableDomainIntegerNormalization_tail_scale (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {α p : ℝ} (h : StableDomainOfAttractionTails μ α p) :
    Tendsto (fun n : ℕ => (n : ℝ)*stableDomainAbsoluteTail μ (stableDomainIntegerNormalization μ n))
      atTop (𝓝 1) := by
  let a := stableDomainIntegerNormalization μ
  have hadiv := stableDomainIntegerNormalization_diverges μ h
  have hasub : Tendsto (fun n => a n-1) atTop atTop := by
    simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-1) hadiv
  have hquot : Tendsto (fun n => stableDomainAbsoluteTail μ (a n)/
      stableDomainAbsoluteTail μ (a n-1)) atTop (𝓝 1) := by
    have hh := (stableDomain_tail_add_one_ratio μ h).comp hasub
    simpa only [Function.comp_def,sub_add_cancel] using hh
  have hupper (n : ℕ) : (n : ℝ)*stableDomainAbsoluteTail μ (a n) ≤ (n : ℝ)/((n : ℝ)+1) := by
    have hh := mul_le_mul_of_nonneg_left (stableDomainIntegerNormalization_spec μ n).2.le
      (Nat.cast_nonneg n)
    simpa only [mul_one_div] using hh
  have hlower : ∀ᶠ n : ℕ in atTop,
      (stableDomainAbsoluteTail μ (a n)/stableDomainAbsoluteTail μ (a n-1))*
        ((n : ℝ)/((n : ℝ)+1)) ≤ (n : ℝ)*stableDomainAbsoluteTail μ (a n) := by
    filter_upwards [hadiv.eventually_ge_atTop 2] with n hn
    have hn' : 2 ≤ stableDomainIntegerNormalizationIndex μ n := by
      change (2 : ℝ) ≤ (stableDomainIntegerNormalizationIndex μ n : ℝ) at hn
      exact_mod_cast hn
    have hp := stableDomainAbsoluteTail_pos μ h (a n-1)
    have hprev := stableDomainIntegerNormalization_previous_tail μ n hn'
    have hm := mul_le_mul_of_nonneg_left hprev
      (div_nonneg (stableDomain_absolute_tail_nonneg μ (a n)) hp.le)
    rw [div_mul_cancel₀ _ hp.ne'] at hm
    have hh := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg n)
    convert hh using 1 <;> ring
  have ht := hquot.mul (tendsto_natCast_div_add_atTop (1 : ℝ))
  simp only [mul_one] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' ht
    (tendsto_natCast_div_add_atTop (1 : ℝ)) hlower (Eventually.of_forall hupper)

theorem stableDomain_normalization_from_tails (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {α p : ℝ} (h : StableDomainOfAttractionTails μ α p) :
    StableDomainOfAttractionNormalization μ (stableDomainIntegerNormalization μ) :=
  ⟨stableDomainIntegerNormalization_positive μ,
    stableDomainIntegerNormalization_diverges μ h,
    stableDomainIntegerNormalization_tail_scale μ h⟩

end ProSto.Basics
