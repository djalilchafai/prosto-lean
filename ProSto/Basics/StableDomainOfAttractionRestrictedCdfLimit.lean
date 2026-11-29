import ProSto.Basics.StableDomainOfAttractionRestrictedCdfIdentities

/-! The actual unnormalized CDF limits of original-law jumps away from
zero, including original atoms and asymmetric/one-sided tails. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
noncomputable section
namespace ProSto.Basics

def stableDomainRestrictedLimitCdf (α p ε x : ℝ) : ℝ :=
  if x < -ε then (1-p)*(-x)^(-α)
  else if x ≤ ε then (1-p)*ε^(-α)
  else ε^(-α)-p*x^(-α)

theorem stableDomain_restricted_cdf_limit (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {α p : ℝ} (h : StableDomainOfAttractionTails μ α p) (a : ℕ → ℝ)
    (ha : StableDomainOfAttractionNormalization μ a) (ε x : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => (stableDomainRestrictedJumpFiniteMeasure μ a ε n : Measure ℝ).real (Iic x))
      atTop (𝓝 (stableDomainRestrictedLimitCdf α p ε x)) := by
  by_cases hx : x < -ε
  · simp only [stableDomainRestrictedLimitCdf,ite_eq_left hx]
    have hx0 : 0 < -x := by linarith
    have ht := (stableDomain_scaled_negative_tail_limit μ h a ha (-x) hx0).add
      (stableDomain_scaled_singleton_vanish μ h a ha x (by linarith))
    simp only [add_zero] at ht
    apply ht.congr'
    filter_upwards [] with n
    change (n : ℝ)*stableDomainNegativeTail μ ((-x)*a n)+
      (stableDomainScaledJumpMeasure μ a n).real {x} =
        ((stableDomainScaledJumpMeasure μ a n).restrict {y : ℝ | ε < |y|}).real (Iic x)
    rw [stableDomain_restricted_cdf_lower _ ε x hx,
      ← stableDomain_scaled_negative_mass μ a n (ha.positive n) (-x)]
    simp only [neg_neg]
  · by_cases hx1 : x ≤ ε
    · simp only [stableDomainRestrictedLimitCdf,ite_eq_right hx,ite_eq_left hx1]
      have ht := stableDomain_scaled_negative_tail_limit μ h a ha ε hε
      apply ht.congr'
      filter_upwards [] with n
      change _ = ((stableDomainScaledJumpMeasure μ a n).restrict {y : ℝ | ε < |y|}).real (Iic x)
      rw [
        stableDomain_restricted_cdf_middle _ ε x (le_of_not_gt hx) hx1,
        stableDomain_scaled_negative_mass μ a n (ha.positive n)]
    · simp only [stableDomainRestrictedLimitCdf,ite_eq_right hx,ite_eq_right hx1]
      have hxp : ε < x := lt_of_not_ge hx1
      have ht := ((stableDomain_scaled_negative_tail_limit μ h a ha ε hε).add
        (stableDomain_scaled_positive_tail_limit μ h a ha ε hε)).sub
          (stableDomain_scaled_positive_tail_limit μ h a ha x (hε.trans hxp))
      have he : (1-p)*ε^(-α)+p*ε^(-α)-p*x^(-α) = ε^(-α)-p*x^(-α) := by ring
      rw [he] at ht
      apply ht.congr'
      filter_upwards [] with n
      change _ = ((stableDomainScaledJumpMeasure μ a n).restrict {y : ℝ | ε < |y|}).real (Iic x)
      rw [
        stableDomain_restricted_cdf_upper _ ε x hε hxp,
        stableDomain_scaled_negative_mass μ a n (ha.positive n),
        stableDomain_scaled_positive_mass μ a n (ha.positive n),
        stableDomain_scaled_positive_mass μ a n (ha.positive n)]

end ProSto.Basics
