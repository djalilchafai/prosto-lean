import ProSto.Basics.StableDomainOfAttractionTailHypotheses

/-! The limiting positive and negative Lévy tails, derived from actual
regularly varying original-law tails and the tail normalization. This is
not yet a characteristic-function or distributional limit theorem. -/
open MeasureTheory Filter
open scoped Topology
noncomputable section
namespace ProSto.Basics

theorem stableDomain_scaled_tail_limit (μ : Measure ℝ) {α p : ℝ}
    (h : StableDomainOfAttractionTails μ α p) (a : ℕ → ℝ)
    (ha : StableDomainOfAttractionNormalization μ a) (r : ℝ) (hr : 0 < r) :
    Tendsto (fun n : ℕ => (n : ℝ)*stableDomainAbsoluteTail μ (r*a n))
      atTop (𝓝 (r^(-α))) := by
  have hh := ha.tail_scale.mul ((h.regular_variation r hr).comp ha.diverges)
  simp only [one_mul] at hh
  apply hh.congr'
  filter_upwards [ha.diverges.eventually h.absolute_tail_pos] with n hn
  dsimp only [Function.comp_def]
  field_simp [hn.ne']
  <;> ring

theorem stableDomain_scaled_positive_tail_limit (μ : Measure ℝ) {α p : ℝ}
    (h : StableDomainOfAttractionTails μ α p) (a : ℕ → ℝ)
    (ha : StableDomainOfAttractionNormalization μ a) (r : ℝ) (hr : 0 < r) :
    Tendsto (fun n : ℕ => (n : ℝ)*stableDomainPositiveTail μ (r*a n))
      atTop (𝓝 (p*r^(-α))) := by
  have hs : Tendsto (fun n => r*a n) atTop atTop := ha.diverges.const_mul_atTop hr
  have hh := (stableDomain_scaled_tail_limit μ h a ha r hr).mul (h.positive_balance.comp hs)
  rw [mul_comm (r^(-α)) p] at hh
  apply hh.congr'
  filter_upwards [hs.eventually h.absolute_tail_pos] with n hn
  dsimp only [Function.comp_def]
  field_simp [hn.ne']
  <;> ring

theorem stableDomain_scaled_negative_tail_limit (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {α p : ℝ} (h : StableDomainOfAttractionTails μ α p) (a : ℕ → ℝ)
    (ha : StableDomainOfAttractionNormalization μ a) (r : ℝ) (hr : 0 < r) :
    Tendsto (fun n : ℕ => (n : ℝ)*stableDomainNegativeTail μ (r*a n))
      atTop (𝓝 ((1-p)*r^(-α))) := by
  have hs : Tendsto (fun n => r*a n) atTop atTop := ha.diverges.const_mul_atTop hr
  have hh := (stableDomain_scaled_tail_limit μ h a ha r hr).mul (h.negative_balance.comp hs)
  rw [mul_comm (r^(-α)) (1-p)] at hh
  apply hh.congr'
  filter_upwards [hs.eventually h.absolute_tail_pos] with n hn
  dsimp only [Function.comp_def]
  field_simp [hn.ne']
  <;> ring

end ProSto.Basics
