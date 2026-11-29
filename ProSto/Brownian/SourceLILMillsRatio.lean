import ProSto.Gaussian.GaussianMaximumGumbelMills
import ProSto.Brownian.HittingLawRemarksGaussianCDFDerivative

/-! The distribution-function and derivative form of Mills' bounds used in the LIL. -/
open MeasureTheory ProbabilityTheory Set ProSto.Gaussian
noncomputable section
namespace ProSto.Brownian

theorem source_lil_mills_ratio (x : ℝ) (hx : 0 < x) :
    let Φ := cdf (gaussianReal 0 1)
    x/(x^2+1) ≤ (1-Φ x)/deriv Φ x ∧ (1-Φ x)/deriv Φ x ≤ 1/x ∧
      (1 ≤ x → deriv Φ x/(2*x) ≤ x/(x^2+1)*deriv Φ x ∧
        x/(x^2+1)*deriv Φ x ≤ 1-Φ x) := by
  have hc := probReal_add_probReal_compl (μ := gaussianReal 0 1) (s := Iic x) measurableSet_Iic
  rw [compl_Iic,← cdf_eq_real (gaussianReal 0 1) x,gaussianMaximumGumbelTail_real] at hc
  have ht : 1-cdf (gaussianReal 0 1) x = gaussianMaximumGumbelTail x := by linarith
  dsimp only
  rw [(hittingGaussian_cdf_hasDerivAt x).deriv,ht]
  have hp := gaussianPDFReal_pos 0 1 x (by norm_num)
  have hl : x/(x^2+1)*gaussianPDFReal 0 1 x ≤ gaussianMaximumGumbelTail x := by
    simpa only [div_mul_eq_mul_div] using gaussianMaximumGumbel_mills_lower x hx
  refine ⟨(le_div_iff₀ hp).mpr hl,(div_le_iff₀ hp).mpr ?_,?_⟩
  · simpa only [div_eq_mul_inv,one_mul,mul_comm (x⁻¹)] using gaussianMaximumGumbel_mills_upper x hx
  · intro h1
    have h : 1 / (2*x) ≤ x/(x^2+1) := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      nlinarith
    exact ⟨by simpa only [div_eq_mul_inv,one_mul,mul_comm (2*x)⁻¹] using
      mul_le_mul_of_nonneg_right h hp.le,hl⟩

end ProSto.Brownian
