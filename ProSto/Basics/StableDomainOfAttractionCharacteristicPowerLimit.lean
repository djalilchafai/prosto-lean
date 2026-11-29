import ProSto.Basics.StableDomainOfAttractionFourierExponentLimit
import ProSto.Basics.StableDomainOfAttractionContinuousFourierIdentity
import ProSto.Basics.StableDomainOfAttractionContinuousCenteringSquare
import ProSto.Basics.StableDomainOfAttractionCharacteristicCentering
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! The actual centered iid characteristic-power limit, derived from
original tails, original-law Fourier integrals and actual centering. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
noncomputable section
namespace ProSto.Basics

theorem stableDomain_characteristic_power_limit (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {α p : ℝ} (h : StableDomainOfAttractionTails μ α p) (a : ℕ → ℝ)
    (ha : StableDomainOfAttractionNormalization μ a) (t : ℝ) :
    Tendsto (fun n : ℕ =>
      (Complex.exp (-((t*stableDomainContinuousCenteringMean μ a n : ℝ) : ℂ)*Complex.I)*
        charFun μ (t/a n))^n) atTop
      (𝓝 (Complex.exp (stableLevyContinuousCharacteristicExponent α p t))) := by
  have hχ := stableDomain_fourier_exponent_limit μ h a ha t
  simp_rw [stableDomain_scaled_continuous_fourier_identity] at hχ
  have hcenter := stableDomain_characteristic_centering_limit
    (fun n => charFun μ (t/a n)) (stableDomainContinuousCenteringMean μ a) t
    (stableLevyContinuousCharacteristicExponent α p t)
    (stableDomainContinuousCenteringMean_tendsto_zero μ a ha.diverges)
    (stableDomainContinuousCenteringMean_square_zero μ h a ha) hχ
  have hh := Complex.tendsto_one_add_pow_exp_of_tendsto hcenter
  simpa only [add_sub_cancel] using hh

end ProSto.Basics
