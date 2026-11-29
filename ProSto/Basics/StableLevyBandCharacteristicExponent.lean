import ProSto.Basics.StableLevyBandJumpLaw
import ProSto.Basics.StableDomainOfAttractionContinuousFourierIdentity

/-! The actual bounded-band compound exponent equals the integral of the
canonical compensated Fourier kernel over the actual Levy annulus. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
namespace ProSto.Basics

def stableLevyBandCharacteristicExponent (α p ε R θ : ℝ) : ℂ :=
  ∫ x,stableLevyContinuousCharacteristicKernel θ x ∂stableLevyBandJumpMeasure α p ε R

theorem stableLevyBandCharacteristicExponent_normalized_integral (α p ε R θ : ℝ)
    (hα : 0 < α) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hε : 0 < ε) (hεR : ε < R) :
    ((stableLevyBandJumpRate α p ε R : ℝ) : ℂ)*
      (∫ x,stableLevyContinuousCharacteristicKernel θ x ∂stableLevyBandJumpLaw α p ε R) =
      stableLevyBandCharacteristicExponent α p ε R θ := by
  have hr : stableLevyBandJumpRate α p ε R ≠ 0 :=
    (stableLevyBandJumpMeasure_mass_positive α p ε R hα hp0 hp1 hε hεR).ne'
  rw [stableLevyBandJumpLaw,integral_smul_measure,ENNReal.toReal_inv,Complex.real_smul]
  change ((stableLevyBandJumpRate α p ε R : ℝ) : ℂ)*
    (((stableLevyBandJumpRate α p ε R)⁻¹ : ℝ)*
      (∫ x,stableLevyContinuousCharacteristicKernel θ x ∂stableLevyBandJumpMeasure α p ε R)) = _
  rw [Complex.ofReal_inv,← mul_assoc,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hr),MulOneClass.one_mul]
  rfl

theorem stableLevyBandCharacteristicExponent_compensated (α p ε R θ : ℝ)
    (hα : 0 < α) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hε : 0 < ε) (hεR : ε < R) (hR : R ≤ 1/2) :
    ((stableLevyBandJumpRate α p ε R : ℝ) : ℂ)*
      (charFun (stableLevyBandJumpLaw α p ε R) θ-1-
        (((θ*(∫ x : ℝ,x ∂stableLevyBandJumpLaw α p ε R) : ℝ) : ℂ)*Complex.I)) =
      stableLevyBandCharacteristicExponent α p ε R θ := by
  haveI := stableLevyBandJumpLaw_probability α p ε R hα hp0 hp1 hε hεR
  have hc : (∫ x,stableLevyContinuousTruncation x ∂stableLevyBandJumpLaw α p ε R) =
      ∫ x : ℝ,x ∂stableLevyBandJumpLaw α p ε R := by
    apply integral_congr_ae
    exact (stableLevyBandJumpLaw_bound α p ε R).mono (fun x hx => stableLevyContinuousTruncation_small x (hx.trans hR))
  have hh := stableLevyBandCharacteristicExponent_normalized_integral α p ε R θ hα hp0 hp1 hε hεR
  rw [stableDomain_continuous_fourier_identity,integral_complex_ofReal,hc] at hh
  convert hh using 1 <;> push_cast <;> ring

end ProSto.Basics
