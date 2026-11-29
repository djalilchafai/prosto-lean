import ProSto.Basics.StableLevyBandJumpMeasure

/-! The actual normalized annular marks. Positive rate, probability,
bounded support, and intensity-weighted second moments are derived. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
namespace ProSto.Basics

def stableLevyBandJumpRate (α p ε R : ℝ) : ℝ :=
  (stableLevyBandJumpMeasure α p ε R).real univ

def stableLevyBandJumpLaw (α p ε R : ℝ) : Measure ℝ :=
  (stableLevyBandJumpMeasure α p ε R univ)⁻¹ • stableLevyBandJumpMeasure α p ε R

theorem stableLevyBandJumpLaw_probability (α p ε R : ℝ)
    (hα : 0 < α) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hε : 0 < ε) (hεR : ε < R) :
    IsProbabilityMeasure (stableLevyBandJumpLaw α p ε R) := by
  haveI := stableLevyBandJumpMeasure_finite α p ε R hα hp0 hp1 hε
  have hp := stableLevyBandJumpMeasure_mass_positive α p ε R hα hp0 hp1 hε hεR
  have hn : stableLevyBandJumpMeasure α p ε R univ ≠ 0 := by
    intro hz
    simp only [measureReal_def,hz,ENNReal.toReal_zero] at hp
    exact lt_irrefl 0 hp
  constructor
  rw [stableLevyBandJumpLaw,Measure.smul_apply,smul_eq_mul]
  exact ENNReal.inv_mul_cancel hn (measure_ne_top _ _)

theorem stableLevyBandJumpLaw_bound (α p ε R : ℝ) :
    ∀ᵐ x : ℝ ∂stableLevyBandJumpLaw α p ε R, |x| ≤ R :=
  Measure.ae_smul_measure ((stableLevyBandJumpMeasure_support α p ε R).mono (fun _ hx => hx.2)) _

theorem stableLevyBandJumpLaw_second_intensity (α p ε R : ℝ)
    (hα : 0 < α) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hε : 0 < ε) (hεR : ε < R) :
    stableLevyBandJumpRate α p ε R*(∫ x : ℝ,x^2 ∂stableLevyBandJumpLaw α p ε R) =
      ∫ x : ℝ,x^2 ∂stableLevyBandJumpMeasure α p ε R := by
  have hp : 0 < stableLevyBandJumpRate α p ε R :=
    stableLevyBandJumpMeasure_mass_positive α p ε R hα hp0 hp1 hε hεR
  rw [stableLevyBandJumpLaw,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul]
  change stableLevyBandJumpRate α p ε R*((stableLevyBandJumpRate α p ε R)⁻¹*_) = _
  rw [← mul_assoc,mul_inv_cancel₀ hp.ne',MulOneClass.one_mul]

end ProSto.Basics
