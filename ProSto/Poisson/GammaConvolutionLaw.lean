import ProSto.Poisson.GammaConvolution
import Mathlib.Probability.HasLaw

/-!
# Convolution of Gamma and exponential laws

Source: `ch-poisson.tex`, proof of `mix-gam-negbin`, lines 1376–1378. This
module turns the pointwise density convolution into a convolution identity
for measures, then into a law-of-sums lemma for independent variables.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ProSto.Poisson

/-- Convolving the Gamma density of integer shape `n+1` with an exponential
density of the same rate gives the Gamma density of shape `n+2`. -/
theorem gammaMeasure_conv_expMeasure
    (n : ℕ) (rate : ℝ) (hrate : 0 < rate) :
    (ProbabilityTheory.gammaMeasure ((n : ℝ) + 1) rate).conv
        (ProbabilityTheory.expMeasure rate) =
      ProbabilityTheory.gammaMeasure ((n : ℝ) + 2) rate := by
  rw [ProbabilityTheory.expMeasure]
  rw [ProbabilityTheory.gammaMeasure, ProbabilityTheory.gammaMeasure,
    ProbabilityTheory.gammaMeasure]
  change (volume.withDensity
      (ENNReal.ofReal ∘ ProbabilityTheory.gammaPDFReal ((n : ℝ) + 1) rate)).conv
      (volume.withDensity
      (ENNReal.ofReal ∘ ProbabilityTheory.gammaPDFReal 1 rate)) =
    volume.withDensity
      (ENNReal.ofReal ∘ ProbabilityTheory.gammaPDFReal ((n : ℝ) + 2) rate)
  rw [MeasureTheory.conv_withDensity_eq_lconvolution
    (ENNReal.measurable_ofReal.comp (ProbabilityTheory.measurable_gammaPDFReal _ _))
    (ENNReal.measurable_ofReal.comp (ProbabilityTheory.measurable_gammaPDFReal _ _))]
  congr 1
  funext x
  change MeasureTheory.lconvolution
      (ProbabilityTheory.gammaPDF ((n : ℝ) + 1) rate)
      (ProbabilityTheory.exponentialPDF rate) volume x = _
  exact lconvolution_gammaPDF_expPDF n rate x hrate

/-- Independent variables with integer-shape Gamma and exponential laws have
a sum with the next Gamma law. -/
theorem hasLaw_add_gamma_exp_of_independent
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X Y : Ω → ℝ) (n : ℕ) (rate : ℝ) (hrate : 0 < rate)
    (hX : HasLaw X (ProbabilityTheory.gammaMeasure ((n : ℝ) + 1) rate) μ)
    (hY : HasLaw Y (ProbabilityTheory.expMeasure rate) μ)
    (hXY : IndepFun X Y μ) :
    HasLaw (X + Y) (ProbabilityTheory.gammaMeasure ((n : ℝ) + 2) rate) μ := by
  refine ⟨hX.aemeasurable.add hY.aemeasurable, ?_⟩
  rw [ProbabilityTheory.IndepFun.map_add_eq_map_conv_map₀ hX.aemeasurable hY.aemeasurable hXY,
    hX.map_eq, hY.map_eq]
  exact gammaMeasure_conv_expMeasure n rate hrate

end ProSto.Poisson
