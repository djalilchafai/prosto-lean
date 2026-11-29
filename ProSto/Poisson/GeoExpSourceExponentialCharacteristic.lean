import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Probability.Distributions.Exponential
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-! The exponential characteristic function in the Fourier proof allowed by
`ch-poisson.tex:geoexp` (i), derived from its actual density. -/
open MeasureTheory ProbabilityTheory Set Complex
noncomputable section
namespace ProSto.Poisson

theorem source_expMeasure_charFun (rate : ℝ) (hrate : 0 < rate) (ξ : ℝ) :
    charFun (expMeasure rate) ξ = (rate : ℂ) / ((rate : ℂ) - ξ * I) := by
  rw [charFun_apply_real, expMeasure, gammaMeasure]
  have hm : Measurable (gammaPDF 1 rate) := by
    change Measurable (fun x => ENNReal.ofReal (gammaPDFReal 1 rate x))
    exact ENNReal.measurable_ofReal.comp (measurable_gammaPDFReal 1 rate)
  rw [integral_withDensity_eq_integral_toReal_smul hm
    (Filter.Eventually.of_forall fun x => by simp [gammaPDF])]
  have hpdf (x : ℝ) : (gammaPDF 1 rate x).toReal =
      if 0 ≤ x then rate * Real.exp (-(rate * x)) else 0 := by
    by_cases hx : 0 ≤ x
    · rw [gammaPDF_of_nonneg hx, ENNReal.toReal_ofReal (by positivity)]
      simp [hx, Real.Gamma_one]
    · rw [gammaPDF_of_neg (lt_of_not_ge hx)]
      simp [hx]
  let a : ℂ := -(rate : ℂ) + ξ * I
  have ha : a.re < 0 := by simp [a]; linarith
  have he : (fun x : ℝ => (gammaPDF 1 rate x).toReal • Complex.exp ((ξ : ℂ) * x * I)) =
      (Ici 0).indicator (fun x : ℝ => (rate : ℂ) * Complex.exp (a * x)) := by
    funext x
    rw [hpdf]
    by_cases hx : 0 ≤ x
    · have hxmem : x ∈ Ici (0 : ℝ) := hx
      rw [ite_eq_left hx, Set.indicator_of_mem hxmem]
      simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_exp]
      rw [mul_assoc, ← Complex.exp_add]
      congr 2
      dsimp [a]
      push_cast
      ring
    · simp [hx]
  rw [he, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
    integral_const_mul, integral_exp_mul_complex_Ioi ha 0]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  dsimp only [a]
  have hn : (rate : ℂ) - ξ * I ≠ 0 := by
    intro h
    have hh := congrArg Complex.re h
    simp at hh
    linarith
  have ha0 : -(rate : ℂ) + ξ * I ≠ 0 := by
    intro h
    have hh := congrArg Complex.re h
    simp at hh
    linarith
  field_simp [ha0, hn]
  ring

end ProSto.Poisson
