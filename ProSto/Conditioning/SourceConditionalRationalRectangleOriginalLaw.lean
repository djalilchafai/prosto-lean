import ProSto.Conditioning.ConditionalKernelRectangleDisintegration
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Rational rectangles in the disintegration of the joint law of the original
variables, `ch-conditionnement.tex`, lines 1095–1100. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

noncomputable section
namespace ProSto.Conditioning

/-- The Stieltjes kernel on a closed rational half-line agrees everywhere with
the rational RN version obtained by the common exceptional-set repair. -/
theorem source_conditional_kernel_rational_half_line
    {F : Type*} [MeasurableSpace F] (ρ : Measure (F × ℝ)) [IsProbabilityMeasure ρ]
    (z₀ : ℝ) (y : F) (r : ℚ) :
    conditionalProbabilityKernel ρ z₀ y (Iic (r : ℝ)) =
      ENNReal.ofReal (modifiedRationalHalfLineCDF ρ z₀ y r) := by
  change conditionalStieltjesMeasure ρ z₀ y (Iic _) = _
  rw [conditionalStieltjesMeasure_Iic, modifiedConditionalCDF_atRat]

/-- The probability of the original event is the joint rational rectangle
mass. Its real value is the integral of the repaired rational density and
also the integral of the constructed kernel's closed half-line probability. -/
theorem source_original_rational_rectangle_chain
    {Ω F : Type*} [MeasurableSpace Ω] [MeasurableSpace F]
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → F) (Z : Ω → ℝ)
    (hY : Measurable Y) (hZ : Measurable Z) (z₀ : ℝ) :
    let ρ := P.map (fun ω => (Y ω, Z ω))
    letI : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff
      (hY.prodMk hZ).aemeasurable).mpr inferInstance
    let ν := P.map Y
    let f := modifiedRationalHalfLineCDF ρ z₀
    let Q := conditionalProbabilityKernel ρ z₀
    ∀ (B : Set F), MeasurableSet B → ∀ r : ℚ,
      ρ (B ×ˢ Iic (r : ℝ)) = P {ω | Y ω ∈ B ∧ Z ω ≤ (r : ℝ)} ∧
      (ρ (B ×ˢ Iic (r : ℝ))).toReal = ∫ y in B, f y r ∂ν ∧
      (∫ y in B, f y r ∂ν) = ∫ y in B, (Q y (Iic (r : ℝ))).toReal ∂ν := by
  intro ρ ν f Q B hB r
  have hp := hY.prodMk hZ
  let _ : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff
    hp.aemeasurable).mpr inferInstance
  have hm : jointFirstMarginal ρ = ν := by
    change (P.map (fun ω => (Y ω, Z ω))).map Prod.fst = P.map Y
    rw [Measure.map_map measurable_fst hp]
    rfl
  have hf := isMeasurableRatCDF_modifiedRationalHalfLineCDF ρ z₀
  have hmeas : Measurable (fun y => f y r) := hf.measurable.eval
  have hrect := modifiedRationalHalfLineCDF_rn_integral ρ z₀ hB r
  rw [hm] at hrect
  refine ⟨Measure.map_apply hp (hB.prod measurableSet_Iic), ?_, ?_⟩
  · rw [hrect]
    exact (integral_eq_lintegral_of_nonneg_ae (f := fun y => f y r)
      (Eventually.of_forall (fun y => hf.nonneg y r)) hmeas.aestronglyMeasurable).symm
  · apply setIntegral_congr_fun hB
    intro y _
    exact (congrArg ENNReal.toReal (source_conditional_kernel_rational_half_line ρ z₀ y r)
      |>.trans (ENNReal.toReal_ofReal (hf.nonneg y r))).symm

end ProSto.Conditioning
