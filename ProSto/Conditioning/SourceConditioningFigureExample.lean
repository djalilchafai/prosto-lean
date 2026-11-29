import ProSto.Conditioning.SourceConditioningFigureBestApproximation
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! The concrete equiprobable point cloud drawn in `claim-775-136` of
`ch-conditionnement.tex`. -/

open MeasureTheory
open scoped ENNReal

namespace ProSto.Conditioning

/-- Horizontal coordinates of the fifteen blue points in the source figure. -/
def sourceConditioningFigureX : Fin 15 → ℝ :=
  ![2, 2, 2, 2, 3, 3, 4, 4, 4, 5, 5, 5, 6, 6, 7]

/-- Vertical coordinates of the fifteen blue points in the source figure. -/
def sourceConditioningFigureY : Fin 15 → ℝ :=
  ![5, 1, 2, 3, 2, 3, 2, 3, 4, 3, 4, 5, 4, 5, 4]

/-- Uniform probability measure on the fifteen plotted outcomes. -/
noncomputable def sourceConditioningFigureLaw : Measure (Fin 15) :=
  (15 : ℝ≥0∞)⁻¹ • Measure.count

noncomputable instance sourceConditioningFigureLaw_probability :
    IsProbabilityMeasure sourceConditioningFigureLaw where
  measure_univ := by
    simp [sourceConditioningFigureLaw, Measure.smul_apply, Measure.count_apply]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

/-- Every point in the drawing has probability `1/15`. -/
theorem sourceConditioningFigureLaw_singleton (i : Fin 15) :
    sourceConditioningFigureLaw {i} = 1 / 15 := by
  rw [sourceConditioningFigureLaw, Measure.smul_apply,
    Measure.count_apply (by measurability)]
  simp [Set.encard_eq_coe_toFinset_card, div_eq_mul_inv, mul_comm]

/-- The horizontal coordinates on the source figure's `y=4` slice are
exactly `4,5,6,7`. -/
theorem sourceConditioningFigure_y4_fiber :
    {i : Fin 15 | sourceConditioningFigureY i = 4} = {8, 10, 12, 14} := by
  ext i
  fin_cases i <;> norm_num [sourceConditioningFigureY]

/-- The `y=4` slice contains four of the fifteen equally likely points. -/
theorem sourceConditioningFigure_y4_probability :
    sourceConditioningFigureLaw
      {i : Fin 15 | sourceConditioningFigureY i = 4} = 4 / 15 := by
  rw [sourceConditioningFigure_y4_fiber, sourceConditioningFigureLaw,
    Measure.smul_apply, Measure.count_apply (by measurability)]
  norm_num [Set.encard_eq_coe_toFinset_card, div_eq_mul_inv, mul_comm]

/-- The conditional mean of the horizontal coordinate on the drawn `y=4`
slice is `(4+5+6+7)/4 = 11/2`. -/
theorem sourceConditioningFigure_y4_conditional_mean :
    (sourceConditioningFigureLaw
      {i : Fin 15 | sourceConditioningFigureY i = 4}).toReal⁻¹ *
      ∫ i in {i : Fin 15 | sourceConditioningFigureY i = 4},
        sourceConditioningFigureX i ∂sourceConditioningFigureLaw = 11 / 2 := by
  have hFiber : MeasurableSet
      {i : Fin 15 | sourceConditioningFigureY i = 4} := by measurability
  have hNumerator :
      ∫ i, (if sourceConditioningFigureY i = 4 then
        sourceConditioningFigureX i else 0) ∂sourceConditioningFigureLaw =
        22 / 15 := by
    rw [sourceConditioningFigureLaw, integral_smul_measure, integral_count]
    norm_num [sourceConditioningFigureX, sourceConditioningFigureY,
      Fin.sum_univ_succ]
  have hSetIntegral :
      ∫ i in {i : Fin 15 | sourceConditioningFigureY i = 4},
        sourceConditioningFigureX i ∂sourceConditioningFigureLaw = 22 / 15 := by
    rw [← integral_indicator hFiber]
    simpa [Set.indicator] using hNumerator
  rw [sourceConditioningFigure_y4_probability]
  rw [hSetIntegral]
  norm_num

end ProSto.Conditioning
