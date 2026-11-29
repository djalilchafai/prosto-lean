import ProSto.Conditioning.SourceConditioningFigureExample
import ProSto.Conditioning.DiscreteObservationConditionalExpectationBridge
import ProSto.Conditioning.SourceDiscreteObservationConditionalExpectationFormula
import ProSto.Conditioning.DiscreteConditionalProbabilityRatioSource

/-! Exact mathematical reading of the caption in
`ch-conditionnement.tex:claim-775-136`. The generic discrete bridge supplies
the conditional law and its mean on every positive observation fiber; the
preceding file computes the displayed `Y=4` slice in the pictured model. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ProSto.Conditioning

/-- Each atom of the conditional law drawn in the figure is the joint atom
probability divided by the positive mass of the observed fiber. -/
theorem sourceConditioningFigure_conditional_atom_ratio (x y : ℝ)
    (hy : 0 < sourceConditioningFigureLaw
      {i | sourceConditioningFigureY i = y}) :
    sourceConditioningFigureLaw[{i | sourceConditioningFigureX i = x} |
      {i | sourceConditioningFigureY i = y}] =
      sourceConditioningFigureLaw
        {i | sourceConditioningFigureX i = x ∧
          sourceConditioningFigureY i = y} /
      sourceConditioningFigureLaw {i | sourceConditioningFigureY i = y} := by
  have hX : Measurable sourceConditioningFigureX := by fun_prop
  have hY : Measurable sourceConditioningFigureY := by fun_prop
  exact (discrete_conditional_probability_ratio_source
    sourceConditioningFigureLaw sourceConditioningFigureX
    sourceConditioningFigureY hX hY x y hy).2.2

/-- In the plotted model, the conditional law on the highlighted slice is a
probability measure and has the slice mean computed from the four abscissas. -/
theorem sourceConditioningFigure_y4_conditional_law_probability_mean :
    IsProbabilityMeasure
      ((sourceConditioningFigureLaw[|
        {i | sourceConditioningFigureY i = 4}]).map sourceConditioningFigureX) ∧
    Integrable (fun x : ℝ => x)
      ((sourceConditioningFigureLaw[|
        {i | sourceConditioningFigureY i = 4}]).map sourceConditioningFigureX) ∧
    ∫ x, x ∂((sourceConditioningFigureLaw[|
      {i | sourceConditioningFigureY i = 4}]).map sourceConditioningFigureX) = 11 / 2 := by
  have hY : Measurable sourceConditioningFigureY := by fun_prop
  have hX : Measurable sourceConditioningFigureX := by fun_prop
  have hPositive : 0 < sourceConditioningFigureLaw
      {i | sourceConditioningFigureY i = 4} := by
    rw [sourceConditioningFigure_y4_probability]
    norm_num
  have hInt : Integrable sourceConditioningFigureX sourceConditioningFigureLaw := by
    classical
    have hCount : Integrable sourceConditioningFigureX Measure.count := by
      rw [integrable_count_iff]
      exact Summable.of_finite
    exact hCount.smul_measure (by simp)
  have hprob := sourceDiscreteObservation_conditional_law_probability
    sourceConditioningFigureLaw sourceConditioningFigureY sourceConditioningFigureX
    hY hX 4 hPositive
  have hmean := sourceDiscreteObservation_conditional_law_mean_integrable
    sourceConditioningFigureLaw sourceConditioningFigureY sourceConditioningFigureX
    hY hX 4 hPositive hInt
  refine ⟨hprob, hmean.1, ?_⟩
  rw [hmean.2]
  simpa using sourceConditioningFigure_y4_conditional_mean

/-- One conditional-mean function serves all the caption's roles in the
finite model: it is sigma(Y)-measurable, integrable, passes every sigma(Y)
event test, and takes the displayed conditional-law mean on the highlighted
positive-mass fiber. -/
theorem sourceConditioningFigure_caption_conditional_mean :
    ∃ h : ℝ → ℝ,
      Measurable[MeasurableSpace.comap sourceConditioningFigureY
        (borel ℝ)] (fun i => h (sourceConditioningFigureY i)) ∧
      Integrable (fun i => h (sourceConditioningFigureY i))
        sourceConditioningFigureLaw ∧
      (∀ B : Set (Fin 15),
        MeasurableSet[MeasurableSpace.comap sourceConditioningFigureY
          (borel ℝ)] B →
        ∫ i in B, h (sourceConditioningFigureY i)
          ∂sourceConditioningFigureLaw =
        ∫ i in B, sourceConditioningFigureX i
          ∂sourceConditioningFigureLaw) ∧
      (fun i => h (sourceConditioningFigureY i)) =ᵐ[sourceConditioningFigureLaw]
        sourceConditioningFigureLaw[sourceConditioningFigureX |
          MeasurableSpace.comap sourceConditioningFigureY (borel ℝ)] ∧
      (∀ y, 0 < sourceConditioningFigureLaw
          {i | sourceConditioningFigureY i = y} →
        h y = ∫ x, x ∂((sourceConditioningFigureLaw[|
          {i | sourceConditioningFigureY i = y}]).map sourceConditioningFigureX)) ∧
      h 4 = 11 / 2 := by
  classical
  have hY : Measurable sourceConditioningFigureY := by fun_prop
  have hX : Measurable sourceConditioningFigureX := by fun_prop
  have hCount : (Set.range sourceConditioningFigureY).Countable :=
    (Set.finite_range sourceConditioningFigureY).countable
  have hXInt : Integrable sourceConditioningFigureX sourceConditioningFigureLaw := by
    have hCountInt : Integrable sourceConditioningFigureX Measure.count := by
      rw [integrable_count_iff]
      exact Summable.of_finite
    exact hCountInt.smul_measure (by simp)
  obtain ⟨h, hMeas, hInt, hTest, _, hMean, _⟩ :=
    source_discreteObservation_conditionalExpectation_formula
      sourceConditioningFigureLaw sourceConditioningFigureY hY hCount
      sourceConditioningFigureX hXInt
  have hPositive : 0 < sourceConditioningFigureLaw
      {i | sourceConditioningFigureY i = 4} := by
    rw [sourceConditioningFigure_y4_probability]
    norm_num
  have hFiberMean : ∀ y, 0 < sourceConditioningFigureLaw
      {i | sourceConditioningFigureY i = y} →
      h y = ∫ x, x ∂((sourceConditioningFigureLaw[|
        {i | sourceConditioningFigureY i = y}]).map sourceConditioningFigureX) := by
    intro y hy
    have hConditionalLaw := sourceDiscreteObservation_conditional_law_mean_integrable
      sourceConditioningFigureLaw sourceConditioningFigureY sourceConditioningFigureX
      hY hX y hy hXInt
    rw [hMean y hy]
    calc
      (∫ i in {i | sourceConditioningFigureY i = y},
          sourceConditioningFigureX i ∂sourceConditioningFigureLaw) /
          sourceConditioningFigureLaw.real
            {i | sourceConditioningFigureY i = y} =
          ((sourceConditioningFigureLaw
            {i | sourceConditioningFigureY i = y})⁻¹).toReal *
            ∫ i in {i | sourceConditioningFigureY i = y},
              sourceConditioningFigureX i ∂sourceConditioningFigureLaw := by
        rw [div_eq_mul_inv, measureReal_def, ENNReal.toReal_inv]
        ring
      _ = ∫ x, x ∂((sourceConditioningFigureLaw[|
          {i | sourceConditioningFigureY i = y}]).map sourceConditioningFigureX) :=
        hConditionalLaw.2.symm
  have hCE : (fun i => h (sourceConditioningFigureY i)) =ᵐ[sourceConditioningFigureLaw]
      sourceConditioningFigureLaw[sourceConditioningFigureX |
        MeasurableSpace.comap sourceConditioningFigureY (borel ℝ)] := by
    apply ae_eq_condExp_of_forall_setIntegral_eq hY.comap_le hXInt
    · intro s hs _
      exact hInt.integrableOn.mono_set (Set.subset_univ _)
    · intro s hs _
      exact hTest s hs
    · exact hMeas.aestronglyMeasurable
  refine ⟨h, hMeas, hInt, hTest, hCE, hFiberMean, ?_⟩
  calc
    h 4 = ∫ x, x ∂((sourceConditioningFigureLaw[|
        {i | sourceConditioningFigureY i = 4}]).map sourceConditioningFigureX) :=
      hFiberMean 4 hPositive
    _ = 11 / 2 := (sourceConditioningFigure_y4_conditional_law_probability_mean).2.2

end ProSto.Conditioning
