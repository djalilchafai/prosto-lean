import ProSto.Conditioning.ConditionalKernelRectangleDisintegration

/-! The final π–λ step constructing the real probability kernel from the
Stieltjes fibers of the conditional CDF, `ch-conditionnement.tex`, 1086–1093. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Conditioning

/-- The Borel sets for which a probability-measure family's evaluations are
measurable form a Dynkin system, even before measurability of the family is known. -/
def sourceEvaluationDynkin {F T : Type*} [MeasurableSpace F] [MeasurableSpace T]
    (μ : F → Measure T) [∀ y, IsProbabilityMeasure (μ y)] : MeasurableSpace.DynkinSystem T where
  Has C := MeasurableSet C ∧ Measurable (fun y => μ y C)
  has_empty := ⟨MeasurableSet.empty, by simp⟩
  has_compl := by
    intro C hC
    refine ⟨hC.1.compl,?_⟩
    simp only [measure_compl hC.1 (measure_ne_top _ _), measure_univ]
    exact measurable_const.sub hC.2
  has_iUnion_nat := by
    intro C hdis hC
    have hsets (n : ℕ) : MeasurableSet (C n) := (hC n).1
    refine ⟨MeasurableSet.iUnion hsets,?_⟩
    simpa only [measure_iUnion hdis hsets] using Measurable.tsum (fun n => (hC n).2)

/-- For a family of probability measures on the line, the half-line tests
suffice for all Borel tests by Dynkin's π–λ theorem. -/
theorem source_borel_evaluations_of_half_lines {F : Type*} [MeasurableSpace F]
    (μ : F → Measure ℝ) [∀ y, IsProbabilityMeasure (μ y)]
    (hcut : ∀ t : ℝ, Measurable (fun y => μ y (Iic t))) :
    ∀ C : Set ℝ, MeasurableSet C → (sourceEvaluationDynkin μ).Has C := by
  let d := sourceEvaluationDynkin μ
  intro C hC
  induction C, hC using MeasurableSpace.induction_on_inter
      conditionalStieltjesIicGenerator_generatesBorel conditionalStieltjesIicGenerator_isPiSystem with
  | empty => exact d.has_empty
  | basic C hC =>
    obtain ⟨t,rfl⟩ := hC
    exact ⟨measurableSet_Iic,hcut t⟩
  | compl C _ ih => exact d.has_compl ih
  | iUnion C hd _ ih => exact d.has_iUnion_nat hd ih

/-- For the original variables, the section at each fixed real t is measurable
by its countable rational infimum. Its half-line formula feeds the Dynkin
argument, producing precisely the source's probability kernel. -/
theorem source_original_conditional_kernel_pi_lambda
    {Ω F : Type*} [MeasurableSpace Ω] [MeasurableSpace F]
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → F) (Z : Ω → ℝ)
    (hY : Measurable Y) (hZ : Measurable Z) (z₀ : ℝ) :
    let ρ := P.map (fun ω => (Y ω, Z ω))
    letI : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff
      (hY.prodMk hZ).aemeasurable).mpr inferInstance
    let G := modifiedConditionalDistributionFunction ρ z₀
    let μ := conditionalStieltjesMeasure ρ z₀
    letI (y : F) : IsProbabilityMeasure (μ y) := conditionalStieltjesMeasure_isProbabilityMeasure ρ z₀ y
    let Q := conditionalProbabilityKernel ρ z₀
    (∀ t : ℝ, Measurable (fun y => G y t)) ∧
    (∀ t : ℝ, (sourceEvaluationDynkin μ).Has (Iic t)) ∧
    (∀ C : Set ℝ, (sourceEvaluationDynkin μ).Has C ↔ MeasurableSet C) ∧
    (∀ C : Set ℝ, MeasurableSet C → Measurable (fun y => μ y C)) ∧
    Measurable μ ∧ IsMarkovKernel Q ∧ (∀ y, Q y = μ y) := by
  intro ρ G μ Q
  let _ : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff (hY.prodMk hZ).aemeasurable).mpr inferInstance
  let _ (y : F) : IsProbabilityMeasure (μ y) := conditionalStieltjesMeasure_isProbabilityMeasure ρ z₀ y
  have hG (t : ℝ) : Measurable (fun y => G y t) := by
    have heq : (fun y => G y t) = fun y =>
        ⨅ q : {q : ℚ // t < (q : ℝ)}, modifiedRationalHalfLineCDF ρ z₀ y q.1 :=
      funext (fun y => modifiedConditionalDistributionFunction_eq_iInf ρ z₀ y t)
    rw [heq]
    exact Measurable.iInf (fun _ => (measurable_modifiedRationalHalfLineCDF ρ z₀).eval)
  have hcut (t : ℝ) : Measurable (fun y => μ y (Iic t)) := by
    have heq : (fun y => μ y (Iic t)) = fun y => ENNReal.ofReal (G y t) :=
      funext (fun y => conditionalStieltjesMeasure_Iic ρ z₀ y t)
    rw [heq]
    exact (hG t).ennreal_ofReal
  have hfull := source_borel_evaluations_of_half_lines μ hcut
  have hall (C : Set ℝ) (hC : MeasurableSet C) : Measurable (fun y => μ y C) :=
    (hfull C hC).2
  exact ⟨hG,fun t => ⟨measurableSet_Iic,hcut t⟩,fun C => ⟨And.left,hfull C⟩,hall,
    Measure.measurable_of_measurable_coe μ hall,conditionalProbabilityKernel_isMarkovKernel ρ z₀,
    fun _ => rfl⟩

end ProSto.Conditioning
