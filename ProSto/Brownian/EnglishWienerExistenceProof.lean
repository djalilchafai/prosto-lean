import ProSto.Brownian.SourceWienerFullMeasureRestriction
import ProSto.Brownian.EnglishBrownianContinuitySpikeModel

/-! English D32. Construct the measure on the compact-open path space,
then prove uniqueness there. The finite-dimensional specification is
also realized by an everywhere-discontinuous process on the raw product. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace ProSto.Brownian

theorem english_wiener_existence_and_cylinder_uniqueness (d : ℕ) :
    let X := sourceWienerModelPath d
    Measurable X ∧ (∀ ω, Continuous (fun t => brownianSourceVectorModel d t ω)) ∧
    (∀ ω t, X ω t = brownianSourceVectorModel d t ω) ∧
    HasLaw X (sourceWienerMeasure d) (brownianSourceVectorProbability d) ∧
    SourceWienerRectangleSpecification d (sourceWienerMeasure d) ∧
    ∀ μ : Measure (SourceWienerPath d), IsProbabilityMeasure μ →
      SourceWienerRectangleSpecification d μ → μ = sourceWienerMeasure d := by
  exact ⟨sourceWienerModelPath_measurable d, brownianSourceVectorModel_continuous d, fun _ _ => rfl,
    sourceWienerModelPath_hasLaw d, sourceWienerMeasure_specification d,
    fun μ _ => sourceWienerMeasure_unique d μ⟩

theorem english_wiener_cylinders_do_not_force_continuous_raw_paths :
    let P := englishBrownianSpikeLaw
    let V := englishBrownianSpiked
    (∀ I : Finset ℝ≥0, HasLaw (fun ω => I.restrict (fun t => V t ω))
      ((sourceWienerMeasure 1).map (fun w : SourceWienerPath 1 => I.restrict (fun t => w t))) P) ∧
    (∀ ω, ¬ Continuous (fun t => V t ω)) := by
  refine ⟨fun I => ?_, englishBrownianSpiked_not_continuous⟩
  let ev := fun (w : SourceWienerPath 1) => I.restrict (fun t => w t)
  have hm : Measurable ev := Measurable.of_eval (fun i : I => sourceWienerEvaluation_measurable 1 i.val)
  have hl : HasLaw ev ((sourceWienerMeasure 1).map ev) (sourceWienerMeasure 1) :=
    ⟨hm.aemeasurable,rfl⟩
  have hx := hl.fun_comp (sourceWienerModelPath_hasLaw 1)
  have he : (fun ω => ev (sourceWienerModelPath 1 ω)) =ᵐ[englishBrownianSpikeLaw]
      fun ω => I.restrict (fun t => englishBrownianSpiked t ω) := by
    filter_upwards [ae_all_iff.mpr (fun i : I => (englishBrownianSpiked_fixed_time_ae i.val).symm)] with ω hω
    exact funext hω
  exact hx.congr he.symm
end ProSto.Brownian
