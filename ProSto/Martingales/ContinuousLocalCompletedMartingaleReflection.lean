import ProSto.Martingales.ContinuousLocalNullAugmentation

/-! A true martingale on the constructed completed/augmented model reflects
to the original probability and filtration when the actual original process
is adapted. This is a true-martingale transport theorem; it does not pull
back arbitrary auxiliary stopping times or assert a local-martingale converse. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
open ProSto.Brownian
noncomputable section

 theorem continuousLocal_martingale_of_completed_augmentation {Ω : Type*}
    [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (U : ℝ≥0 → Ω → ℝ) (hu : StronglyAdapted F U)
    (haux : Martingale (fun t (ω : NullMeasurableSpace Ω P) => U t ω)
      (continuousLocalCompletedAugmentedFiltration P F) P.completion) :
    Martingale U F P := by
  letI : IsProbabilityMeasure P.completion := brownian_completion_isProbability P
  have hm (t : ℝ≥0) : Measurable (U t) := ((hu t).mono (F.le t)).measurable
  have hi (t : ℝ≥0) : Integrable (U t) P :=
    (ProSto.Basics.iidRealLIL_completion_integrable P (U t) (hm t)).mp (haux.integrable t)
  refine ⟨hu,?_⟩
  intro s t hst
  symm
  apply ae_eq_condExp_of_forall_setIntegral_eq (F.le s) (hi t)
  · intro E _ _
    exact (hi s).integrableOn
  · intro E hE _
    have hEa : MeasurableSet[(continuousLocalCompletedAugmentedFiltration P F) s] E :=
      brownianNullAugmentedFiltration_base_le P.completion (continuousLocalCompletionFiltration P F) s E hE
    have hh := haux.setIntegral_eq hst hEa
    change (∫ ω in E, U s ω ∂P.completion)=(∫ ω in E, U t ω ∂P.completion) at hh
    rw [continuousLocalCompletion_setIntegral P (U s) (hm s) E (F.le s E hE),
      continuousLocalCompletion_setIntegral P (U t) (hm t) E (F.le s E hE)] at hh
    exact hh
  · exact (hu s).aestronglyMeasurable

end
end ProSto.Martingales
