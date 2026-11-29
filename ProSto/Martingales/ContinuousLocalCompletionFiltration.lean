import ProSto.Martingales.ContinuousLocalSourceDefinitions
import ProSto.Basics.IidRealLILCompletionTransport

/-! Generic transport of the original martingale/localization interfaces to
an auxiliary completed ambient probability space. The filtration initially
retains exactly its original sigma fields. No raw filtration equality under
arbitrary AE process modifications, or usualness premise, is asserted. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
noncomputable section
variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- The original filtration viewed inside the completed ambient space;
no sigma-field augmentation has yet occurred. -/
def continuousLocalCompletionFiltration (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (NullMeasurableSpace Ω P)) where
  seq t := F t
  mono' := fun _ _ hst => F.mono hst
  le' t A hA := (F.le t A hA).nullMeasurableSet

lemma continuousLocalCompletion_setIntegral (P : Measure Ω) (f : Ω → ℝ)
    (hf : Measurable f) (E : Set Ω) (hE : MeasurableSet E) :
    (∫ ω in E, f ω ∂P.completion) = ∫ ω in E, f ω ∂P := by
  erw [← integral_indicator hE.nullMeasurableSet,← integral_indicator hE]
  exact ProSto.Basics.iidRealLIL_completion_integral P (E.indicator f) (hf.indicator hE)

/-- A genuine original martingale remains a genuine martingale when the
ambient measure is completed, while retaining the original filtration. -/
theorem continuousLocalCompletion_martingale (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : ℝ≥0 → Ω → ℝ) (hM : Martingale M F P) :
    Martingale (fun t (ω : NullMeasurableSpace Ω P) => M t ω)
      (continuousLocalCompletionFiltration P F) P.completion := by
  letI : IsProbabilityMeasure P.completion := ProSto.Brownian.brownian_completion_isProbability P
  have hm (t : ℝ≥0) : Measurable (M t) := (hM.stronglyMeasurable t).measurable.mono (F.le t) le_rfl
  have hi (t : ℝ≥0) : Integrable (M t) P.completion :=
    (ProSto.Basics.iidRealLIL_completion_integrable P (M t) (hm t)).mpr (hM.integrable t)
  refine ⟨hM.stronglyAdapted,?_⟩
  intro s t hst
  symm
  apply ae_eq_condExp_of_forall_setIntegral_eq ((continuousLocalCompletionFiltration P F).le s)
    (hi t)
  · intro E _ _
    exact (hi s).integrableOn
  · intro E hE _
    change MeasurableSet[F s] E at hE
    erw [continuousLocalCompletion_setIntegral P (M s) (hm s) E (F.le s E hE),
      continuousLocalCompletion_setIntegral P (M t) (hm t) E (F.le s E hE)]
    exact hM.setIntegral_eq hst hE
  · exact (hM.stronglyMeasurable s).aestronglyMeasurable

end
end ProSto.Martingales
