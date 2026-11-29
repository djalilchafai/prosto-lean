import ProSto.Basics.IidRealLILCompletionTransport
import ProSto.Brownian.BrownianFiniteStoppedPathSymmetry

/-! Independence transport and the literal stopping sigma algebra at an AE
finite stop. The latter is handled by countable finite-stop intersections;
no raw equality with a terminal sigma algebra is asserted at infinite times.
-/

open MeasureTheory ProbabilityTheory Set Filter ProSto.Brownian ProSto.Poisson
open scoped NNReal ENNReal

noncomputable section
namespace ProSto.Basics

theorem iidRealLIL_indepFun_pullback {Ω A U V : Type*}
    [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace U] [MeasurableSpace V]
    (P : Measure Ω) (Q : Measure A) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (f : Ω → A) (hf : MeasurePreserving f P Q)
    (X : A → U) (Y : A → V) (hX : Measurable X) (hY : Measurable Y)
    (hi : IndepFun X Y Q) : IndepFun (X ∘ f) (Y ∘ f) P := by
  apply (indepFun_iff_map_prod_eq_prod_map_map
    (hX.comp hf.measurable).aemeasurable (hY.comp hf.measurable).aemeasurable).mpr
  change P.map ((fun a => (X a, Y a)) ∘ f) = (P.map (X ∘ f)).prod (P.map (Y ∘ f))
  rw [← Measure.map_map (hX.prodMk hY) hf.measurable,
    ← Measure.map_map hX hf.measurable, ← Measure.map_map hY hf.measurable, hf.map_eq]
  exact hi.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable

theorem iidRealLIL_indepFun_completion {Ω U V : Type*}
    [MeasurableSpace Ω] [MeasurableSpace U] [MeasurableSpace V]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → U) (Y : Ω → V) (hX : Measurable X) (hY : Measurable Y)
    (hi : IndepFun X Y P) :
    @IndepFun (NullMeasurableSpace Ω P) U V inferInstance inferInstance inferInstance X Y P.completion := by
  letI := brownian_completion_isProbability P
  have hXc : @Measurable (NullMeasurableSpace Ω P) U inferInstance inferInstance X :=
    fun A hA => (hX hA).nullMeasurableSet
  have hYc : @Measurable (NullMeasurableSpace Ω P) V inferInstance inferInstance Y :=
    fun A hA => (hY hA).nullMeasurableSet
  apply (indepFun_iff_map_prod_eq_prod_map_map hXc.aemeasurable hYc.aemeasurable).mpr
  rw [iidRealLIL_completion_map P _ (hX.prodMk hY), iidRealLIL_completion_map P X hX,
    iidRealLIL_completion_map P Y hY]
  exact hi.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable

theorem iidRealLIL_indep_stoppingSigma_of_terminal {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (m₁ m₂ : MeasurableSpace Ω)
    (hi : Indep m₁ m₂ P) (hF : ∀ t, F t ≤ m₂)
    (T : Ω → ℝ≥0∞) (hT : IsStoppingTime F T) (hf : ∀ᵐ ω ∂P, T ω < ∞) :
    Indep m₁ (@sourcePoissonStoppingSigma Ω mΩ F T hT) P := by
  apply (Indep_iff _ _ P).mpr
  intro A E hA hE
  have he : E ∩ {ω | T ω < ∞} =ᵐ[P] E := by
    filter_upwards [hf] with ω hω
    simp only [mem_inter_iff, mem_setOf_eq, hω, and_true]
  have hE' : MeasurableSet[m₂] (E ∩ {ω | T ω < ∞}) := by
    rw [sourcePoisson_finite_stop_union, inter_iUnion]
    exact MeasurableSet.iUnion fun n => hF n _ (hE.2 n)
  have hAE : A ∩ (E ∩ {ω | T ω < ∞}) =ᵐ[P] A ∩ E := by
    filter_upwards [he] with ω hω
    simp only [mem_inter_iff, hω]
  rw [← measure_congr hAE, (Indep_iff _ _ P).mp hi A _ hA hE', measure_congr he]

end ProSto.Basics
