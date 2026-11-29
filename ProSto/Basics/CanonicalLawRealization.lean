import Mathlib.Probability.HasLaw
import Mathlib.Probability.Independence.InfinitePi

/-! ch-rappels.tex:48–69: canonical realization, independent coupling, and
extension of an existing original space. The separate uniform/bit simulation
problem70–75 is not asserted here. -/
open MeasureTheory ProbabilityTheory
noncomputable section
namespace ProSto.Basics

theorem rappels_canonical_law {E : Type*} [MeasurableSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ] : HasLaw (id : E → E) μ μ := by
  exact ⟨measurable_id.aemeasurable,Measure.map_id⟩

theorem rappels_canonical_product_coupling {E F : Type*}
    [MeasurableSpace E] [MeasurableSpace F]
    (μ : Measure E) (ν : Measure F) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (μ.prod ν) ∧
      HasLaw (Prod.fst : E × F → E) μ (μ.prod ν) ∧
      HasLaw (Prod.snd : E × F → F) ν (μ.prod ν) ∧
      IndepFun (Prod.fst : E × F → E) Prod.snd (μ.prod ν) := by
  exact ⟨inferInstance,measurePreserving_fst.hasLaw,measurePreserving_snd.hasLaw,
    indepFun_prod measurable_id measurable_id⟩

theorem rappels_extend_original_space {Ω E F : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace F]
    (P : Measure Ω) (ν : Measure F) [IsProbabilityMeasure P] [IsProbabilityMeasure ν]
    (X : Ω → E) (hm : Measurable X) :
    HasLaw (fun z : Ω × F => X z.1) (P.map X) (P.prod ν) ∧
      HasLaw (Prod.snd : Ω × F → F) ν (P.prod ν) ∧
      IndepFun (fun z : Ω × F => X z.1) Prod.snd (P.prod ν) := by
  refine ⟨⟨(hm.comp measurable_fst).aemeasurable,?_⟩,
    measurePreserving_snd.hasLaw,indepFun_prod hm measurable_id⟩
  rw [← Function.comp_def,← Measure.map_map hm measurable_fst,measurePreserving_fst.map_eq]

theorem rappels_canonical_independent_family {ι : Type*} (E : ι → Type*)
    [∀ i, MeasurableSpace (E i)] (μ : (i : ι) → Measure (E i))
    [∀ i, IsProbabilityMeasure (μ i)] :
    IsProbabilityMeasure (Measure.infinitePi μ) ∧
      (∀ i, HasLaw (fun ω : (i : ι) → E i => ω i) (μ i) (Measure.infinitePi μ)) ∧
      iIndepFun (fun i (ω : (j : ι) → E j) => ω i) (Measure.infinitePi μ) := by
  exact ⟨inferInstance,fun i => (measurePreserving_eval_infinitePi μ i).hasLaw,
    iIndepFun_infinitePi (X:= fun i (x : E i) => x) (fun _ => measurable_id)⟩

end ProSto.Basics
