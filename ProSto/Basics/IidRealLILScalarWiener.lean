import ProSto.Brownian.BrownianSourceScalarExistence
import ProSto.Brownian.WienerSourcePathSpace

/-! An actual scalar continuous-path Brownian probability for randomized
intervals, pushed from the accepted constructed scalar Brownian model.
-/

open MeasureTheory ProbabilityTheory ProSto.Brownian
open scoped NNReal ENNReal Topology

noncomputable section
namespace ProSto.Basics

def iidRealLILScalarModelPath (ω : PreBrownianNormalSample) : C(ℝ≥0, ℝ) :=
  ⟨fun t => brownianSourceScalarModel t ω, brownianSourceScalarModel_modification.continuous ω⟩

theorem iidRealLILScalarModelPath_measurable : Measurable iidRealLILScalarModelPath :=
  ContinuousMap.measurable_iff_eval.mpr brownianSourceScalarModel_measurable

def iidRealLILScalarWienerMeasure : Measure C(ℝ≥0, ℝ) :=
  preBrownianNormalProduct.map iidRealLILScalarModelPath

instance iidRealLILScalarWienerMeasure_probability : IsProbabilityMeasure iidRealLILScalarWienerMeasure :=
  (Measure.isProbabilityMeasure_map_iff iidRealLILScalarModelPath_measurable.aemeasurable).mpr inferInstance

theorem iidRealLILScalarWiener_isBrownian :
    IsBrownianReal (fun t (w : C(ℝ≥0, ℝ)) => w t) iidRealLILScalarWienerMeasure := by
  refine ⟨⟨?_⟩, Filter.Eventually.of_forall fun w => w.continuous⟩
  intro I
  have hm : Measurable (fun w : C(ℝ≥0, ℝ) => I.restrict (fun t => w t)) :=
    Measurable.of_eval fun i => ContinuousMap.measurable_eval (i : ℝ≥0)
  refine ⟨hm.aemeasurable, ?_⟩
  rw [iidRealLILScalarWienerMeasure, Measure.map_map hm iidRealLILScalarModelPath_measurable]
  exact (brownianSourceScalarModel_isBrownian.hasLaw I).map_eq

theorem iidRealLILScalarWiener_zero :
    ∀ᵐ w ∂iidRealLILScalarWienerMeasure, w 0 = 0 :=
  iidRealLILScalarWiener_isBrownian.toIsPreBrownianReal.eval_zero_ae_eq_zero

end ProSto.Basics
