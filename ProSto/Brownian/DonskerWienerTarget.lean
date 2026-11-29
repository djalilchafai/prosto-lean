import ProSto.Brownian.BrownianSourceScalarExistence
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-! The actual standard scalar Brownian trajectory law used as Donsker's
limit, pushed from the accepted constructed Brownian model. -/
open MeasureTheory ProbabilityTheory
open scoped Topology NNReal
noncomputable section
namespace ProSto.Brownian

def donskerBrownianModelPath (ω : PreBrownianNormalSample) : C(ℝ≥0, ℝ) :=
  ⟨fun t => brownianSourceScalarModel t ω, brownianSourceScalarModel_modification.continuous ω⟩

theorem donskerBrownianModelPath_measurable : Measurable donskerBrownianModelPath :=
  ContinuousMap.measurable_iff_eval.mpr brownianSourceScalarModel_measurable

def donskerWienerMeasure : Measure C(ℝ≥0, ℝ) :=
  preBrownianNormalProduct.map donskerBrownianModelPath

instance donskerWienerMeasure_probability : IsProbabilityMeasure donskerWienerMeasure :=
  (Measure.isProbabilityMeasure_map_iff donskerBrownianModelPath_measurable.aemeasurable).mpr inferInstance

theorem donskerWiener_isBrownian :
    IsBrownianReal (fun t (w : C(ℝ≥0, ℝ)) => w t) donskerWienerMeasure := by
  refine ⟨⟨?_⟩, Filter.Eventually.of_forall fun w => w.continuous⟩
  intro I
  have hm : Measurable (fun w : C(ℝ≥0, ℝ) => I.restrict (fun t => w t)) :=
    measurable_pi_iff.mpr (fun i => ContinuousMap.measurable_eval i.val)
  refine ⟨hm.aemeasurable, ?_⟩
  rw [donskerWienerMeasure, Measure.map_map hm donskerBrownianModelPath_measurable]
  exact (brownianSourceScalarModel_isBrownian.hasLaw I).map_eq

end ProSto.Brownian
