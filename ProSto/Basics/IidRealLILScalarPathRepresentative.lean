import ProSto.Basics.IidRealLILScalarWiener
import ProSto.Brownian.WienerSourceTransfer
import ProSto.Brownian.BrownianCompletedScalarStrongMarkov

/-! Actual measurable scalar continuous-path representatives with the
constructed scalar Wiener law. The law is derived from the accepted vector
Wiener transfer, and agrees with the scalar model probability used for exits.
-/

open MeasureTheory ProbabilityTheory ProSto.Brownian
open scoped NNReal ENNReal Topology

noncomputable section
namespace ProSto.Basics

def iidRealLILScalarizePath (w : SourceWienerPath 1) : C(ℝ≥0, ℝ) :=
  ⟨fun t => w t 0, (continuous_apply 0).comp w.continuous⟩

theorem iidRealLILScalarizePath_measurable : Measurable iidRealLILScalarizePath :=
  ContinuousMap.measurable_iff_eval.mpr fun t =>
    (measurable_pi_apply (0 : Fin 1)).comp (sourceWienerEvaluation_measurable 1 t)

theorem iidRealLILScalarWiener_vector_map :
    (sourceWienerMeasure 1).map iidRealLILScalarizePath = iidRealLILScalarWienerMeasure := by
  let B := brownianSourceScalarModel
  let P := preBrownianNormalProduct
  have hB := brownianSourceScalarModel_isBrownian
  have hm := brownianSourceScalarModel_measurable
  obtain ⟨V, hV, he, hLV⟩ := sourceBrownian_continuous_path_hasLaw P
    (brownianNullAugmentedFiltration P (scalarBrownianNaturalFiltration B hm))
    (fun t ω (_ : Fin 1) => B t ω) (scalarBrownian_finOne_completed_filtered hB hm)
  have heq : iidRealLILScalarizePath ∘ V =ᵐ[P] iidRealLILScalarModelPath := by
    filter_upwards [he] with ω hω
    apply ContinuousMap.ext
    intro t
    exact congrFun (hω t) (0 : Fin 1)
  rw [← hLV.map_eq, Measure.map_map iidRealLILScalarizePath_measurable hV,
    Measure.map_congr heq]
  rfl

theorem iidRealLIL_scalar_continuous_path_representative {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ)
    (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t)) :
    ∃ Y : Ω → C(ℝ≥0, ℝ), Measurable Y ∧ (∀ᵐ ω ∂P, ∀ t, Y ω t = B t ω) ∧
      HasLaw Y iidRealLILScalarWienerMeasure P := by
  obtain ⟨V, hV, he, hLV⟩ := sourceBrownian_continuous_path_hasLaw P
    (brownianNullAugmentedFiltration P (scalarBrownianNaturalFiltration B hm))
    (fun t ω (_ : Fin 1) => B t ω) (scalarBrownian_finOne_completed_filtered hB hm)
  refine ⟨iidRealLILScalarizePath ∘ V, iidRealLILScalarizePath_measurable.comp hV, ?_, ?_⟩
  · filter_upwards [he] with ω hω
    intro t
    exact congrFun (hω t) (0 : Fin 1)
  · refine ⟨(iidRealLILScalarizePath_measurable.comp hV).aemeasurable, ?_⟩
    rw [← Measure.map_map iidRealLILScalarizePath_measurable hV, hLV.map_eq,
      iidRealLILScalarWiener_vector_map]

end ProSto.Basics
