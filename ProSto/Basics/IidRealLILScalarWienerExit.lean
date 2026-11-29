import ProSto.Basics.IidRealLILScalarWiener
import ProSto.Basics.IidRealLILContinuousExitMeasurable
import ProSto.Basics.IidRealLILIntervalExitDuration
import ProSto.Basics.IidRealLILCompletionTransport

/-! Actual exit laws and durations under the constructed scalar continuous
Wiener probability. Auxiliary completion is removed using the proved raw
joint measurability, rather than assumed of arbitrary AE representatives.
-/

open MeasureTheory ProbabilityTheory ProSto.Brownian
open scoped NNReal ENNReal Topology

noncomputable section
namespace ProSto.Basics

theorem iidRealLILScalarWiener_exit_hasLaw (a b : ℝ≥0) :
    HasLaw (fun w : C(ℝ≥0, ℝ) => iidRealLILPathExitValue (w, (a, b)))
      (iidRealLILTwoPointLaw a b) iidRealLILScalarWienerMeasure := by
  let Q := iidRealLILScalarWienerMeasure
  let B : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ := fun t w => w t
  have hm (t : ℝ≥0) : Measurable (B t) := ContinuousMap.measurable_eval t
  have hmX : Measurable (fun w : C(ℝ≥0, ℝ) => iidRealLILPathExitValue (w, (a, b))) :=
    iidRealLILPathExitValue_measurable.comp (measurable_id.prodMk measurable_const)
  letI := brownian_completion_isProbability Q
  have hh := iidRealLILIntervalExit_hasLaw (brownian_completion_isBrownian Q iidRealLILScalarWiener_isBrownian)
    (brownian_completion_eval_measurable Q B hm) a b
  refine ⟨hmX.aemeasurable, ?_⟩
  rw [← iidRealLIL_completion_map Q _ hmX]
  exact hh.map_eq

theorem iidRealLILScalarWiener_exit_duration (a b : ℝ≥0) :
    Integrable (fun w : C(ℝ≥0, ℝ) => ((iidRealLILPathExit (w, (a, b))).toNNReal : ℝ))
        iidRealLILScalarWienerMeasure ∧
      (∫ w : C(ℝ≥0, ℝ), ((iidRealLILPathExit (w, (a, b))).toNNReal : ℝ)
        ∂iidRealLILScalarWienerMeasure) = (a : ℝ) * b := by
  let Q := iidRealLILScalarWienerMeasure
  let B : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ := fun t w => w t
  have hm (t : ℝ≥0) : Measurable (B t) := ContinuousMap.measurable_eval t
  have hmT : Measurable (fun w : C(ℝ≥0, ℝ) => ((iidRealLILPathExit (w, (a, b))).toNNReal : ℝ)) :=
    (ENNReal.measurable_toNNReal.comp
      (iidRealLILPathExit_measurable.comp (measurable_id.prodMk measurable_const))).coe_nnreal_real
  letI := brownian_completion_isProbability Q
  have hh := iidRealLILIntervalExit_duration (brownian_completion_isBrownian Q iidRealLILScalarWiener_isBrownian)
    (brownian_completion_eval_measurable Q B hm) a b
  refine ⟨(iidRealLIL_completion_integrable Q _ hmT).mp hh.1, ?_⟩
  rw [← iidRealLIL_completion_integral Q _ hmT]
  exact hh.2

end ProSto.Basics
