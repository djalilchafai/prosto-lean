import ProSto.Basics.IidRealLILArrayPastMeasurable
import ProSto.Basics.IidRealLILSequentialIndependence
import Mathlib.Probability.IdentDistrib

/-! Mutual independence and identical actual joint spatial/clock laws for
the recursively constructed Brownian embedding steps. All independence and
past measurability are supplied by the proved construction stages.
-/

open MeasureTheory ProbabilityTheory ProSto.Brownian
open scoped NNReal ENNReal

noncomputable section
namespace ProSto.Basics

theorem iidRealLIL_array_steps_iid {Ω : Type*} [MeasurableSpace Ω]
    (Q : Measure Ω) (G : Measure (ℝ≥0 × ℝ≥0)) [IsProbabilityMeasure Q] [IsProbabilityMeasure G]
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B Q) (hm : ∀ t, Measurable (B t)) :
    iIndepFun (iidRealLILArrayStep Q G B) (iidRealLILAuxiliaryProduct Q G).completion ∧
      (∀ n, HasLaw (iidRealLILArrayStep Q G B n) (iidRealLILStepLaw G)
        (iidRealLILAuxiliaryProduct Q G).completion) ∧
      (∀ n, IdentDistrib (iidRealLILArrayStep Q G B n) (iidRealLILArrayStep Q G B 0)
        (iidRealLILAuxiliaryProduct Q G).completion (iidRealLILAuxiliaryProduct Q G).completion) := by
  let P := iidRealLILAuxiliaryProduct Q G
  letI := brownian_completion_isProbability P
  have hL (n : ℕ) := iidRealLIL_array_step_law_independent_past Q G B hB hm n
  refine ⟨iidRealLIL_sequential_independence P.completion
    (iidRealLILArrayPastSigma Q G B hB hm) (iidRealLILArrayPastSigma_monotone Q G B hB hm)
    (iidRealLILArrayStep Q G B) (iidRealLIL_array_step_measurable_next_past Q G B hB hm)
    (fun n => (hL n).2), fun n => (hL n).1, ?_⟩
  intro n
  exact ⟨(hL n).1.aemeasurable, (hL 0).1.aemeasurable,
    (hL n).1.map_eq.trans (hL 0).1.map_eq.symm⟩

theorem iidRealLIL_array_clocks_iid {Ω : Type*} [MeasurableSpace Ω]
    (Q : Measure Ω) (G : Measure (ℝ≥0 × ℝ≥0)) [IsProbabilityMeasure Q] [IsProbabilityMeasure G]
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B Q) (hm : ∀ t, Measurable (B t)) :
    iIndepFun (fun n z => (iidRealLILArrayStep Q G B n z).2)
      (iidRealLILAuxiliaryProduct Q G).completion ∧
      (∀ n, IdentDistrib (fun z => (iidRealLILArrayStep Q G B n z).2)
        (fun z => (iidRealLILArrayStep Q G B 0 z).2)
        (iidRealLILAuxiliaryProduct Q G).completion (iidRealLILAuxiliaryProduct Q G).completion) := by
  have hh := iidRealLIL_array_steps_iid Q G B hB hm
  exact ⟨hh.1.comp (fun _ => Prod.snd) (fun _ => measurable_snd),
    fun n => (hh.2.2 n).comp measurable_snd⟩

theorem iidRealLIL_array_spatial_iid {Ω : Type*} [MeasurableSpace Ω]
    (Q : Measure Ω) (G : Measure (ℝ≥0 × ℝ≥0)) [IsProbabilityMeasure Q] [IsProbabilityMeasure G]
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B Q) (hm : ∀ t, Measurable (B t)) :
    iIndepFun (fun n z => (iidRealLILArrayStep Q G B n z).1)
      (iidRealLILAuxiliaryProduct Q G).completion ∧
      (∀ n, IdentDistrib (fun z => (iidRealLILArrayStep Q G B n z).1)
        (fun z => (iidRealLILArrayStep Q G B 0 z).1)
        (iidRealLILAuxiliaryProduct Q G).completion (iidRealLILAuxiliaryProduct Q G).completion) := by
  have hh := iidRealLIL_array_steps_iid Q G B hB hm
  exact ⟨hh.1.comp (fun _ => Prod.fst) (fun _ => measurable_fst),
    fun n => (hh.2.2 n).comp measurable_fst⟩

end ProSto.Basics
