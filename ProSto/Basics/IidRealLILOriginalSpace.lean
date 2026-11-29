import ProSto.Basics.IidRealLILArrayLIL
import ProSto.Basics.IidRealLILSequenceEvent

/-! The finite-variance iid LIL on the original probability space. The
randomized Brownian construction is auxiliary only: equality of the actual
whole countable iid laws transports its measurable LIL event back to `P`.
No embedding, clock, oscillation or target convergence is an input. -/

open MeasureTheory ProbabilityTheory Filter ProSto.Brownian
open scoped Topology NNReal ENNReal BigOperators
noncomputable section
namespace ProSto.Basics

theorem iidRealLIL_of_common_law {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hi : iIndepFun X P)
    (hl : ∀ n, HasLaw (X n) ν P) (hL2 : MemLp (id : ℝ → ℝ) 2 ν)
    (hc : (∫ x : ℝ, x ∂ν) = 0) (hv : 0 < Var[id; ν]) :
    ∀ᵐ ω ∂P, iidRealLILSequenceEvent (Var[id; ν]) (fun n => X n ω) := by
  let Q := iidRealLILScalarWienerMeasure
  let B : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ := fun t w => w t
  have hB : IsBrownianReal B Q := iidRealLILScalarWiener_isBrownian
  have hm (t : ℝ≥0) : Measurable (B t) := ContinuousMap.measurable_eval t
  let G := iidRealLILIntervalMixture ν (iidRealLILCommonMagnitudeMean ν)
  letI : IsProbabilityMeasure G := (iidRealLILIntervalMixture_centered_construction ν hL2 hc hv).2.1
  let R := iidRealLILAuxiliaryProduct Q G
  letI := brownian_completion_isProbability R
  let Y := fun n z => (iidRealLILArrayStep Q G B n z).1
  have hY : ∀ᵐ z ∂ R.completion, iidRealLILSequenceEvent (Var[id; ν]) (fun n => Y n z) :=
    iidRealLIL_array_lil Q B hB hm ν hL2 hc hv
  exact iidRealLIL_transfer_iid_event P R.completion ν X Y hi
    (iidRealLIL_array_spatial_iid Q G B hB hm).1 hl
    (fun n => (iidRealLIL_array_target_law_clock_mean Q B hB hm ν hL2 hc hv n).1)
    (Var[id; ν]) hY

theorem iidRealLIL_original_space {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hm : ∀ n, Measurable (X n)) (hi : iIndepFun X P)
    (heq : ∀ n, IdentDistrib (X n) (X 0) P P) (hL2 : MemLp (X 0) 2 P)
    (hc : (∫ ω, X 0 ω ∂P) = 0) (hv : 0 < Var[X 0; P]) :
    ∀ᵐ ω ∂P,
      liminf (fun n => (((∑ k ∈ Finset.range n, X k ω) /
        Real.sqrt (2 * Var[X 0; P] * (n : ℝ) * Real.log (Real.log (n : ℝ))) : ℝ) : EReal))
          atTop = -1 ∧
      limsup (fun n => (((∑ k ∈ Finset.range n, X k ω) /
        Real.sqrt (2 * Var[X 0; P] * (n : ℝ) * Real.log (Real.log (n : ℝ))) : ℝ) : EReal))
          atTop = 1 := by
  let ν := P.map (X 0)
  letI : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff (hm 0).aemeasurable).mpr inferInstance
  have hl (n : ℕ) : HasLaw (X n) ν P := ⟨(hm n).aemeasurable, (heq n).map_eq⟩
  have hνL2 : MemLp (id : ℝ → ℝ) 2 ν :=
    (memLp_map_measure_iff measurable_id.aestronglyMeasurable (hm 0).aemeasurable).2 hL2
  have hνc : (∫ x : ℝ, x ∂ν) = 0 :=
    ((hl 0).integral_comp (f := id) (by fun_prop)).symm.trans hc
  have hνv : Var[id; ν] = Var[X 0; P] := variance_map (by fun_prop) (hm 0).aemeasurable
  have hh := iidRealLIL_of_common_law P X ν hi hl hνL2 hνc (hνv.symm ▸ hv)
  simpa only [iidRealLILSequenceEvent, iidRealLILWalkScale, hνv] using hh

end ProSto.Basics
