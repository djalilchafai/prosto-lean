import ProSto.Basics.IidRealLILArrayIid

/-! Identification of the actual embedded spatial law and clock mean from
the original centered finite-variance target law. The constructed interval
measure supplies both conclusions through the actual randomized exit map.
-/

open MeasureTheory ProbabilityTheory ProSto.Brownian
open scoped NNReal ENNReal Topology

noncomputable section
namespace ProSto.Basics

theorem iidRealLIL_step_law_moments (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hL2 : MemLp (id : ℝ → ℝ) 2 ν) (hc : (∫ x : ℝ, x ∂ν) = 0) (hv : 0 < Var[id; ν]) :
    let G := iidRealLILIntervalMixture ν (iidRealLILCommonMagnitudeMean ν)
    (iidRealLILStepLaw G).map Prod.fst = ν ∧ Integrable Prod.snd (iidRealLILStepLaw G) ∧
      (∫ z : ℝ × ℝ, z.2 ∂iidRealLILStepLaw G) = Var[id; ν] := by
  let G := iidRealLILIntervalMixture ν (iidRealLILCommonMagnitudeMean ν)
  have hh := iidRealLIL_randomized_exit_representation ν hL2 hc hv
  constructor
  · rw [iidRealLILStepLaw, Measure.map_map measurable_fst iidRealLILPathExitStep_measurable]
    exact hh.1.map_eq
  · constructor
    · rw [iidRealLILStepLaw, integrable_map_measure (by fun_prop)
        iidRealLILPathExitStep_measurable.aemeasurable]
      exact hh.2.1
    · rw [iidRealLILStepLaw, integral_map iidRealLILPathExitStep_measurable.aemeasurable (by fun_prop)]
      exact hh.2.2

theorem iidRealLIL_array_target_law_clock_mean {Ω : Type*} [MeasurableSpace Ω]
    (Q : Measure Ω) [IsProbabilityMeasure Q] (B : ℝ≥0 → Ω → ℝ)
    (hB : IsBrownianReal B Q) (hm : ∀ t, Measurable (B t))
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hL2 : MemLp (id : ℝ → ℝ) 2 ν)
    (hc : (∫ x : ℝ, x ∂ν) = 0) (hv : 0 < Var[id; ν]) :
    let G := iidRealLILIntervalMixture ν (iidRealLILCommonMagnitudeMean ν)
    ∀ n, HasLaw (fun z => (iidRealLILArrayStep Q G B n z).1) ν (iidRealLILAuxiliaryProduct Q G).completion ∧
      Integrable (fun z => (iidRealLILArrayStep Q G B n z).2) (iidRealLILAuxiliaryProduct Q G).completion ∧
      (∫ z, (iidRealLILArrayStep Q G B n z).2 ∂(iidRealLILAuxiliaryProduct Q G).completion) = Var[id; ν] := by
  let G := iidRealLILIntervalMixture ν (iidRealLILCommonMagnitudeMean ν)
  letI : IsProbabilityMeasure G := (iidRealLILIntervalMixture_centered_construction ν hL2 hc hv).2.1
  let P := iidRealLILAuxiliaryProduct Q G
  letI := brownian_completion_isProbability P
  have hM := iidRealLIL_step_law_moments ν hL2 hc hv
  dsimp only
  intro n
  have hL := (iidRealLIL_array_steps_iid Q G B hB hm).2.1 n
  refine ⟨⟨measurable_fst.comp_aemeasurable hL.aemeasurable, ?_⟩, hL.integrable_comp hM.2.1, ?_⟩
  · change P.completion.map (Prod.fst ∘ iidRealLILArrayStep Q G B n) = ν
    rw [← AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hL.aemeasurable,
      hL.map_eq]
    exact hM.1
  · exact (hL.integral_comp (f := Prod.snd) (by fun_prop)).trans hM.2.2

end ProSto.Basics
