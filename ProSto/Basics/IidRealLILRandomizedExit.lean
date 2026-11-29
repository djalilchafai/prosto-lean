import ProSto.Basics.IidRealLILScalarWienerExit
import ProSto.Basics.IidRealLILMixtureLaw

/-! An actual randomized Brownian interval exit for every centered law of
finite positive variance. The original target law and clock expectation are
derived by Fubini from actual exits, the constructed interval measure and its
proved kernel identity. No embedding-law or clock-moment premise is added.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

noncomputable section
namespace ProSto.Basics

def iidRealLILPathExitDuration (z : C(ℝ≥0, ℝ) × (ℝ≥0 × ℝ≥0)) : ℝ :=
  ((iidRealLILPathExit z).toNNReal : ℝ)

theorem iidRealLILPathExitDuration_measurable : Measurable iidRealLILPathExitDuration :=
  (ENNReal.measurable_toNNReal.comp iidRealLILPathExit_measurable).coe_nnreal_real

theorem iidRealLIL_randomized_exit_representation (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (hL2 : MemLp (id : ℝ → ℝ) 2 ν)
    (hc : (∫ x : ℝ, x ∂ν) = 0) (hv : 0 < Var[id; ν]) :
    let G := iidRealLILIntervalMixture ν (iidRealLILCommonMagnitudeMean ν)
    let P := iidRealLILScalarWienerMeasure.prod G
    HasLaw iidRealLILPathExitValue ν P ∧ Integrable iidRealLILPathExitDuration P ∧
      (∫ z, iidRealLILPathExitDuration z ∂P) = Var[id; ν] := by
  let Q := iidRealLILScalarWienerMeasure
  let G := iidRealLILIntervalMixture ν (iidRealLILCommonMagnitudeMean ν)
  have hG := iidRealLIL_centered_interval_kernel_representation ν hL2 hc hv
  letI : IsProbabilityMeasure G := hG.1
  have hLaw : HasLaw iidRealLILPathExitValue ν (Q.prod G) := by
    refine ⟨iidRealLILPathExitValue_measurable.aemeasurable, ?_⟩
    rw [← hG.2.1]
    apply Measure.ext
    intro s hs
    change ((Q.prod G).map iidRealLILPathExitValue) s =
      (G.bind (fun z : ℝ≥0 × ℝ≥0 => iidRealLILTwoPointLaw z.1 z.2)) s
    rw [Measure.bind_apply hs iidRealLILTwoPointLaw_measurable.aemeasurable,
      Measure.map_apply iidRealLILPathExitValue_measurable hs,
      Measure.prod_apply_symm (hs.preimage iidRealLILPathExitValue_measurable)]
    apply lintegral_congr
    intro p
    have hh := congrArg (fun μ : Measure ℝ => μ s) (iidRealLILScalarWiener_exit_hasLaw p.1 p.2).map_eq
    have hmf : Measurable (fun w : C(ℝ≥0, ℝ) => iidRealLILPathExitValue (w, (p.1, p.2))) :=
      iidRealLILPathExitValue_measurable.comp (measurable_id.prodMk measurable_const)
    rw [Measure.map_apply hmf hs] at hh
    exact hh
  have hi : Integrable iidRealLILPathExitDuration (Q.prod G) := by
    apply (integrable_prod_iff' iidRealLILPathExitDuration_measurable.aestronglyMeasurable).mpr
    constructor
    · exact Filter.Eventually.of_forall fun p => (iidRealLILScalarWiener_exit_duration p.1 p.2).1
    · have he : (fun p : ℝ≥0 × ℝ≥0 => ∫ w : C(ℝ≥0, ℝ),
          ‖iidRealLILPathExitDuration (w, p)‖ ∂Q) = fun p => (p.1 : ℝ) * p.2 := by
        funext p
        have hn (w : C(ℝ≥0, ℝ)) : 0 ≤ iidRealLILPathExitDuration (w, p) := NNReal.coe_nonneg _
        simp_rw [Real.norm_eq_abs, abs_of_nonneg (hn _)]
        exact (iidRealLILScalarWiener_exit_duration p.1 p.2).2
      rw [he]
      exact hG.2.2.1
  refine ⟨hLaw, hi, ?_⟩
  rw [integral_prod_symm _ hi]
  have he : (fun p : ℝ≥0 × ℝ≥0 => ∫ w : C(ℝ≥0, ℝ),
      iidRealLILPathExitDuration (w, p) ∂Q) = fun p => (p.1 : ℝ) * p.2 := by
    funext p
    exact (iidRealLILScalarWiener_exit_duration p.1 p.2).2
  rw [he]
  exact hG.2.2.2

end ProSto.Basics
