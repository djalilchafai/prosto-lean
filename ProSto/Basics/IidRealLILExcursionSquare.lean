import ProSto.Basics.IidRealLILStoppedExitL2
import ProSto.Basics.IidRealLILRandomizedExit

/-! The actual jointly measurable stopped excursion square on continuous
path/interval space. Doob and the genuine clock mean yield a finite first
moment under the randomized interval measure, with only target variance.
-/

open MeasureTheory ProbabilityTheory Set Filter ProSto.Brownian
open scoped NNReal ENNReal Topology

noncomputable section
namespace ProSto.Basics

def iidRealLILPathExcursionSquare (z : C(ℝ≥0, ℝ) × (ℝ≥0 × ℝ≥0)) : ℝ≥0∞ :=
  ⨆ q : ℚ, ENNReal.ofReal ((z.1 (min (iidRealLILPathExit z) ((Real.toNNReal q : ℝ≥0) : ℝ≥0∞)).toNNReal)^2)

theorem iidRealLILPathExcursionSquare_measurable : Measurable iidRealLILPathExcursionSquare := by
  apply Measurable.iSup
  intro q
  have ht : Measurable (fun z : C(ℝ≥0, ℝ) × (ℝ≥0 × ℝ≥0) =>
      (min (iidRealLILPathExit z) ((Real.toNNReal q : ℝ≥0) : ℝ≥0∞)).toNNReal) :=
    ENNReal.measurable_toNNReal.comp (iidRealLILPathExit_measurable.min measurable_const)
  exact ENNReal.measurable_ofReal.comp
    (((show Measurable (fun p : C(ℝ≥0, ℝ) × ℝ≥0 => p.1 p.2) from continuous_eval.measurable).comp
      (measurable_fst.prodMk ht)).pow_const 2)

theorem iidRealLIL_completion_lintegral {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (f : Ω → ℝ≥0∞) (hm : Measurable f) :
    (∫⁻ ω : NullMeasurableSpace Ω P, f ω ∂P.completion) = ∫⁻ ω, f ω ∂P := by
  have hmc : @Measurable (NullMeasurableSpace Ω P) ℝ≥0∞ inferInstance inferInstance
      (fun ω => f ω) := fun A hA => (hm hA).nullMeasurableSet
  have h1 := lintegral_map (μ := P.completion) measurable_id hmc
  have h2 := lintegral_map (μ := P) measurable_id hm
  rw [iidRealLIL_completion_map P f hm] at h1
  exact h1.symm.trans h2

theorem iidRealLILScalarWiener_excursion_square_bound (a b : ℝ≥0) :
    (∫⁻ w : C(ℝ≥0, ℝ), iidRealLILPathExcursionSquare (w, (a, b)) ∂iidRealLILScalarWienerMeasure) ≤
      ENNReal.ofReal (4 * ((a : ℝ) * b)) := by
  let Q := iidRealLILScalarWienerMeasure
  let B : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ := fun t w => w t
  have hm (t : ℝ≥0) : Measurable (B t) := ContinuousMap.measurable_eval t
  have hmX : Measurable (fun w : C(ℝ≥0, ℝ) => iidRealLILPathExcursionSquare (w, (a, b))) :=
    iidRealLILPathExcursionSquare_measurable.comp (measurable_id.prodMk measurable_const)
  letI := brownian_completion_isProbability Q
  rw [← iidRealLIL_completion_lintegral Q _ hmX]
  exact iidRealLIL_stopped_exit_excursion_square_bound Q.completion B
    (brownian_completion_isBrownian Q iidRealLILScalarWiener_isBrownian)
    (brownian_completion_eval_measurable Q B hm) a b

theorem iidRealLIL_randomized_excursion_square_bound (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hL2 : MemLp (id : ℝ → ℝ) 2 ν) (hc : (∫ x : ℝ, x ∂ν) = 0) (hv : 0 < Var[id; ν]) :
    let G := iidRealLILIntervalMixture ν (iidRealLILCommonMagnitudeMean ν)
    (∫⁻ z, iidRealLILPathExcursionSquare z ∂iidRealLILScalarWienerMeasure.prod G) ≤
      ENNReal.ofReal (4 * Var[id; ν]) := by
  let G := iidRealLILIntervalMixture ν (iidRealLILCommonMagnitudeMean ν)
  have hh := iidRealLIL_centered_interval_kernel_representation ν hL2 hc hv
  letI : IsProbabilityMeasure G := hh.1
  calc
    _ = ∫⁻ p, ∫⁻ w : C(ℝ≥0, ℝ), iidRealLILPathExcursionSquare (w, p) ∂iidRealLILScalarWienerMeasure ∂G :=
      lintegral_prod_symm _ iidRealLILPathExcursionSquare_measurable.aemeasurable
    _ ≤ ∫⁻ p : ℝ≥0 × ℝ≥0, ENNReal.ofReal (4 * ((p.1 : ℝ) * p.2)) ∂G :=
      lintegral_mono fun p => iidRealLILScalarWiener_excursion_square_bound p.1 p.2
    _ = ENNReal.ofReal (4 * Var[id; ν]) := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hh.2.2.1.const_mul 4)
        (Filter.Eventually.of_forall fun p : ℝ≥0 × ℝ≥0 => by positivity),
        integral_const_mul, hh.2.2.2]

end ProSto.Basics
