import ProSto.Brownian.DonskerPathSpace
import ProSto.Markov.SourceDistributionLawTransport
import Mathlib.Probability.CentralLimitTheorem

/-! The printed TLC step, first for actual iid partial sums on the original
space. Only the second moment of the original increments is used. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal BigOperators
noncomputable section
namespace ProSto.Brownian

theorem donsker_partial_sum_clt {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hm : ∀ n, Measurable (X n)) (hi : iIndepFun X P)
    (heq : ∀ n, IdentDistrib (X n) (X 0) P P) (hL2 : MemLp (X 0) 2 P)
    (hc : (∫ ω, X 0 ω ∂P) = 0) (hv : 0 < Var[X 0; P]) :
    TendstoInDistribution
      (fun n ω => (∑ k ∈ Finset.range n, X k ω) / Real.sqrt ((n : ℝ)*Var[X 0; P]))
      atTop id (fun _ => P) (gaussianReal 0 1) := by
  let v := Var[X 0; P]
  let Q := gaussianReal 0 (Real.toNNReal v)
  have hY : HasLaw (id : ℝ → ℝ) Q Q := HasLaw.id
  have hh := tendstoInDistribution_inv_sqrt_mul_sum_sub hY hL2 hi heq
  have hs := hh.continuous_comp (g := fun y : ℝ => y / Real.sqrt v) (by fun_prop)
  have hnorm : HasLaw (fun y : ℝ => y / Real.sqrt v) (gaussianReal 0 1) Q := by
    have he := gaussianReal_div_const hY (Real.sqrt v)
    convert he using 1
    · simp
    · congr 1
      · simp
      · apply NNReal.eq
        change (1 : ℝ) = (Real.toNNReal v : ℝ) / (Real.sqrt v)^2
        have hv' : 0 < v := hv
        rw [Real.coe_toNNReal v hv'.le, Real.sq_sqrt hv'.le, div_self hv'.ne']
  have hr := ProSto.Markov.sourceDistribution_retarget_law P Q (gaussianReal 0 1) _ _ id
    hs measurable_id.aemeasurable (by simpa only [Measure.map_id, Function.comp_def, id_eq] using hnorm.map_eq)
  constructor
  · intro n
    exact ((Finset.measurable_sum _ (fun k _ => hm k)).div_const _).aemeasurable
  · exact measurable_id.aemeasurable
  · apply hr.tendsto.congr'
    filter_upwards [] with n
    apply Subtype.ext
    apply congrArg (fun f : Ω → ℝ => P.map f)
    funext ω
    simp only [Function.comp_def, hc, mul_zero, sub_zero, div_eq_mul_inv]
    rw [Real.sqrt_mul (Nat.cast_nonneg n)]
    simp only [mul_inv_rev]
    ring

end ProSto.Brownian
