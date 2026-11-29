import ProSto.Basics.IidRealLILArrayExcursions
import ProSto.Basics.IidRealLILIntegrableTailControl

/-! Finite-variance excursion control for the actual recursive embedding.
The excursion-square first moment is derived from Doob and the target
variance, and identical marginals plus Borel--Cantelli give `M_n/√n→0` AE.
No moment above two, excursion independence or target oscillation is assumed.
-/

open MeasureTheory ProbabilityTheory Set Filter ProSto.Brownian
open scoped NNReal ENNReal Topology

noncomputable section
namespace ProSto.Basics

def iidRealLILArrayExcursion {Ω : Type*} [MeasurableSpace Ω]
    (Q : Measure Ω) (G : Measure (ℝ≥0 × ℝ≥0)) [IsProbabilityMeasure Q] [IsProbabilityMeasure G]
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B Q) (hm : ∀ t, Measurable (B t)) (n : ℕ)
    (z : NullMeasurableSpace (Ω × (ℕ → ℝ≥0 × ℝ≥0)) (iidRealLILAuxiliaryProduct Q G)) : ℝ :=
  Real.sqrt (iidRealLILArrayExcursionSquare Q G B hB hm n z).toReal

theorem iidRealLIL_array_excursion_tail_control {Ω : Type*} [MeasurableSpace Ω]
    (Q : Measure Ω) [IsProbabilityMeasure Q] (B : ℝ≥0 → Ω → ℝ)
    (hB : IsBrownianReal B Q) (hm : ∀ t, Measurable (B t))
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hL2 : MemLp (id : ℝ → ℝ) 2 ν)
    (hc : (∫ x : ℝ, x ∂ν) = 0) (hv : 0 < Var[id; ν]) :
    let G := iidRealLILIntervalMixture ν (iidRealLILCommonMagnitudeMean ν)
    letI : IsProbabilityMeasure G := (iidRealLILIntervalMixture_centered_construction ν hL2 hc hv).2.1
    ∀ᵐ z ∂(iidRealLILAuxiliaryProduct Q G).completion,
      (∀ n, iidRealLILArrayExcursionSquare Q G B hB hm n z ≠ ∞) ∧
      Tendsto (fun n => iidRealLILArrayExcursion Q G B hB hm n z / Real.sqrt (n : ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun n => (iidRealLILArrayExcursionSquare Q G B hB hm n z).toReal / (n : ℝ)) atTop (𝓝 0) := by
  let G := iidRealLILIntervalMixture ν (iidRealLILCommonMagnitudeMean ν)
  letI : IsProbabilityMeasure G := (iidRealLILIntervalMixture_centered_construction ν hL2 hc hv).2.1
  let P := iidRealLILAuxiliaryProduct Q G
  letI := brownian_completion_isProbability P
  let Z := fun n z => (iidRealLILArrayExcursionSquare Q G B hB hm n z).toReal
  have hE (n : ℕ) : (∫⁻ z, iidRealLILArrayExcursionSquare Q G B hB hm n z ∂P.completion) < ∞ := by
    have hh := (iidRealLILArrayFreshPath_pair_hasLaw Q G B hB hm n).lintegral_comp
      iidRealLILPathExcursionSquare_measurable.aemeasurable
    exact hh.le.trans_lt ((iidRealLIL_randomized_excursion_square_bound ν hL2 hc hv).trans_lt ENNReal.ofReal_lt_top)
  have hInt : Integrable (Z 0) P.completion :=
    integrable_toReal_of_lintegral_ne_top
      (iidRealLILArrayExcursionSquare_hasLaw Q G B hB hm 0).aemeasurable (hE 0).ne
  have hId (n : ℕ) : IdentDistrib (Z n) (Z 0) P.completion P.completion :=
    (iidRealLILArrayExcursionSquare_identDistrib Q G B hB hm n).comp ENNReal.measurable_toReal
  have hlim := iidRealLIL_identDistrib_nonnegative_div_nat_zero P.completion Z hInt hId
    (fun _ _ => ENNReal.toReal_nonneg)
  have hfinite : ∀ᵐ z ∂P.completion, ∀ n, iidRealLILArrayExcursionSquare Q G B hB hm n z ≠ ∞ :=
    ae_all_iff.mpr fun n => (ae_lt_top'
      (iidRealLILArrayExcursionSquare_hasLaw Q G B hB hm n).aemeasurable (hE n).ne).mono fun _ h => h.ne
  filter_upwards [hfinite, hlim] with z hf hz
  refine ⟨hf, ?_, hz⟩
  have hh := Real.continuous_sqrt.continuousAt.tendsto.comp hz
  have he (n : ℕ) : Real.sqrt (Z n z / (n : ℝ)) = Real.sqrt (Z n z) / Real.sqrt (n : ℝ) :=
    Real.sqrt_div ENNReal.toReal_nonneg _
  simpa only [Function.comp_def, he, Real.sqrt_zero, iidRealLILArrayExcursion, Z] using hh

end ProSto.Basics
