import ProSto.Basics.StableLevyFiniteJumpContinuousMapping
import ProSto.Basics.StableLevyCompoundPoissonPathModel
import ProSto.Poisson.PoissonCountArrivalCutEvent

/-! Actual finite arrival/mark vectors of the constructed compound process.
Positive ordered arrivals hold pointwise on its genuine clock subtype;
absence of a terminal arrival is derived from its Gamma laws. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics
open ProSto.Poisson

def stableLevyCompoundFinitePrefixParameters (k : ℕ) (T : ℝ≥0)
    (ω : StableLevyCompoundPathSample) : (Fin k → ℝ) × (Fin k → ℝ) :=
  (fun j => sourcePoissonArrival ω.1.val (j.val+1)/(T : ℝ),fun j => ω.2 j.val)

theorem stableLevyCompoundFinitePrefixParameters_measurable (k : ℕ) (T : ℝ≥0) :
    Measurable (stableLevyCompoundFinitePrefixParameters k T) := by
  apply Measurable.prodMk
  · apply Measurable.of_eval
    intro j
    exact ((measurable_sourcePoissonArrival (j.val+1)).comp
      (measurable_subtype_coe.comp measurable_fst)).div_const _
  · apply Measurable.of_eval
    intro j
    exact (measurable_pi_apply j.val).comp measurable_snd

theorem stableLevyCompoundFinitePrefixParameters_positive_order (k : ℕ) (T : ℝ≥0) (hT : 0 < T)
    (ω : StableLevyCompoundPathSample) :
    StrictMono (stableLevyCompoundFinitePrefixParameters k T ω).1 ∧
      ∀ j,0 < (stableLevyCompoundFinitePrefixParameters k T ω).1 j := by
  have ht : (0 : ℝ) < T := hT
  have hs := sourcePoissonArrival_strictMono ω.1.val ω.1.property.1
  constructor
  · intro i j hij
    exact (div_lt_div_iff_of_pos_right ht).mpr (hs (Nat.succ_lt_succ hij))
  · intro j
    apply div_pos _ ht
    have hh := hs (show 0 < j.val+1 from Nat.succ_pos _)
    simpa only [sourcePoissonArrival,Finset.sum_range_zero] using hh

theorem stableLevyCompoundFinitePrefixParameters_good_ae (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (rate : ℝ) (hr : 0 < rate) (k : ℕ) (T : ℝ≥0) (hT : 0 < T) :
    ∀ᵐ ω ∂stableLevyCompoundPathInput μ rate,
      StrictMono (stableLevyCompoundFinitePrefixParameters k T ω).1 ∧
      (∀ j,0 < (stableLevyCompoundFinitePrefixParameters k T ω).1 j) ∧
      (∀ j,(stableLevyCompoundFinitePrefixParameters k T ω).1 j ≠ 1) := by
  haveI := sourcePoissonGoodClockLaw_probability rate hr
  have ha := sourcePoisson_arrival_avoids_time (sourcePoissonGoodClockLaw rate)
    (fun j w => w.val j) rate hr (sourcePoissonGoodClockLaw_coordinate_law rate hr)
    (sourcePoissonGoodClockLaw_independent rate hr) (T : ℝ)
  have hMP : MeasurePreserving (Prod.fst : StableLevyCompoundPathSample → SourcePoissonGoodClock)
      (stableLevyCompoundPathInput μ rate) (sourcePoissonGoodClockLaw rate) :=
    measurePreserving_fst
  filter_upwards [hMP.quasiMeasurePreserving.ae ha] with ω hω
  refine ⟨(stableLevyCompoundFinitePrefixParameters_positive_order k T hT ω).1,
    (stableLevyCompoundFinitePrefixParameters_positive_order k T hT ω).2,fun j hj => ?_⟩
  apply hω j.val
  change sourcePoissonArrival ω.1.val (j.val+1)/(T : ℝ) = 1 at hj
  exact (div_eq_one_iff_eq (ne_of_gt (show (0 : ℝ) < T from hT))).mp hj

end ProSto.Basics
