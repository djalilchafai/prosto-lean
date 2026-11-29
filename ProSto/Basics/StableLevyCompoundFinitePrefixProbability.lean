import ProSto.Basics.StableLevyCompoundFinitePrefixPaths
import ProSto.Basics.StableLevyCompoundClockMoments
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! The actual Poisson count controls finite-prefix trajectory error,
without any moment of the marks. This estimate includes arbitrary
unbounded and asymmetric jump laws. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
namespace ProSto.Basics
open ProSto.Poisson

theorem stableLevyCompound_count_tail_bound (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (rate : ℝ) (hr : 0 < rate) (T : ℝ≥0) (k : ℕ) (hk : 0 < k) :
    stableLevyCompoundPathInput μ rate {ω | k < sourcePoissonCount ω.1.val T} ≤
      ENNReal.ofReal (rate*(T : ℝ)/(k : ℝ)) := by
  haveI := stableLevyCompoundPathInput_probability μ rate hr
  let N := fun ω : StableLevyCompoundPathSample => (sourcePoissonCount ω.1.val T : ℝ)
  have hN : Measurable N :=
    (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp ((measurable_sourcePoissonCount (T : ℝ)).comp (measurable_subtype_coe.comp measurable_fst))
  have hNi : Integrable N (stableLevyCompoundPathInput μ rate) :=
    (stableLevyCompoundPath_count_memLp_two μ rate hr T).integrable (by norm_num)
  have hSub : {ω : StableLevyCompoundPathSample | k < sourcePoissonCount ω.1.val T} ⊆
      {ω | ENNReal.ofReal (k : ℝ) ≤ ENNReal.ofReal (N ω)} := by
    intro ω hω
    apply ENNReal.ofReal_le_ofReal
    change k < sourcePoissonCount ω.1.val T at hω
    change (k : ℝ) ≤ (sourcePoissonCount ω.1.val T : ℝ)
    exact_mod_cast (Nat.le_of_lt hω)
  apply (measure_mono hSub).trans
  have hMark := meas_ge_le_lintegral_div (μ := stableLevyCompoundPathInput μ rate)
    (ENNReal.measurable_ofReal.comp hN).aemeasurable
    (ne_of_gt (ENNReal.ofReal_pos.mpr (show (0 : ℝ) < k from Nat.cast_pos.mpr hk))) ENNReal.ofReal_ne_top
  apply hMark.trans_eq
  change (∫⁻ ω,ENNReal.ofReal (N ω) ∂stableLevyCompoundPathInput μ rate)/ENNReal.ofReal (k : ℝ) = _
  rw [← ofReal_integral_eq_lintegral_ofReal hNi (Eventually.of_forall (fun ω => Nat.cast_nonneg _)),
    show (∫ ω,N ω ∂stableLevyCompoundPathInput μ rate) = rate*(T : ℝ) from stableLevyCompoundPath_count_mean μ rate hr T,
    ENNReal.ofReal_div_of_pos (show (0 : ℝ) < k from Nat.cast_pos.mpr hk)]

theorem stableLevyCompoundFinitePrefixJ1Trajectory_error_bound (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (rate : ℝ) (hr : 0 < rate) (T : ℝ≥0) (hT : 0 < T) (k : ℕ) (hk : 0 < k) (r : ℝ) (hr0 : 0 ≤ r) :
    stableLevyCompoundPathInput μ rate {ω | r < dist (stableLevyCompoundFinitePrefixJ1Trajectory k T ω)
      (stableLevyCompoundJ1Trajectory T ω)} ≤ ENNReal.ofReal (rate*(T : ℝ)/(k : ℝ)) := by
  apply (measure_mono (show {ω | r < dist (stableLevyCompoundFinitePrefixJ1Trajectory k T ω)
      (stableLevyCompoundJ1Trajectory T ω)} ⊆ {ω | k < sourcePoissonCount ω.1.val T} from ?_)).trans
      (stableLevyCompound_count_tail_bound μ rate hr T k hk)
  intro ω hω
  by_contra hh
  change r < dist (stableLevyCompoundFinitePrefixJ1Trajectory k T ω) (stableLevyCompoundJ1Trajectory T ω) at hω
  rw [stableLevyCompoundFinitePrefixJ1Trajectory_eq k T hT ω (le_of_not_gt hh),dist_self] at hω
  exact (not_lt.mpr hr0) hω

end ProSto.Basics
