import ProSto.Martingales.ContinuousLocalCausalDiffuseClock
import ProSto.Martingales.ContinuousLocalCausalClockPastMeasure
import ProSto.Martingales.ContinuousLocalDiffuseMeasureRestriction
import ProSto.Martingales.ContinuousLocalDiffuseCDFContinuity

/-! Every raw sample of the causally constructed diffuse clock is continuous
and increasing. Adaptation was derived separately from actual kernel
measurability. No continuity/monotonicity contract on the raw input is used. -/
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
noncomputable section

 theorem continuousLocal_causalDiffuseClock_prefix {Ω : Type*} (A : ℝ≥0 → Ω → ℝ)
    (K : ℝ) (t H : ℝ≥0) (ht : t ≤ H) (ω : Ω) :
    continuousLocal_causalDiffuseClock A K t ω=
      (continuousLocal_diffuseMeasure ((continuousLocal_causalClockStieltjes A K H ω).measure)
        (Iio (t : ℝ))).toReal := by
  letI := continuousLocal_causalClockStieltjes_finite A K t ω
  letI := continuousLocal_causalClockStieltjes_finite A K H ω
  exact congrArg ENNReal.toReal (continuousLocal_diffuseMeasure_past_eq _ _ _ measurableSet_Iio
    (continuousLocal_causalClockStieltjes_past_restrict A K t H ht ω))

 theorem continuousLocal_causalDiffuseClock_continuous {Ω : Type*} (A : ℝ≥0 → Ω → ℝ)
    (K : ℝ) (ω : Ω) : Continuous (fun t => continuousLocal_causalDiffuseClock A K t ω) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  let H : ℝ≥0 := t+1
  let μ := (continuousLocal_causalClockStieltjes A K H ω).measure
  let ν := continuousLocal_diffuseMeasure μ
  letI : IsFiniteMeasure μ := continuousLocal_causalClockStieltjes_finite A K H ω
  letI : IsFiniteMeasure ν := continuousLocal_diffuseMeasure_finite μ
  letI : NullSingletonClass ν := continuousLocal_diffuseMeasure_noAtoms μ
  have htH : t < H := by dsimp [H]; exact lt_add_of_pos_right t (by norm_num)
  have hh : Continuous (fun s : ℝ≥0 => (ν (Iio (s : ℝ))).toReal) :=
    (continuousLocal_atomless_cumulative_real_continuous ν).comp NNReal.continuous_coe
  have he : ∀ᶠ s in 𝓝 t, continuousLocal_causalDiffuseClock A K s ω=(ν (Iio (s : ℝ))).toReal := by
    filter_upwards [eventually_lt_nhds htH] with s hs
    exact continuousLocal_causalDiffuseClock_prefix A K s H hs.le ω
  change Tendsto (fun s => continuousLocal_causalDiffuseClock A K s ω) (𝓝 t)
    (𝓝 (continuousLocal_causalDiffuseClock A K t ω))
  rw [continuousLocal_causalDiffuseClock_prefix A K t H htH.le ω]
  exact (hh.tendsto t).congr' (he.mono (fun _ h => h.symm))

 theorem continuousLocal_causalDiffuseClock_monotone {Ω : Type*} (A : ℝ≥0 → Ω → ℝ)
    (K : ℝ) (ω : Ω) : Monotone (fun t => continuousLocal_causalDiffuseClock A K t ω) := by
  intro s t hst
  let μ := (continuousLocal_causalClockStieltjes A K t ω).measure
  let ν := continuousLocal_diffuseMeasure μ
  letI : IsFiniteMeasure μ := continuousLocal_causalClockStieltjes_finite A K t ω
  letI : IsFiniteMeasure ν := continuousLocal_diffuseMeasure_finite μ
  change continuousLocal_causalDiffuseClock A K s ω ≤ continuousLocal_causalDiffuseClock A K t ω
  rw [continuousLocal_causalDiffuseClock_prefix A K s t hst ω]
  exact ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono (Iio_subset_Iio (by exact_mod_cast hst)))

 theorem continuousLocal_causalDiffuseClock_nonneg {Ω : Type*} (A : ℝ≥0 → Ω → ℝ)
    (K : ℝ) (t : ℝ≥0) (ω : Ω) : 0 ≤ continuousLocal_causalDiffuseClock A K t ω := ENNReal.toReal_nonneg

end
end ProSto.Martingales
