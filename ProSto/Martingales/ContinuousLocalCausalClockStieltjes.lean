import ProSto.Martingales.ContinuousLocalCausalClockRealEnvelope
import Mathlib.MeasureTheory.Measure.Stieltjes

/-! Finite Stieltjes measures from bounded causal clock histories stopped at
an actual deterministic horizon. No filtration completion is used. These
measure objects are preparatory; their causal measurable atomless-clock
assembly is a separate obligation. -/
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
noncomputable section

 def continuousLocal_stoppedCausalEnvelope {Ω : Type*} (A : ℝ≥0 → Ω → ℝ)
    (K : ℝ) (T : ℝ≥0) (ω : Ω) (s : ℝ) : ℝ :=
  continuousLocal_causalClockRealEnvelope A K (min s T) ω

 theorem continuousLocal_stoppedCausalEnvelope_mono {Ω : Type*} (A : ℝ≥0 → Ω → ℝ)
    (K : ℝ) (T : ℝ≥0) (ω : Ω) : Monotone (continuousLocal_stoppedCausalEnvelope A K T ω) := by
  intro s t hst
  exact continuousLocal_causalClockRealEnvelope_mono A K ω (min_le_min_right _ hst)

 def continuousLocal_causalClockStieltjes {Ω : Type*} (A : ℝ≥0 → Ω → ℝ)
    (K : ℝ) (T : ℝ≥0) (ω : Ω) : StieltjesFunction ℝ :=
  (continuousLocal_stoppedCausalEnvelope_mono A K T ω).stieltjesFunction

 theorem continuousLocal_causalClockStieltjes_after {Ω : Type*} (A : ℝ≥0 → Ω → ℝ)
    (K : ℝ) (T : ℝ≥0) (ω : Ω) (s : ℝ) (hs : (T : ℝ) ≤ s) :
    continuousLocal_causalClockStieltjes A K T ω s=continuousLocal_causalClockRealEnvelope A K T ω := by
  apply rightLim_eq_of_tendsto
  apply Tendsto.congr' _ tendsto_const_nhds
  filter_upwards [self_mem_nhdsWithin] with r (hr : s < r)
  dsimp only [continuousLocal_stoppedCausalEnvelope]
  rw [min_eq_right (hs.trans hr.le)]

 theorem continuousLocal_causalClockStieltjes_before {Ω : Type*} (A : ℝ≥0 → Ω → ℝ)
    (K : ℝ) (T : ℝ≥0) (ω : Ω) (s : ℝ) (hs : s < 0) :
    continuousLocal_causalClockStieltjes A K T ω s=0 := by
  apply rightLim_eq_of_tendsto
  apply Tendsto.congr' _ tendsto_const_nhds
  have hh : ∀ᶠ r in 𝓝[>] s, r < 0 :=
    (eventually_lt_nhds hs).filter_mono inf_le_left
  filter_upwards [hh] with r hr
  exact (continuousLocal_causalClockRealEnvelope_nonpositive A K (min r T)
    ((min_le_left _ _).trans hr.le) ω).symm

 theorem continuousLocal_causalClockStieltjes_nonneg {Ω : Type*} (A : ℝ≥0 → Ω → ℝ)
    (K : ℝ) (T : ℝ≥0) (ω : Ω) (s : ℝ) :
    0 ≤ continuousLocal_causalClockStieltjes A K T ω s := by
  have hh := (continuousLocal_stoppedCausalEnvelope_mono A K T ω).tendsto_rightLim s
  apply ge_of_tendsto hh
  exact Eventually.of_forall (fun r => continuousLocal_causalClockRealEnvelope_nonneg A K _ ω)

 theorem continuousLocal_causalClockStieltjes_le {Ω : Type*} (A : ℝ≥0 → Ω → ℝ)
    (K : ℝ) (hK : 0 ≤ K) (T : ℝ≥0) (ω : Ω) (s : ℝ) :
    continuousLocal_causalClockStieltjes A K T ω s ≤ K := by
  have hh := (continuousLocal_stoppedCausalEnvelope_mono A K T ω).tendsto_rightLim s
  apply le_of_tendsto hh
  exact Eventually.of_forall (fun r => continuousLocal_causalClockRealEnvelope_le A K _ hK ω)

 theorem continuousLocal_causalClockStieltjes_bottom {Ω : Type*} (A : ℝ≥0 → Ω → ℝ)
    (K : ℝ) (T : ℝ≥0) (ω : Ω) :
    Tendsto (continuousLocal_causalClockStieltjes A K T ω) atBot (𝓝 0) := by
  apply Tendsto.congr' _ tendsto_const_nhds
  filter_upwards [eventually_lt_atBot (0 : ℝ)] with s hs
  exact (continuousLocal_causalClockStieltjes_before A K T ω s hs).symm

 theorem continuousLocal_causalClockStieltjes_top {Ω : Type*} (A : ℝ≥0 → Ω → ℝ)
    (K : ℝ) (T : ℝ≥0) (ω : Ω) :
    Tendsto (continuousLocal_causalClockStieltjes A K T ω) atTop
      (𝓝 (continuousLocal_causalClockRealEnvelope A K T ω)) := by
  apply Tendsto.congr' _ tendsto_const_nhds
  filter_upwards [eventually_ge_atTop (T : ℝ)] with s hs
  exact (continuousLocal_causalClockStieltjes_after A K T ω s hs).symm

 theorem continuousLocal_causalClockStieltjes_finite {Ω : Type*} (A : ℝ≥0 → Ω → ℝ)
    (K : ℝ) (T : ℝ≥0) (ω : Ω) : IsFiniteMeasure (continuousLocal_causalClockStieltjes A K T ω).measure :=
  (continuousLocal_causalClockStieltjes A K T ω).isFiniteMeasure
    (continuousLocal_causalClockStieltjes_bottom A K T ω) (continuousLocal_causalClockStieltjes_top A K T ω)

 theorem continuousLocal_causalClockStieltjes_mass {Ω : Type*} (A : ℝ≥0 → Ω → ℝ)
    (K : ℝ) (T : ℝ≥0) (ω : Ω) :
    (continuousLocal_causalClockStieltjes A K T ω).measure univ=
      ENNReal.ofReal (continuousLocal_causalClockRealEnvelope A K T ω) := by
  simpa only [sub_zero] using (continuousLocal_causalClockStieltjes A K T ω).measure_univ
    (continuousLocal_causalClockStieltjes_bottom A K T ω) (continuousLocal_causalClockStieltjes_top A K T ω)

end
end ProSto.Martingales
