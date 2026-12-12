import ProSto.Martingales.ContinuousLocalCausalClockStieltjes

/-! Exact left-limit and past-horizon identities for the actual stopped
Stieltjes measures. These are raw deterministic path facts. -/
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
noncomputable section

 theorem continuousLocal_stoppedCausalEnvelope_leftContinuous {Ω : Type*}
    (A : ℝ≥0 → Ω → ℝ) (K : ℝ) (T : ℝ≥0) (ω : Ω) (s : ℝ) :
    ContinuousWithinAt (continuousLocal_stoppedCausalEnvelope A K T ω) (Iic s) s := by
  have hg : Continuous (fun r : ℝ => min r (T : ℝ)) := continuous_id.min continuous_const
  convert (continuousLocal_causalClockRealEnvelope_leftContinuous A K (min s T) ω).comp (f := fun r : ℝ => min r (T : ℝ)) (x := s)
    hg.continuousWithinAt (show MapsTo (fun r : ℝ => min r (T : ℝ)) (Iic s) (Iic (min s T)) from
      fun r (hr : r ≤ s) => min_le_min_right (T : ℝ) hr) using 1 <;> rfl


 theorem continuousLocal_causalClockStieltjes_leftLim {Ω : Type*}
    (A : ℝ≥0 → Ω → ℝ) (K : ℝ) (T : ℝ≥0) (ω : Ω) (s : ℝ) :
    leftLim (continuousLocal_causalClockStieltjes A K T ω) s=
      continuousLocal_stoppedCausalEnvelope A K T ω s := by
  change leftLim (rightLim (continuousLocal_stoppedCausalEnvelope A K T ω)) s=_
  rw [leftLim_rightLim ((continuousLocal_stoppedCausalEnvelope_mono A K T ω).tendsto_leftLim s)]
  exact (continuousLocal_stoppedCausalEnvelope_leftContinuous A K T ω s).leftLim_eq

 theorem continuousLocal_causalClockStieltjes_Iio {Ω : Type*}
    (A : ℝ≥0 → Ω → ℝ) (K : ℝ) (T : ℝ≥0) (ω : Ω) (s : ℝ) :
    (continuousLocal_causalClockStieltjes A K T ω).measure (Iio s)=
      ENNReal.ofReal (continuousLocal_stoppedCausalEnvelope A K T ω s) := by
  rw [StieltjesFunction.measure_Iio _ (continuousLocal_causalClockStieltjes_bottom A K T ω),
    sub_zero,continuousLocal_causalClockStieltjes_leftLim]

 theorem continuousLocal_causalClockStieltjes_prefix {Ω : Type*}
    (A : ℝ≥0 → Ω → ℝ) (K : ℝ) (T H : ℝ≥0) (hTH : T ≤ H) (ω : Ω)
    (s : ℝ) (hs : s < T) : continuousLocal_causalClockStieltjes A K T ω s=
      continuousLocal_causalClockStieltjes A K H ω s := by
  apply tendsto_nhds_unique ((continuousLocal_stoppedCausalEnvelope_mono A K T ω).tendsto_rightLim s)
  apply Tendsto.congr' _ ((continuousLocal_stoppedCausalEnvelope_mono A K H ω).tendsto_rightLim s)
  have hh : ∀ᶠ r : ℝ in 𝓝[>] s, r < (T : ℝ) := (eventually_lt_nhds hs).filter_mono inf_le_left
  filter_upwards [hh] with r hr
  dsimp only [continuousLocal_stoppedCausalEnvelope]
  have hrH : r ≤ (H : ℝ) := hr.le.trans (by exact_mod_cast hTH)
  rw [min_eq_left hr.le,min_eq_left hrH]

 theorem continuousLocal_causalClockStieltjes_past_restrict {Ω : Type*}
    (A : ℝ≥0 → Ω → ℝ) (K : ℝ) (T H : ℝ≥0) (hTH : T ≤ H) (ω : Ω) :
    (continuousLocal_causalClockStieltjes A K T ω).measure.restrict (Iio (T : ℝ))=
      (continuousLocal_causalClockStieltjes A K H ω).measure.restrict (Iio (T : ℝ)) := by
  let := continuousLocal_causalClockStieltjes_finite A K T ω
  let := continuousLocal_causalClockStieltjes_finite A K H ω
  apply Measure.ext_of_Iic
  intro s
  rw [Measure.restrict_apply measurableSet_Iic,Measure.restrict_apply measurableSet_Iic]
  by_cases hs : s < T
  · rw [inter_eq_left.mpr (Iic_subset_Iio.mpr hs)]
    rw [StieltjesFunction.measure_Iic _ (continuousLocal_causalClockStieltjes_bottom A K T ω),
      StieltjesFunction.measure_Iic _ (continuousLocal_causalClockStieltjes_bottom A K H ω),
      continuousLocal_causalClockStieltjes_prefix A K T H hTH ω s hs]
  · have he : Iic s ∩ Iio (T : ℝ)=Iio (T : ℝ) :=
      inter_eq_right.mpr (Iio_subset_Iic_self.trans (Iic_subset_Iic.mpr (le_of_not_gt hs)))
    rw [he,continuousLocal_causalClockStieltjes_Iio,continuousLocal_causalClockStieltjes_Iio]
    dsimp only [continuousLocal_stoppedCausalEnvelope]
    rw [min_self,min_eq_left (show (T : ℝ) ≤ H by exact_mod_cast hTH)]

end
end ProSto.Martingales
