import ProSto.Martingales.ContinuousLocalCausalDiffuseClockContinuity

/-! The raw continuous increasing adapted diffuse clock equals the clipped
source clock simultaneously at every time on the original AE path event.
This is a derived representative theorem, not generic intrinsic bracket
existence or the fixed-raw-clock reverse implication. -/
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
noncomputable section

 theorem continuousLocal_causalClockRealEnvelope_eq {Ω : Type*} (A : ℝ≥0 → Ω → ℝ)
    (K : ℝ) (hK : 0 ≤ K) (ω : Ω) (hc : Continuous (fun t => A t ω))
    (hm : Monotone (fun t => A t ω)) (h0 : A 0 ω=0) (s : ℝ) :
    continuousLocal_causalClockRealEnvelope A K s ω=min K (A s.toNNReal ω) := by
  by_cases hs : 0 ≤ s
  · have he := continuousLocal_causalClockEnvelope_eq A K hK ω hc hm h0 s.toNNReal
    have he' : continuousLocal_causalClockEnvelope A K s ω=
        ENNReal.ofReal (min K (A s.toNNReal ω)) := by simpa only [Real.coe_toNNReal s hs] using he
    change (continuousLocal_causalClockEnvelope A K s ω).toReal=_
    rw [he',ENNReal.toReal_ofReal]
    refine le_min hK ?_
    have hh := hm (show (0 : ℝ≥0) ≤ s.toNNReal from bot_le)
    simpa only [h0] using hh
  · rw [continuousLocal_causalClockRealEnvelope_nonpositive A K s (le_of_not_ge hs) ω,
      Real.toNNReal_of_nonpos (le_of_not_ge hs),h0,min_eq_right hK]

 theorem continuousLocal_causalDiffuseClock_eq {Ω : Type*} (A : ℝ≥0 → Ω → ℝ)
    (K : ℝ) (hK : 0 ≤ K) (ω : Ω) (hc : Continuous (fun t => A t ω))
    (hm : Monotone (fun t => A t ω)) (h0 : A 0 ω=0) (T : ℝ≥0) :
    continuousLocal_causalDiffuseClock A K T ω=min K (A T ω) := by
  let B : ℝ → ℝ := continuousLocal_stoppedCausalEnvelope A K T ω
  let f := continuousLocal_causalClockStieltjes A K T ω
  let μ := f.measure
  have hB : Continuous B := by
    have hh : Continuous (fun s : ℝ => min K (A (min s (T : ℝ)).toNNReal ω)) :=
      continuous_const.min (hc.comp (continuous_real_toNNReal.comp (continuous_id.min continuous_const)))
    apply hh.congr
    intro s
    exact (continuousLocal_causalClockRealEnvelope_eq A K hK ω hc hm h0 (min s T)).symm
  have heF : (f : ℝ → ℝ)=B := by
    funext s
    exact hB.continuousAt.continuousWithinAt.rightLim_eq
  have hF : Continuous (f : ℝ → ℝ) := by rw [heF]; exact hB
  have hμ : NullSingletonClass μ := by
    constructor
    intro s
    rw [StieltjesFunction.measure_singleton,
      hF.continuousAt.continuousWithinAt.leftLim_eq,sub_self,ENNReal.ofReal_zero]
  have hd : continuousLocal_diffuseMeasure μ=μ := by
    letI := hμ
    simp [continuousLocal_diffuseMeasure]
  change (continuousLocal_diffuseMeasure μ (Iio (T : ℝ))).toReal=_
  rw [hd,continuousLocal_causalClockStieltjes_Iio]
  change (ENNReal.ofReal (continuousLocal_causalClockRealEnvelope A K (min (T : ℝ) T) ω)).toReal=_
  rw [min_self,ENNReal.toReal_ofReal (continuousLocal_causalClockRealEnvelope_nonneg A K T ω)]
  simpa only [Real.toNNReal_coe] using continuousLocal_causalClockRealEnvelope_eq A K hK ω hc hm h0 T

 theorem continuousLocal_actualQV_causalContinuousClip {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {F : Filtration ℝ≥0 mΩ} {M A : ℝ≥0 → Ω → ℝ}
    (hA : IsSourceContinuousQuadraticVariation F P M A) (K : ℝ) (hK : 0 ≤ K) :
    StronglyAdapted F (continuousLocal_causalDiffuseClock A K) ∧
      (∀ ω, Continuous (fun t => continuousLocal_causalDiffuseClock A K t ω)) ∧
      (∀ ω, Monotone (fun t => continuousLocal_causalDiffuseClock A K t ω)) ∧
      (∀ ω, continuousLocal_causalDiffuseClock A K 0 ω=0) ∧
      ∀ᵐ ω ∂P, ∀ t, continuousLocal_causalDiffuseClock A K t ω=min K (A t ω) := by
  refine ⟨continuousLocal_causalDiffuseClock_adapted F A hA.adapted K hK,
    continuousLocal_causalDiffuseClock_continuous A K,
    continuousLocal_causalDiffuseClock_monotone A K,
    continuousLocal_causalDiffuseClock_zero A K,?_⟩
  filter_upwards [hA.continuous_ae,hA.monotone_ae,hA.zero_ae] with ω hc hm h0
  exact continuousLocal_causalDiffuseClock_eq A K hK ω hc hm h0

end
end ProSto.Martingales
