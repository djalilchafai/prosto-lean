import ProSto.Martingales.ContinuousLocalCausalClockStieltjes
import Mathlib.MeasureTheory.Measure.GiryMonad

/-! The Stieltjes measure of the entire stopped bounded past history is
measurable in the original horizon sigma algebra. Measurability is proved
from actual causal evaluations, not supplied as a clock/kernel contract. -/
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
noncomputable section

 theorem continuousLocal_rightSample_tendsto (s : ℝ) :
    Tendsto (fun n : ℕ => s+1/((n : ℝ)+1)) atTop (𝓝[>] s) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · simpa only [add_zero] using tendsto_const_nhds.add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  · exact Eventually.of_forall (fun n => by change s<s+1/((n : ℝ)+1); exact lt_add_of_pos_right s (by positivity))

 theorem continuousLocal_causalClockStieltjes_eval_measurable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (F : Filtration ℝ≥0 mΩ) (A : ℝ≥0 → Ω → ℝ) (ha : StronglyAdapted F A)
    (K : ℝ) (T : ℝ≥0) (s : ℝ) :
    Measurable[F T] (fun ω => continuousLocal_causalClockStieltjes A K T ω s) := by
  letI : MeasurableSpace Ω := F T
  apply measurable_of_tendsto_metrizable
    (f := fun n ω => continuousLocal_stoppedCausalEnvelope A K T ω (s+1/((n : ℝ)+1)))
  · intro n
    exact @continuousLocal_causalClockRealEnvelope_measurable Ω mΩ F A ha K _ T (min_le_right _ _)
  · apply tendsto_pi_nhds.mpr
    intro ω
    have hh := ((continuousLocal_stoppedCausalEnvelope_mono A K T ω).tendsto_rightLim s).comp
      (continuousLocal_rightSample_tendsto s)
    convert hh using 1 <;> rfl

 theorem continuousLocal_causalClockStieltjes_measure_measurable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (F : Filtration ℝ≥0 mΩ) (A : ℝ≥0 → Ω → ℝ) (ha : StronglyAdapted F A)
    (K : ℝ) (T : ℝ≥0) :
    Measurable[F T] (fun ω => (continuousLocal_causalClockStieltjes A K T ω).measure) := by
  letI : ∀ ω, IsFiniteMeasure (continuousLocal_causalClockStieltjes A K T ω).measure :=
    continuousLocal_causalClockStieltjes_finite A K T
  apply Measurable.measure_of_isPiSystem (borel_eq_generateFrom_Iic ℝ) isPiSystem_Iic
  · simp only [forall_mem_range]
    intro s
    simp_rw [StieltjesFunction.measure_Iic _ (continuousLocal_causalClockStieltjes_bottom A K T _),sub_zero]
    exact (continuousLocal_causalClockStieltjes_eval_measurable F A ha K T s).ennreal_ofReal
  · simp_rw [continuousLocal_causalClockStieltjes_mass]
    exact (continuousLocal_causalClockRealEnvelope_measurable F A ha K T T le_rfl).ennreal_ofReal

end
end ProSto.Martingales
