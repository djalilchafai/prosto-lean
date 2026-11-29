import ProSto.Martingales.ContinuousLocalCausalClockMeasureMeasurability
import ProSto.Martingales.ContinuousLocalDiffuseKernel

/-! An actual original-filtration adapted diffuse cumulative clock, built
from the whole stopped past Stieltjes history. Its raw continuity and source
clock identification require separate prefix-consistency arguments. -/
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
noncomputable section

 def continuousLocal_causalClockKernel {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (F : Filtration ℝ≥0 mΩ) (A : ℝ≥0 → Ω → ℝ) (ha : StronglyAdapted F A)
    (K : ℝ) (T : ℝ≥0) : @Kernel Ω ℝ (F T) (inferInstance : MeasurableSpace ℝ) :=
  @Kernel.mk Ω ℝ (F T) (inferInstance : MeasurableSpace ℝ)
    (fun ω => (continuousLocal_causalClockStieltjes A K T ω).measure)
    (@continuousLocal_causalClockStieltjes_measure_measurable Ω mΩ F A ha K T)

 theorem continuousLocal_causalClockKernel_finite {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (F : Filtration ℝ≥0 mΩ) (A : ℝ≥0 → Ω → ℝ) (ha : StronglyAdapted F A)
    (K : ℝ) (hK : 0 ≤ K) (T : ℝ≥0) : IsFiniteKernel (continuousLocal_causalClockKernel F A ha K T) := by
  refine ⟨⟨ENNReal.ofReal K,ENNReal.ofReal_lt_top,?_⟩⟩
  intro ω
  change (continuousLocal_causalClockStieltjes A K T ω).measure univ ≤ _
  rw [continuousLocal_causalClockStieltjes_mass]
  exact ENNReal.ofReal_le_ofReal (continuousLocal_causalClockRealEnvelope_le A K T hK ω)

 def continuousLocal_causalDiffuseClock {Ω : Type*} (A : ℝ≥0 → Ω → ℝ)
    (K : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  (continuousLocal_diffuseMeasure ((continuousLocal_causalClockStieltjes A K t ω).measure) (Iio (t : ℝ))).toReal

 theorem continuousLocal_causalDiffuseClock_adapted {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (F : Filtration ℝ≥0 mΩ) (A : ℝ≥0 → Ω → ℝ) (ha : StronglyAdapted F A)
    (K : ℝ) (hK : 0 ≤ K) : StronglyAdapted F (continuousLocal_causalDiffuseClock A K) := by
  intro T
  letI : MeasurableSpace Ω := F T
  let κ := @continuousLocal_causalClockKernel Ω mΩ F A ha K T
  letI : IsFiniteKernel κ := @continuousLocal_causalClockKernel_finite Ω mΩ F A ha K hK T
  have hh := continuousLocal_diffuseKernel_apply_measurable κ (Iio (T : ℝ)) measurableSet_Iio
  convert hh.ennreal_toReal.stronglyMeasurable using 1
  rfl

 theorem continuousLocal_causalDiffuseClock_zero {Ω : Type*} (A : ℝ≥0 → Ω → ℝ)
    (K : ℝ) (ω : Ω) : continuousLocal_causalDiffuseClock A K 0 ω=0 := by
  have hm : (continuousLocal_causalClockStieltjes A K 0 ω).measure=0 := by
    apply Measure.measure_univ_eq_zero.mp
    rw [continuousLocal_causalClockStieltjes_mass]
    simp only [NNReal.coe_zero,continuousLocal_causalClockRealEnvelope_zero,ENNReal.ofReal_zero]
  simp [continuousLocal_causalDiffuseClock,continuousLocal_diffuseMeasure,hm]

end
end ProSto.Martingales
