import ProSto.Martingales.ContinuousLocalCompactInputPaths
import ProSto.Martingales.ContinuousLocalCompactOscillation
import ProSto.Martingales.ContinuousLocalEventProbabilityLimit

/-! Actual measurable compact oscillation events, with probabilities derived
to vanish and simultaneous control of arbitrary original path times. The
ambient lift is used for measurability, not as a raw adapted replacement. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
noncomputable section

def continuousLocal_compactOscillationEvent {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (M : ℝ≥0 → Ω → ℝ) (hc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω))
    (T : ℝ≥0) (ε : ℝ) (n : ℕ) : Set Ω :=
  {ω | ε < continuousLocal_compactOscillation T (1/(2 : ℝ)^n)
    (continuousLocal_compactInputPath P M hc T ω)}

lemma continuousLocal_compactOscillationEvent_measurable {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (M : ℝ≥0 → Ω → ℝ) (hm : ∀ t, Measurable (M t))
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) (T : ℝ≥0) (ε : ℝ) (n : ℕ) :
    MeasurableSet (continuousLocal_compactOscillationEvent P M hc T ε n) :=
  measurableSet_lt measurable_const
    ((continuousLocal_compactOscillation_continuous T (1/(2 : ℝ)^n)).measurable.comp
      (continuousLocal_compactInputPath_measurable P M hm hc T))

theorem continuousLocal_compactOscillationEvent_probability_zero {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (M : ℝ≥0 → Ω → ℝ)
    (hm : ∀ t, Measurable (M t))
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) (T : ℝ≥0) (ε : ℝ) (hε : 0<ε) :
    Tendsto (fun n => P (continuousLocal_compactOscillationEvent P M hc T ε n)) atTop (𝓝 0) := by
  apply continuousLocal_event_probability_zero P _
    (continuousLocal_compactOscillationEvent_measurable P M hm hc T ε)
  apply Eventually.of_forall
  intro ω
  filter_upwards [continuousLocal_compactOscillation_vanishes T
    (continuousLocal_compactInputPath P M hc T ω) ε hε] with n hn
  exact not_lt_of_ge hn

lemma continuousLocal_compactOscillationEvent_controls {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (M : ℝ≥0 → Ω → ℝ)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) (T : ℝ≥0) (ε : ℝ) :
    ∀ᵐ ω ∂P, ∀ n : ℕ, ω ∉ continuousLocal_compactOscillationEvent P M hc T ε n →
      ∀ s t : Icc (0 : ℝ≥0) T, dist s t ≤ 1/(2 : ℝ)^n → |M s ω-M t ω| ≤ ε := by
  filter_upwards [continuousLocal_compactInputPath_ae P M hc T] with ω hω
  intro n hn s t hst
  rw [← hω s,← hω t]
  exact (continuousLocal_compactOscillation_controls T (1/(2 : ℝ)^n)
    (continuousLocal_compactInputPath P M hc T ω) s t hst).trans (le_of_not_gt hn)

end
end ProSto.Martingales
