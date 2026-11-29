import ProSto.Martingales.ContinuousLocalSourceDefinitions
import ProSto.Martingales.ContinuousLocalEventProbabilityLimit

/-! Actual escaping source stopping times exhaust every finite physical
horizon in probability. Finiteness of each stopping time is not assumed;
infinity is retained and the zero-horizon bad event is empty. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Martingales
noncomputable section

 theorem continuousLocal_localizer_bad_event_probability {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ}
    (L : SourceContinuousLocalizingSequence F P) (T : ℝ≥0) :
    Tendsto (fun n => P {ω | L.time n ω < (T : WithTop ℝ≥0)}) atTop (𝓝 0) := by
  apply continuousLocal_event_probability_zero P _
  · intro n
    exact F.le T _ ((L.stopping n).measurableSet_lt T)
  · filter_upwards [L.diverges_ae] with ω hω
    filter_upwards [hω T] with n hn
    exact not_lt_of_ge hn

end
end ProSto.Martingales
