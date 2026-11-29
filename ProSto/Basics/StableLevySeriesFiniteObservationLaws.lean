import ProSto.Basics.StableLevySeriesProcessIncrementLaws
import ProSto.Basics.StableLevySeriesProcessScalarLaws
import ProSto.Basics.StableLevyFiniteDimensionalFamily

/-! Actual finite observation laws of the constructed independent-band
series process. They follow from its exact zero start and derived joint
increment laws; no value-law or process-law contract is assumed. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

theorem stableLevySeriesProcess_ordered_value_law (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {k : ℕ}
    (v : Fin (k+1) → ℝ≥0) (hv : Monotone v) (hv0 : v 0 = 0) :
    HasLaw (fun z : StableLevySeriesProcessSample => fun j : Fin (k+1) => stableLevySeriesProcess α p (v j) z)
      (stableLevyOrderedValueLaw α p hα hα2 hp0 hp1 v)
      (stableLevySeriesProcessInput α p : Measure StableLevySeriesProcessSample) := by
  let Y := stableLevySeriesProcess α p
  have hi := stableLevySeriesProcess_increment_vector_law α p hα hα2 hp0 hp1 v hv
  have hφ : HasLaw (@stableLevyCumulativeVector k) (stableLevyOrderedValueLaw α p hα hα2 hp0 hp1 v)
      (stableLevyOrderedIncrementLaw α p hα hα2 hp0 hp1 v) :=
    ⟨(stableLevyCumulativeVector_continuous k).measurable.aemeasurable,rfl⟩
  apply (hφ.fun_comp hi).congr
  filter_upwards [Eventually.of_forall (stableLevySeriesProcess_zero α p)] with z hz
  change Y 0 z = 0 at hz
  funext j
  change Y (v j) z = stableLevyCumulativeVector (fun j : Fin k => Y (v j.succ) z-Y (v j.castSucc) z) j
  rw [stableLevyCumulativeVector_telescope (fun j => Y (v j) z),hv0,hz,sub_zero]

theorem stableLevySeriesProcess_finite_observation_law {ι : Type*} [DecidableEq ι]
    (α p : ℝ) (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (v : ι → ℝ≥0) (I : Finset ι) :
    HasLaw (fun z : StableLevySeriesProcessSample => fun j : I => stableLevySeriesProcess α p (v j.val) z)
      (stableLevyFiniteObservationLaw α p hα hα2 hp0 hp1 v I)
      (stableLevySeriesProcessInput α p : Measure StableLevySeriesProcessSample) := by
  have hv := stableLevySeriesProcess_ordered_value_law α p hα hα2 hp0 hp1
    (stableLevyObservationSchedule I v) (stableLevyObservationSchedule_mono I v) (stableLevyObservationSchedule_zero I v)
  let q := fun x : Fin (stableLevyObservationCount I v+1) → ℝ => fun j : I => x (stableLevyObservationPosition I v j)
  have hq : HasLaw q (stableLevyFiniteObservationLaw α p hα hα2 hp0 hp1 v I)
      (stableLevyOrderedValueLaw α p hα hα2 hp0 hp1 (stableLevyObservationSchedule I v)) :=
    ⟨(by fun_prop : Measurable q).aemeasurable,rfl⟩
  have hh := hq.fun_comp hv
  have he : (fun z : StableLevySeriesProcessSample => q (fun j => stableLevySeriesProcess α p
      (stableLevyObservationSchedule I v j) z)) =
      fun z : StableLevySeriesProcessSample => fun j : I => stableLevySeriesProcess α p (v j.val) z := by
    funext z j
    change stableLevySeriesProcess α p
      (stableLevyObservationSchedule I v (stableLevyObservationPosition I v j)) z = _
    rw [stableLevyObservationPosition_time]
  rw [he] at hh
  exact hh

end ProSto.Basics
