import ProSto.Basics.StableLevyFiniteGridStoppedSums
import ProSto.Basics.StableLevyFiniteDimensionalFamily

/-! Every actual finite observation law is realized by the explicit
independent-increment model on its sorted schedule, including repeated
times, the artificial zero point, and empty observation sets. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

theorem stableLevy_finite_observation_increment_model {ι : Type*} [DecidableEq ι]
    (α p : ℝ) (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (u : ι → ℝ≥0) (I : Finset ι) :
    HasLaw (fun z : ℕ → ℝ => fun i : I =>
      stableLevyCumulativeVector (fun j : Fin (stableLevyObservationCount I u) => z j.val)
        (stableLevyObservationPosition I u i))
      (stableLevyFiniteObservationLaw α p hα hα2 hp0 hp1 u I)
      (stableLevyIndependentIncrementSequenceLaw α p hα hα2 hp0 hp1
        (stableLevyFiniteGridDuration (stableLevyObservationSchedule I u))) := by
  have hv := stableLevy_finite_grid_value_model α p hα hα2 hp0 hp1 (stableLevyObservationSchedule I u)
  let q := fun z : Fin (stableLevyObservationCount I u+1) → ℝ =>
    fun i : I => z (stableLevyObservationPosition I u i)
  have hq : HasLaw q (stableLevyFiniteObservationLaw α p hα hα2 hp0 hp1 u I)
      (stableLevyOrderedValueLaw α p hα hα2 hp0 hp1 (stableLevyObservationSchedule I u)) :=
    ⟨(by fun_prop : Measurable q).aemeasurable,rfl⟩
  exact hq.fun_comp hv

end ProSto.Basics
