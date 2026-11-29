import ProSto.Basics.StableLevyCadlagIncrementLaws
import ProSto.Basics.StableLevyCadlagScalarIncrementLaws
import ProSto.Basics.StableLevyFiniteDimensionalFamily

/-! Actual finite observation laws of the measurable càdlàg process at
arbitrary real times. The initial zero and increment-vector law are
proved from the construction, with no position-law contract as premise. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

theorem stableLevyCadlagProcess_ordered_value_law (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (u : ℕ → ℝ≥0) (hu0 : u 0 = 0) (hu : DenseRange u) {k : ℕ}
    (v : Fin (k+1) → ℝ≥0) (hv : Monotone v) (hv0 : v 0 = 0) :
    HasLaw (fun z : ℕ → ℝ => fun j : Fin (k+1) => stableLevyCadlagProcess α p hα hα2 hp0 hp1 u hu0 (v j) z)
      (stableLevyOrderedValueLaw α p hα hα2 hp0 hp1 v)
      (stableLevyCountableProcessLaw α p hα hα2 hp0 hp1 u : Measure (ℕ → ℝ)) := by
  let Y := stableLevyCadlagProcess α p hα hα2 hp0 hp1 u hu0
  have hi := stableLevyCadlagProcess_increment_vector_law α p hα hα2 hp0 hp1 u hu0 hu v hv
  have hφ : HasLaw (@stableLevyCumulativeVector k) (stableLevyOrderedValueLaw α p hα hα2 hp0 hp1 v)
      (stableLevyOrderedIncrementLaw α p hα hα2 hp0 hp1 v) :=
    ⟨(stableLevyCumulativeVector_continuous k).measurable.aemeasurable,rfl⟩
  apply (hφ.fun_comp hi).congr
  filter_upwards [stableLevyCadlagProcess_zero_ae α p hα hα2 hp0 hp1 u hu0 hu] with z hz
  change Y 0 z = 0 at hz
  funext j
  change Y (v j) z = stableLevyCumulativeVector (fun j : Fin k => Y (v j.succ) z-Y (v j.castSucc) z) j
  rw [stableLevyCumulativeVector_telescope (fun j => Y (v j) z),hv0,hz,sub_zero]

theorem stableLevyCadlagProcess_finite_observation_law {ι : Type*} [DecidableEq ι]
    (α p : ℝ) (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (u : ℕ → ℝ≥0) (hu0 : u 0 = 0) (hu : DenseRange u) (v : ι → ℝ≥0) (I : Finset ι) :
    HasLaw (fun z : ℕ → ℝ => fun j : I => stableLevyCadlagProcess α p hα hα2 hp0 hp1 u hu0 (v j.val) z)
      (stableLevyFiniteObservationLaw α p hα hα2 hp0 hp1 v I)
      (stableLevyCountableProcessLaw α p hα hα2 hp0 hp1 u : Measure (ℕ → ℝ)) := by
  have hv := stableLevyCadlagProcess_ordered_value_law α p hα hα2 hp0 hp1 u hu0 hu
    (stableLevyObservationSchedule I v) (stableLevyObservationSchedule_mono I v) (stableLevyObservationSchedule_zero I v)
  let q := fun x : Fin (stableLevyObservationCount I v+1) → ℝ => fun j : I => x (stableLevyObservationPosition I v j)
  have hq : HasLaw q (stableLevyFiniteObservationLaw α p hα hα2 hp0 hp1 v I)
      (stableLevyOrderedValueLaw α p hα hα2 hp0 hp1 (stableLevyObservationSchedule I v)) :=
    ⟨(by fun_prop : Measurable q).aemeasurable,rfl⟩
  have hh := hq.fun_comp hv
  have he : (fun z : ℕ → ℝ => q (fun j => stableLevyCadlagProcess α p hα hα2 hp0 hp1 u hu0
      (stableLevyObservationSchedule I v j) z)) =
      fun z : ℕ → ℝ => fun j : I => stableLevyCadlagProcess α p hα hα2 hp0 hp1 u hu0 (v j.val) z := by
    funext z j
    change stableLevyCadlagProcess α p hα hα2 hp0 hp1 u hu0
      (stableLevyObservationSchedule I v (stableLevyObservationPosition I v j)) z = _
    rw [stableLevyObservationPosition_time]
  rw [he] at hh
  exact hh

end ProSto.Basics
