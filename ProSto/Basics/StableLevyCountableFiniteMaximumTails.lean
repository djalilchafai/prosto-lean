import ProSto.Basics.StableLevyFiniteObservationIncrementModel
import ProSto.Basics.StableLevyFiniteGridUniformMaximumTails
import ProSto.Basics.StableLevyCountableProcessModel

/-! Uniform actual finite-coordinate maximum tails for the constructed
countable process, transported from the derived stable finite-grid model. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

theorem stableLevy_countable_finite_maximum_tails (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (T : ℝ≥0) (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ (u : ℕ → ℝ≥0) (I : Finset ℕ), (∀ i ∈ I, u i ≤ T) →
      (stableLevyCountableProcessLaw α p hα hα2 hp0 hp1 u : Measure (ℕ → ℝ)).real
        {z : ℕ → ℝ | ∃ i : I, B < |z i.val|} ≤ ε := by
  obtain ⟨B,hB,hmax⟩ := stableLevy_finite_grid_uniform_maximum_tails α p hα hα2 hp0 hp1 T ε hε
  refine ⟨B,hB,fun u I hIT => ?_⟩
  let k := stableLevyObservationCount I u
  let v := stableLevyObservationSchedule I u
  let C := stableLevyIndependentIncrementSequenceLaw α p hα hα2 hp0 hp1 (stableLevyFiniteGridDuration v)
  let Q : Measure (ℕ → ℝ) := stableLevyCountableProcessLaw α p hα hα2 hp0 hp1 u
  have hvT : v (Fin.last k) ≤ T := by
    have hh := (stableLevyObservationOrder I u (Fin.last k)).property
    change v (Fin.last k) ∈ insert 0 (I.image u) at hh
    rcases Finset.mem_insert.mp hh with hz | hh
    · rw [hz]
      exact bot_le
    · rcases Finset.mem_image.mp hh with ⟨i,hi,he⟩
      exact he ▸ hIT i hi
  have hobsC := stableLevy_finite_observation_increment_model α p hα hα2 hp0 hp1 u I
  have hobsQ : HasLaw (fun z : ℕ → ℝ => fun i : I => z i.val)
      (stableLevyFiniteObservationLaw α p hα hα2 hp0 hp1 u I) Q :=
    ⟨(by fun_prop : Measurable (fun z : ℕ → ℝ => fun i : I => z i.val)).aemeasurable,
      stableLevyCountableProcessLaw_projection α p hα hα2 hp0 hp1 u I⟩
  have hE : MeasurableSet {x : I → ℝ | ∃ i : I, B < |x i|} := by
    simp only [← Set.iUnion_ofPred]
    exact MeasurableSet.iUnion (fun i => measurableSet_lt measurable_const (measurable_pi_apply i).abs)
  have he := (hobsQ.measureReal_eq hE).trans (hobsC.measureReal_eq hE).symm
  change Q.real {z : ℕ → ℝ | ∃ i : I, B < |z i.val|} ≤ ε
  rw [he]
  apply (measureReal_mono (show {z : ℕ → ℝ | ∃ i : I, B <
      |stableLevyCumulativeVector (fun j : Fin k => z j.val) (stableLevyObservationPosition I u i)|} ⊆
      {z : ℕ → ℝ | ∃ j, j ≤ k ∧ B < |stableLevyPartialSum (fun i (z : ℕ → ℝ) => z i) j z|} from ?_)).trans
    (hmax k v (stableLevyObservationSchedule_mono I u) hvT k)
  intro z hz
  rcases hz with ⟨i,hi⟩
  refine ⟨(stableLevyObservationPosition I u i).val,Nat.le_of_lt_succ (stableLevyObservationPosition I u i).isLt,?_⟩
  rw [stableLevyCumulativeVector_prefix_sum] at hi
  exact hi

end ProSto.Basics
