import ProSto.Basics.StableLevyCountableProcessModel

/-! Stationary difference laws of the actual ordered and countable stable
models. Neither independence nor a difference law is supplied as input. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal BigOperators
noncomputable section
namespace ProSto.Basics

theorem stableLevyOrderedValueLaw_sub {k : ℕ} (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (u : Fin (k+1) → ℝ≥0) (hu : Monotone u) (a b : Fin (k+1)) (hab : a ≤ b) :
    (stableLevyOrderedValueLaw α p hα hα2 hp0 hp1 u).map (fun x => x b-x a) =
      stableLevyProcessMarginal α p hα hα2 hp0 hp1 (u b-u a) := by
  let r : Fin k → ℝ≥0 := fun j => u j.succ-u j.castSucc
  have hi := stableLevyFiniteIncrementLaw_independent α p hα hα2 hp0 hp1 r
  have hl := stableLevy_independent_finset_sum_hasLaw
    (stableLevyOrderedIncrementLaw α p hα hα2 hp0 hp1 u) (fun j (x : Fin k → ℝ) => x j)
    (fun j => measurable_pi_apply j) hi α p hα hα2 hp0 hp1 r
    (stableLevyFiniteIncrementLaw_eval α p hα hα2 hp0 hp1 r) (stableLevyBlockIndices a b)
  have he : (∑ j ∈ stableLevyBlockIndices a b, r j) = u b-u a :=
    stableLevy_block_gap_sum u hu a b hab
  rw [he] at hl
  rw [stableLevyOrderedValueLaw,Measure.map_map (by fun_prop)
    (stableLevyCumulativeVector_continuous k).measurable]
  convert hl.map_eq using 1
  congr 1
  funext z
  exact (stableLevy_block_sum_eq_sub z a b hab).symm

theorem stableLevyFiniteObservationLaw_sub {ι : Type*} [DecidableEq ι] (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (u : ι → ℝ≥0) (I : Finset ι) (i j : I) (hij : u i.val ≤ u j.val) :
    (stableLevyFiniteObservationLaw α p hα hα2 hp0 hp1 u I).map (fun x => x j-x i) =
      stableLevyProcessMarginal α p hα hα2 hp0 hp1 (u j.val-u i.val) := by
  have hp : stableLevyObservationPosition I u i ≤ stableLevyObservationPosition I u j :=
    (stableLevyObservationOrder I u).symm.monotone hij
  rw [stableLevyFiniteObservationLaw,Measure.map_map (by fun_prop) (by fun_prop)]
  have hh := stableLevyOrderedValueLaw_sub α p hα hα2 hp0 hp1
    (stableLevyObservationSchedule I u) (stableLevyObservationSchedule_mono I u)
    (stableLevyObservationPosition I u i) (stableLevyObservationPosition I u j) hp
  simpa only [Function.comp_def,stableLevyObservationPosition_time] using hh

theorem stableLevyCountableProcessLaw_sub (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (u : ℕ → ℝ≥0) (i j : ℕ) (hij : u i ≤ u j) :
    HasLaw (fun x : ℕ → ℝ => x j-x i)
      (stableLevyProcessMarginal α p hα hα2 hp0 hp1 (u j-u i))
      (stableLevyCountableProcessLaw α p hα hα2 hp0 hp1 u : Measure (ℕ → ℝ)) := by
  refine ⟨(by fun_prop : Measurable (fun x : ℕ → ℝ => x j-x i)).aemeasurable,?_⟩
  let I : Finset ℕ := {i,j}
  let ii : I := ⟨i,by simp [I]⟩
  let jj : I := ⟨j,by simp [I]⟩
  have hp := stableLevyCountableProcessLaw_projection α p hα hα2 hp0 hp1 u I
  have hh := congrArg (fun Q : Measure (I → ℝ) => Q.map (fun x => x jj-x ii)) hp
  change (Measure.map (fun x : I → ℝ => x jj-x ii) (Measure.map (fun x : ℕ → ℝ => fun z : I => x z.val) _)) = _ at hh
  rw [Measure.map_map (f := fun x : ℕ → ℝ => fun z : I => x z.val) (g := fun x : I → ℝ => x jj-x ii)
    (by fun_prop) (by fun_prop),stableLevyFiniteObservationLaw_sub α p hα hα2 hp0 hp1 u I ii jj hij] at hh
  exact hh

end ProSto.Basics
