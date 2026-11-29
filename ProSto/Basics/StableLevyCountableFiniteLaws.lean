import ProSto.Basics.StableLevyCountableProcessModel

/-! Actual ordered finite-dimensional and increment laws of the
constructed countable process. Repeated indices/times are permitted. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

theorem stableLevyFiniteObservationLaw_ordered_selection {ι : Type*} [DecidableEq ι]
    (α p : ℝ) (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (u : ι → ℝ≥0) (I : Finset ι) {k : ℕ} (s : Fin (k+1) → ι)
    (hs : ∀ j, s j ∈ I) (hu : Monotone (u ∘ s)) (hu0 : u (s 0) = 0) :
    (stableLevyFiniteObservationLaw α p hα hα2 hp0 hp1 u I).map
      (fun x => fun j => x ⟨s j,hs j⟩) =
        stableLevyOrderedValueLaw α p hα hα2 hp0 hp1 (u ∘ s) := by
  let r : Fin (k+1) → Fin (stableLevyObservationCount I u+1) :=
    fun j => stableLevyObservationPosition I u ⟨s j,hs j⟩
  have hr : Monotone r := by
    intro a b hab
    apply (stableLevyObservationOrder I u).symm.monotone
    exact hu hab
  have hr0 : r 0 = 0 := by
    apply (stableLevyObservationOrder I u).injective
    apply Subtype.ext
    change stableLevyObservationSchedule I u (r 0) = stableLevyObservationSchedule I u 0
    rw [stableLevyObservationSchedule_zero]
    exact (stableLevyObservationPosition_time I u ⟨s 0,hs 0⟩).trans hu0
  have ht : stableLevyObservationSchedule I u ∘ r = u ∘ s := by
    funext j
    exact stableLevyObservationPosition_time I u ⟨s j,hs j⟩
  have hh := stableLevyOrderedValueLaw_refinement α p hα hα2 hp0 hp1
    (stableLevyObservationSchedule I u) (stableLevyObservationSchedule_mono I u) r hr hr0
  rw [ht] at hh
  rw [stableLevyFiniteObservationLaw,Measure.map_map (by fun_prop) (by fun_prop)]
  exact hh

theorem stableLevyCountableProcessLaw_ordered_selection (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (u : ℕ → ℝ≥0) {k : ℕ} (s : Fin (k+1) → ℕ)
    (hu : Monotone (u ∘ s)) (hu0 : u (s 0) = 0) :
    (stableLevyCountableProcessLaw α p hα hα2 hp0 hp1 u : Measure (ℕ → ℝ)).map
      (fun x => fun j => x (s j)) = stableLevyOrderedValueLaw α p hα hα2 hp0 hp1 (u ∘ s) := by
  let I := Finset.univ.image s
  have hs (j : Fin (k+1)) : s j ∈ I := Finset.mem_image.mpr ⟨j,Finset.mem_univ j,rfl⟩
  have hp := stableLevyCountableProcessLaw_projection α p hα hα2 hp0 hp1 u I
  have hh := congrArg (fun Q : Measure (I → ℝ) => Q.map (fun x => fun j => x ⟨s j,hs j⟩)) hp
  rw [Measure.map_map (by fun_prop) (measurable_pi_iff.mpr (fun i => measurable_pi_apply i.val)),
    stableLevyFiniteObservationLaw_ordered_selection α p hα hα2 hp0 hp1 u I s hs hu hu0] at hh
  exact hh

theorem stableLevyCountableProcessLaw_increment_vector (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (u : ℕ → ℝ≥0) {k : ℕ} (s : Fin (k+1) → ℕ)
    (hu : Monotone (u ∘ s)) (hu0 : u (s 0) = 0) :
    (stableLevyCountableProcessLaw α p hα hα2 hp0 hp1 u : Measure (ℕ → ℝ)).map
      (fun x => fun j : Fin k => x (s j.succ)-x (s j.castSucc)) =
        stableLevyOrderedIncrementLaw α p hα hα2 hp0 hp1 (u ∘ s) := by
  have hp := stableLevyCountableProcessLaw_ordered_selection α p hα hα2 hp0 hp1 u s hu hu0
  have hh := congrArg (fun Q : Measure (Fin (k+1) → ℝ) => Q.map
    (fun x => fun j : Fin k => x j.succ-x j.castSucc)) hp
  rw [Measure.map_map (by fun_prop) (by fun_prop),
    stableLevyOrderedValueLaw_increment_vector] at hh
  exact hh

set_option maxHeartbeats 800000 in
theorem stableLevyCountableProcessLaw_increment_independent (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (u : ℕ → ℝ≥0) {k : ℕ} (s : Fin (k+1) → ℕ)
    (hu : Monotone (u ∘ s)) (hu0 : u (s 0) = 0) :
    iIndepFun (fun j : Fin k => fun x : ℕ → ℝ => x (s j.succ)-x (s j.castSucc))
      (stableLevyCountableProcessLaw α p hα hα2 hp0 hp1 u : Measure (ℕ → ℝ)) := by
  let P : Measure (ℕ → ℝ) := stableLevyCountableProcessLaw α p hα hα2 hp0 hp1 u
  let Q := stableLevyOrderedIncrementLaw α p hα hα2 hp0 hp1 (u ∘ s)
  let T := fun x : ℕ → ℝ => fun j : Fin k => x (s j.succ)-x (s j.castSucc)
  have hT : MeasurePreserving T P Q :=
    ⟨by fun_prop,stableLevyCountableProcessLaw_increment_vector α p hα hα2 hp0 hp1 u s hu hu0⟩
  have hQ : iIndepFun (fun j : Fin k => fun z : Fin k → ℝ => z j) Q := by
    change iIndepFun (fun j : Fin k => fun z : Fin k → ℝ => z j)
      (Measure.pi (fun j : Fin k => stableLevyProcessMarginal α p hα hα2 hp0 hp1
        ((u ∘ s) j.succ-(u ∘ s) j.castSucc)))
    exact iIndepFun_pi (fun _ => measurable_id.aemeasurable)
  exact stableLevy_independence_pullback P Q T hT (fun j (z : Fin k → ℝ) => z j)
    (fun j => measurable_pi_apply j) hQ

end ProSto.Basics
