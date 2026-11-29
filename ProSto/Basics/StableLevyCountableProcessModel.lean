import ProSto.Basics.StableLevyFiniteDimensionalFamily
import ProSto.Basics.StableLevyCountableProjectiveLimit

/-! Actual countable-coordinate stable process model. All finite laws and
coordinate marginals are derived from the stable semigroup, with no
supplied process-law or reconstruction contract. Càdlàg extension and the
functional original-walk limit remain separate obligations. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

theorem stableLevyFiniteObservationLaw_eval {ι : Type*} [DecidableEq ι] (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (u : ι → ℝ≥0) (I : Finset ι) (i : I) :
    (stableLevyFiniteObservationLaw α p hα hα2 hp0 hp1 u I).map (fun x => x i) =
      stableLevyProcessMarginal α p hα hα2 hp0 hp1 (u i.val) := by
  rw [stableLevyFiniteObservationLaw,Measure.map_map (measurable_pi_apply i) (by fun_prop)]
  have he : (fun x : I → ℝ => x i) ∘
      (fun x : Fin (stableLevyObservationCount I u+1) → ℝ => fun j => x (stableLevyObservationPosition I u j)) =
        fun x => x (stableLevyObservationPosition I u i) := rfl
  rw [he,stableLevyOrderedValueLaw_eval α p hα hα2 hp0 hp1 _
    (stableLevyObservationSchedule_mono I u),stableLevyObservationPosition_time,
    stableLevyObservationSchedule_zero,tsub_zero]

def stableLevyCountableProcessLaw (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (u : ℕ → ℝ≥0) :
    ProbabilityMeasure (ℕ → ℝ) :=
  stableLevyCountableProjectiveLimit
    (stableLevyFiniteObservationProbability α p hα hα2 hp0 hp1 u)
    (stableLevyFiniteObservationLaw_projective α p hα hα2 hp0 hp1 u)

theorem stableLevyCountableProcessLaw_projection (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (u : ℕ → ℝ≥0) (I : Finset ℕ) :
    (stableLevyCountableProcessLaw α p hα hα2 hp0 hp1 u : Measure (ℕ → ℝ)).map I.restrict =
      stableLevyFiniteObservationLaw α p hα hα2 hp0 hp1 u I :=
  stableLevyCountableProjectiveLimit_projection _ _ I

theorem stableLevyCountableProcessLaw_eval (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (u : ℕ → ℝ≥0) (i : ℕ) :
    HasLaw (fun x : ℕ → ℝ => x i) (stableLevyProcessMarginal α p hα hα2 hp0 hp1 (u i))
      (stableLevyCountableProcessLaw α p hα hα2 hp0 hp1 u : Measure (ℕ → ℝ)) := by
  refine ⟨(measurable_pi_apply i).aemeasurable,?_⟩
  let j : ({i} : Finset ℕ) := ⟨i,Finset.mem_singleton_self i⟩
  have hp := stableLevyCountableProcessLaw_projection α p hα hα2 hp0 hp1 u {i}
  have hh := congrArg (fun Q : Measure (({i} : Finset ℕ) → ℝ) => Q.map (fun x => x j)) hp
  change (Measure.map (fun x => x j) (Measure.map (fun x : ℕ → ℝ => fun k : ({i} : Finset ℕ) => x k.val) _)) = _ at hh
  rw [Measure.map_map (f := fun x : ℕ → ℝ => fun k : ({i} : Finset ℕ) => x k.val) (g := fun x : ({i} : Finset ℕ) → ℝ => x j) (measurable_pi_apply j) (measurable_pi_iff.mpr (fun k => measurable_pi_apply k.val)),
    stableLevyFiniteObservationLaw_eval] at hh
  exact hh

end ProSto.Basics
