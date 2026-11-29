import ProSto.Basics.StableLevyFiniteObservationSchedule
import Mathlib.MeasureTheory.Constructions.Projective

/-! Actual projective finite-dimensional stable laws on arbitrary indexed
observation times. Projectivity is derived from the ordered refinement
theorem, not assumed as a process construction contract. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

def stableLevyFiniteObservationLaw {ι : Type*} [DecidableEq ι] (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (u : ι → ℝ≥0) (I : Finset ι) :
    Measure (I → ℝ) :=
  (stableLevyOrderedValueLaw α p hα hα2 hp0 hp1 (stableLevyObservationSchedule I u)).map
    (fun x => fun i => x (stableLevyObservationPosition I u i))

instance stableLevyFiniteObservationLaw_probability {ι : Type*} [DecidableEq ι] (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (u : ι → ℝ≥0) (I : Finset ι) :
    IsProbabilityMeasure (stableLevyFiniteObservationLaw α p hα hα2 hp0 hp1 u I) := by
  unfold stableLevyFiniteObservationLaw
  infer_instance

def stableLevyFiniteObservationProbability {ι : Type*} [DecidableEq ι] (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (u : ι → ℝ≥0) (I : Finset ι) :
    ProbabilityMeasure (I → ℝ) := ⟨stableLevyFiniteObservationLaw α p hα hα2 hp0 hp1 u I,inferInstance⟩

theorem stableLevyFiniteObservationLaw_projective {ι : Type*} [DecidableEq ι] (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (u : ι → ℝ≥0) :
    IsProjectiveMeasureFamily (α := fun _ : ι => ℝ)
      (stableLevyFiniteObservationLaw α p hα hα2 hp0 hp1 u) := by
  intro I J hJI
  let r := stableLevyObservationRefinement I J hJI u
  let qI := fun (x : Fin (stableLevyObservationCount I u+1) → ℝ) =>
    fun i : I => x (stableLevyObservationPosition I u i)
  let qJ := fun (x : Fin (stableLevyObservationCount J u+1) → ℝ) =>
    fun j : J => x (stableLevyObservationPosition J u j)
  let select := fun (x : Fin (stableLevyObservationCount I u+1) → ℝ) => fun j => x (r j)
  have hs : stableLevyObservationSchedule I u ∘ r = stableLevyObservationSchedule J u := by
    funext j
    exact stableLevyObservationRefinement_time I J hJI u j
  have ho := stableLevyOrderedValueLaw_refinement α p hα hα2 hp0 hp1
    (stableLevyObservationSchedule I u) (stableLevyObservationSchedule_mono I u) r
    (stableLevyObservationRefinement_mono I J hJI u) (stableLevyObservationRefinement_zero I J hJI u)
  rw [hs] at ho
  have hh := congrArg (fun Q : Measure (Fin (stableLevyObservationCount J u+1) → ℝ) => Q.map qJ) ho
  have hqJ : Measurable qJ := measurable_pi_iff.mpr
    (fun j => measurable_pi_apply (stableLevyObservationPosition J u j))
  have hselect : Measurable select := measurable_pi_iff.mpr (fun j => measurable_pi_apply (r j))
  have hqI : Measurable qI := measurable_pi_iff.mpr
    (fun i => measurable_pi_apply (stableLevyObservationPosition I u i))
  rw [Measure.map_map hqJ hselect] at hh
  have he : qJ ∘ select =
      (fun (x : I → ℝ) (j : J) => x ⟨j.val,hJI j.property⟩) ∘ qI := by
    funext x j
    change x (r (stableLevyObservationPosition J u j)) =
      x (stableLevyObservationPosition I u ⟨j.val,hJI j.property⟩)
    rw [stableLevyObservationPosition_refinement]
  rw [he] at hh
  change (stableLevyOrderedValueLaw α p hα hα2 hp0 hp1 (stableLevyObservationSchedule J u)).map qJ =
    ((stableLevyOrderedValueLaw α p hα hα2 hp0 hp1 (stableLevyObservationSchedule I u)).map qI).map
      (fun (x : I → ℝ) (j : J) => x ⟨j.val,hJI j.property⟩)
  rw [Measure.map_map (by fun_prop) hqI]
  exact hh.symm

end ProSto.Basics
