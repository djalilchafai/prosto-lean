import ProSto.Basics.StableLevyOrderedRefinement
import Mathlib.Data.Finset.Sort

/-! Canonical finite observation schedules, inserting time zero and
sorting the actual observed times. Repeated observations are retained by
their coordinate positions, while the sorted time set is unique. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

def stableLevyObservationSet {ι : Type*} [DecidableEq ι] (I : Finset ι) (u : ι → ℝ≥0) : Finset ℝ≥0 :=
  insert 0 (I.image u)

theorem stableLevyObservationSet_zero {ι : Type*} [DecidableEq ι] (I : Finset ι) (u : ι → ℝ≥0) :
    0 ∈ stableLevyObservationSet I u := Finset.mem_insert_self _ _

theorem stableLevyObservationSet_card_pos {ι : Type*} [DecidableEq ι] (I : Finset ι) (u : ι → ℝ≥0) :
    0 < (stableLevyObservationSet I u).card :=
  Finset.card_pos.mpr ⟨0,stableLevyObservationSet_zero I u⟩

def stableLevyObservationCount {ι : Type*} [DecidableEq ι] (I : Finset ι) (u : ι → ℝ≥0) : ℕ :=
  (stableLevyObservationSet I u).card-1

def stableLevyObservationOrder {ι : Type*} [DecidableEq ι] (I : Finset ι) (u : ι → ℝ≥0) :
    Fin (stableLevyObservationCount I u+1) ≃o stableLevyObservationSet I u :=
  (stableLevyObservationSet I u).orderIsoOfFin (by
    have hh := stableLevyObservationSet_card_pos I u
    unfold stableLevyObservationCount
    omega)

def stableLevyObservationSchedule {ι : Type*} [DecidableEq ι] (I : Finset ι) (u : ι → ℝ≥0)
    (j : Fin (stableLevyObservationCount I u+1)) : ℝ≥0 := (stableLevyObservationOrder I u j).val

theorem stableLevyObservationSchedule_mono {ι : Type*} [DecidableEq ι] (I : Finset ι) (u : ι → ℝ≥0) :
    Monotone (stableLevyObservationSchedule I u) := (stableLevyObservationOrder I u).monotone

theorem stableLevyObservationSchedule_zero {ι : Type*} [DecidableEq ι] (I : Finset ι) (u : ι → ℝ≥0) :
    stableLevyObservationSchedule I u 0 = 0 := by
  let z : stableLevyObservationSet I u := ⟨0,stableLevyObservationSet_zero I u⟩
  have hh := (stableLevyObservationOrder I u).monotone
    (Fin.zero_le ((stableLevyObservationOrder I u).symm z))
  apply le_antisymm
  · rw [OrderIso.apply_symm_apply] at hh
    change stableLevyObservationSchedule I u 0 ≤ (0 : ℝ≥0) at hh
    exact hh
  · exact bot_le

def stableLevyObservationPosition {ι : Type*} [DecidableEq ι] (I : Finset ι) (u : ι → ℝ≥0)
    (i : I) : Fin (stableLevyObservationCount I u+1) :=
  (stableLevyObservationOrder I u).symm ⟨u i.val,Finset.mem_insert_of_mem
    (Finset.mem_image.mpr ⟨i.val,i.property,rfl⟩)⟩

theorem stableLevyObservationPosition_time {ι : Type*} [DecidableEq ι] (I : Finset ι) (u : ι → ℝ≥0)
    (i : I) : stableLevyObservationSchedule I u (stableLevyObservationPosition I u i) = u i.val := by
  exact congrArg Subtype.val ((stableLevyObservationOrder I u).apply_symm_apply _)

theorem stableLevyObservationSet_mono {ι : Type*} [DecidableEq ι] (I J : Finset ι) (hJI : J ⊆ I)
    (u : ι → ℝ≥0) : stableLevyObservationSet J u ⊆ stableLevyObservationSet I u := by
  apply Finset.insert_subset_insert
  exact Finset.image_subset_image hJI

def stableLevyObservationRefinement {ι : Type*} [DecidableEq ι] (I J : Finset ι) (hJI : J ⊆ I)
    (u : ι → ℝ≥0) (j : Fin (stableLevyObservationCount J u+1)) :
    Fin (stableLevyObservationCount I u+1) :=
  (stableLevyObservationOrder I u).symm ⟨stableLevyObservationSchedule J u j,
    stableLevyObservationSet_mono I J hJI u (stableLevyObservationOrder J u j).property⟩

theorem stableLevyObservationRefinement_time {ι : Type*} [DecidableEq ι] (I J : Finset ι)
    (hJI : J ⊆ I) (u : ι → ℝ≥0) (j : Fin (stableLevyObservationCount J u+1)) :
    stableLevyObservationSchedule I u (stableLevyObservationRefinement I J hJI u j) =
      stableLevyObservationSchedule J u j := by
  exact congrArg Subtype.val ((stableLevyObservationOrder I u).apply_symm_apply _)

theorem stableLevyObservationRefinement_mono {ι : Type*} [DecidableEq ι] (I J : Finset ι)
    (hJI : J ⊆ I) (u : ι → ℝ≥0) : Monotone (stableLevyObservationRefinement I J hJI u) := by
  intro a b hab
  apply (stableLevyObservationOrder I u).symm.monotone
  exact stableLevyObservationSchedule_mono J u hab

theorem stableLevyObservationRefinement_zero {ι : Type*} [DecidableEq ι] (I J : Finset ι)
    (hJI : J ⊆ I) (u : ι → ℝ≥0) : stableLevyObservationRefinement I J hJI u 0 = 0 := by
  apply (stableLevyObservationOrder I u).injective
  apply Subtype.ext
  change stableLevyObservationSchedule I u (stableLevyObservationRefinement I J hJI u 0) =
    stableLevyObservationSchedule I u 0
  rw [stableLevyObservationRefinement_time,stableLevyObservationSchedule_zero,stableLevyObservationSchedule_zero]

theorem stableLevyObservationPosition_refinement {ι : Type*} [DecidableEq ι] (I J : Finset ι)
    (hJI : J ⊆ I) (u : ι → ℝ≥0) (j : J) :
    stableLevyObservationPosition I u ⟨j.val,hJI j.property⟩ =
      stableLevyObservationRefinement I J hJI u (stableLevyObservationPosition J u j) := by
  apply (stableLevyObservationOrder I u).injective
  apply Subtype.ext
  change stableLevyObservationSchedule I u (stableLevyObservationPosition I u _) =
    stableLevyObservationSchedule I u (stableLevyObservationRefinement I J hJI u _)
  rw [stableLevyObservationRefinement_time,stableLevyObservationPosition_time,stableLevyObservationPosition_time]

end ProSto.Basics
