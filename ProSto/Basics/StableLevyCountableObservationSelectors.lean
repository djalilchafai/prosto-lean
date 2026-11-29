import ProSto.Basics.StableLevyFiniteObservationSchedule

/-! Canonical actual countable-coordinate representatives of every sorted
observation time. Equal times use exactly the same representative, so
nested grid identities require no raw filtration or common-null-set claim. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

def stableLevyCountableTimeRepresentative (u : ℕ → ℝ≥0) (t : Set.range u) : ℕ :=
  Nat.find t.property

theorem stableLevyCountableTimeRepresentative_time (u : ℕ → ℝ≥0) (t : Set.range u) :
    u (stableLevyCountableTimeRepresentative u t) = t.val := Nat.find_spec t.property

theorem stableLevyObservationSchedule_in_range (u : ℕ → ℝ≥0) (hu0 : u 0 = 0)
    (I : Finset ℕ) (j : Fin (stableLevyObservationCount I u+1)) :
    stableLevyObservationSchedule I u j ∈ Set.range u := by
  have hj := (stableLevyObservationOrder I u j).property
  change stableLevyObservationSchedule I u j ∈ insert 0 (I.image u) at hj
  rcases Finset.mem_insert.mp hj with hzero | himage
  · exact ⟨0,hu0.trans hzero.symm⟩
  · rcases Finset.mem_image.mp himage with ⟨i,hi,he⟩
    exact ⟨i,he⟩

def stableLevyCountableObservationSelector (u : ℕ → ℝ≥0) (hu0 : u 0 = 0)
    (I : Finset ℕ) (j : Fin (stableLevyObservationCount I u+1)) : ℕ :=
  stableLevyCountableTimeRepresentative u
    ⟨stableLevyObservationSchedule I u j,stableLevyObservationSchedule_in_range u hu0 I j⟩

theorem stableLevyCountableObservationSelector_time (u : ℕ → ℝ≥0) (hu0 : u 0 = 0)
    (I : Finset ℕ) (j : Fin (stableLevyObservationCount I u+1)) :
    u (stableLevyCountableObservationSelector u hu0 I j) = stableLevyObservationSchedule I u j :=
  stableLevyCountableTimeRepresentative_time u _

theorem stableLevyCountableObservationSelector_refinement (u : ℕ → ℝ≥0) (hu0 : u 0 = 0)
    (I J : Finset ℕ) (hJI : J ⊆ I) (j : Fin (stableLevyObservationCount J u+1)) :
    stableLevyCountableObservationSelector u hu0 I (stableLevyObservationRefinement I J hJI u j) =
      stableLevyCountableObservationSelector u hu0 J j := by
  unfold stableLevyCountableObservationSelector
  apply congrArg (stableLevyCountableTimeRepresentative u)
  apply Subtype.ext
  exact stableLevyObservationRefinement_time I J hJI u j

end ProSto.Basics
