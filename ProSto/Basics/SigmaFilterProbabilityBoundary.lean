import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Order.Filter.CountableInter
import Mathlib.Order.Filter.Cocardinal

/-! Prerequisite for an actual arbitrary-target simulation boundary.
A proper sigma-filter defines a zero/one probability measure on its small-or-large
sigma algebra. This stage alone does not assert an unsimulable target model. -/
open MeasureTheory Filter Set
open scoped ENNReal
attribute [local instance] Classical.propDecidable
noncomputable section
namespace ProSto.Basics

@[instance_reducible]
def sigmaFilterMeasurableSpace {E : Type*} (F : Filter E)
    [CountableInterFilter F] : MeasurableSpace E where
  MeasurableSet' s := s ∈ F ∨ sᶜ ∈ F
  measurableSet_empty := Or.inr (by simp)
  measurableSet_compl s hs := by simpa [or_comm] using hs
  measurableSet_iUnion s hs := by
    by_cases h : ∃ n, s n ∈ F
    · obtain ⟨n,hn⟩ := h
      exact Or.inl (mem_of_superset hn (subset_iUnion s n))
    · right
      have hall : ∀ n, (s n)ᶜ ∈ F := by
        intro n
        exact (hs n).resolve_left (fun hn => h ⟨n,hn⟩)
      simpa only [compl_iUnion] using countable_iInter_mem.mpr hall

variable {E : Type*} (F : Filter E) [CountableInterFilter F] [F.NeBot]

private theorem sigmaFilter_disjoint_not_large {s t : Set E}
    (hs : s ∈ F) (hd : Disjoint s t) : t ∉ F := by
  intro ht
  have h := inter_mem hs ht
  rw [Set.disjoint_iff_inter_eq_empty.mp hd] at h
  exact empty_notMem F h

private theorem sigmaFilter_union_large_iff (s : ℕ → Set E)
    (hs : ∀ n, @MeasurableSet E (sigmaFilterMeasurableSpace F) (s n)) :
    (⋃ n, s n) ∈ F ↔ ∃ n, s n ∈ F := by
  constructor
  · intro h
    by_contra hn
    have hall : ∀ n, (s n)ᶜ ∈ F := by
      intro n
      exact (hs n).resolve_left (fun hh => hn ⟨n,hh⟩)
    have hc : (⋃ n, s n)ᶜ ∈ F := by
      simpa only [compl_iUnion] using countable_iInter_mem.mpr hall
    exact (sigmaFilter_disjoint_not_large F h disjoint_compl_right) hc
  · rintro ⟨n,hn⟩
    exact mem_of_superset hn (subset_iUnion s n)

def sigmaFilterProbability : @Measure E (sigmaFilterMeasurableSpace F) := by
  letI := sigmaFilterMeasurableSpace F
  apply Measure.ofMeasurable (fun s _ => if s ∈ F then 1 else 0)
  · simp
  · intro s hs hd
    by_cases h : ∃ n, s n ∈ F
    · obtain ⟨n,hn⟩ := h
      have hu : (⋃ k, s k) ∈ F := mem_of_superset hn (subset_iUnion s n)
      rw [ite_eq_left hu, tsum_eq_single n]
      · simp [hn]
      · intro k hk
        exact ite_eq_right (sigmaFilter_disjoint_not_large F hn (hd hk.symm))
    · have hu : (⋃ k, s k) ∉ F := fun hu => h ((sigmaFilter_union_large_iff F s hs).mp hu)
      simp only [ite_eq_right hu]
      have hz : ∀ n, (if s n ∈ F then (1 : ℝ≥0∞) else 0) = 0 := by
        intro n
        exact ite_eq_right (fun hn => h ⟨n,hn⟩)
      simp only [hz, tsum_zero]

theorem sigmaFilterProbability_apply (s : Set E)
    (hs : @MeasurableSet E (sigmaFilterMeasurableSpace F) s) :
    sigmaFilterProbability F s = if s ∈ F then 1 else 0 := by
  let := sigmaFilterMeasurableSpace F
  exact Measure.ofMeasurable_apply s hs

instance sigmaFilterProbability_probability :
    @IsProbabilityMeasure E (sigmaFilterMeasurableSpace F) (sigmaFilterProbability F) where
  measure_univ := by
    let := sigmaFilterMeasurableSpace F
    rw [sigmaFilterProbability_apply F univ MeasurableSet.univ]
    simp

end ProSto.Basics
