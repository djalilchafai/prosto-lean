import Mathlib.Probability.Distributions.Uniform
import Mathlib.MeasureTheory.MeasurableSpace.Instances

/-! The two-urn particle configuration, its count and the update from a
uniformly selected particle, `ch-markov.tex` lines 531–535. -/

open MeasureTheory
open scoped ENNReal

namespace ProSto.Markov

/-- A configuration records the labels in urn A. Its complement records
urn B. The observed state is the cardinality in the range 0,…,d. -/
def ehrenfestCount {d : ℕ} (A : Finset (Fin d)) : Fin (d+1) :=
  ⟨A.card, Nat.lt_succ_of_le (Finset.card_le_univ A |>.trans_eq (Fintype.card_fin d))⟩

theorem ehrenfest_urn_partition {d : ℕ} (A : Finset (Fin d)) :
    Disjoint A Aᶜ ∧ A ∪ Aᶜ = Finset.univ ∧ Aᶜ.card = d - (ehrenfestCount A).val := by
  exact ⟨Finset.disjoint_left.mpr (fun i hi h => (Finset.mem_compl.mp h) hi),
    by simp, by simp [ehrenfestCount, Finset.card_compl]⟩

/-- Exactly the selected particle moves to the other urn. -/
def ehrenfestMove {d : ℕ} (A : Finset (Fin d)) (i : Fin d) : Finset (Fin d) :=
  if i ∈ A then A.erase i else insert i A

theorem ehrenfestMove_membership {d : ℕ} (A : Finset (Fin d)) (i j : Fin d) :
    j ∈ ehrenfestMove A i ↔ if j = i then i ∉ A else j ∈ A := by
  by_cases hi : i ∈ A <;> by_cases hj : j = i <;> simp [ehrenfestMove, hi, hj]

theorem ehrenfestMove_count {d : ℕ} (A : Finset (Fin d)) (i : Fin d) :
    (ehrenfestCount (ehrenfestMove A i)).val =
      if i ∈ A then (ehrenfestCount A).val - 1 else (ehrenfestCount A).val + 1 := by
  by_cases hi : i ∈ A <;> simp [ehrenfestCount, ehrenfestMove, hi, Finset.card_erase_of_mem]

/-- The exact row of the observed count. The formula counts contributions
from labels in A and labels in B, so boundary outcomes have the right mass. -/
noncomputable def ehrenfestCountEntry {d : ℕ} (x y : Fin (d+1)) : ℝ≥0∞ :=
  ((if x.val - 1 = y.val then (x.val : ℝ≥0∞) else 0) +
    (if x.val + 1 = y.val then ((d - x.val : ℕ) : ℝ≥0∞) else 0)) / d

theorem ehrenfest_uniform_particle_count_law {d : ℕ} [NeZero d] (A : Finset (Fin d))
    (y : Fin (d+1)) :
    (Measure.uniformOfFinset (Finset.univ : Finset (Fin d))).map (fun i => ehrenfestCount (ehrenfestMove A i)) {y} =
      ehrenfestCountEntry (ehrenfestCount A) y := by
  let μ := Measure.uniformOfFinset (Finset.univ : Finset (Fin d))
  have hmass (s : Finset (Fin d)) : μ (s : Set (Fin d)) = (s.card : ℝ≥0∞) / d := by
    classical
    rw [show μ = Measure.uniformOfFinset (Finset.univ : Finset (Fin d)) from rfl,
      Measure.uniformOfFinset_apply]
    simp
  have he : (fun i => ehrenfestCount (ehrenfestMove A i)) ⁻¹' {y} =
      (if (ehrenfestCount A).val - 1 = y.val then (A : Set (Fin d)) else ∅) ∪
      (if (ehrenfestCount A).val + 1 = y.val then ((Aᶜ : Finset (Fin d)) : Set (Fin d)) else ∅) := by
    ext i
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Fin.ext_iff, ehrenfestMove_count]
    by_cases h : i ∈ A <;> split_ifs <;> simp_all
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _), he]
  change μ _ = _
  unfold ehrenfestCountEntry
  split_ifs <;> first | omega | simp only [Set.empty_union, Set.union_empty, measure_empty,
    hmass, Finset.card_compl, Fintype.card_fin, ehrenfestCount, zero_add, add_zero, ENNReal.zero_div]

end ProSto.Markov
