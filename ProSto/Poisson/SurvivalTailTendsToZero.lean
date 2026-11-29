import Mathlib

/-!
# Survival tails vanish at infinity

Source: `ch-poisson.tex`, proof of Lemma `expmem`, end of the argument around
lines 178–185. The course uses that a probability law has vanishing tails to
exclude the constant survival function and later to ensure that the geometric
base is strictly less than one. This module proves the tail limit directly
from continuity from above for measures.

No nonnegative-support hypothesis is needed for this tail limit; it holds for
every probability measure on `ℝ`. -/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace ProSto.Poisson.SurvivalTailTendsToZero

/-- The measure of the integer upper tails tends to zero by continuity from
above: the sets decrease and their intersection is empty. -/
theorem integer_survival_tends_to_zero
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Filter.Tendsto (fun n : ℕ => μ (Ioi (n : ℝ))) atTop (𝓝 0) := by
  let tails : ℕ → Set ℝ := fun n => Ioi (n : ℝ)
  have tails_measurable : ∀ n, NullMeasurableSet (tails n) μ := by
    intro n
    exact (measurableSet_Ioi : MeasurableSet (Ioi (n : ℝ))).nullMeasurableSet
  have tails_antitone : Antitone tails := by
    intro m n hmn x hx
    change (n : ℝ) < x at hx
    change (m : ℝ) < x
    exact lt_of_le_of_lt (Nat.cast_le.mpr hmn) hx
  have tails_intersection_empty : (⋂ n : ℕ, tails n) = ∅ := by
    ext x
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, tails, Set.mem_Ioi]
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := exists_nat_gt x
      exact (lt_irrefl x) (lt_trans hn (hx n))
    · intro hx
      exact False.elim hx
  have finite_first_tail : ∃ n, μ (tails n) ≠ ∞ := by
    exact ⟨0, measure_ne_top μ (tails 0)⟩
  have h_limit := tendsto_measure_iInter_atTop tails_measurable tails_antitone
    finite_first_tail
  convert h_limit using 1
  · funext n
    rfl
  · rw [tails_intersection_empty, measure_empty]

/-- For an arbitrary real threshold, its tail is bounded by the tail at its
integer floor. Composing the integer limit with `Nat.floor` and squeezing
proves vanishing of all real upper tails. -/
theorem survival_tends_to_zero
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Filter.Tendsto (fun t : ℝ => μ (Ioi t)) atTop (𝓝 0) := by
  have h_floor := integer_survival_tends_to_zero μ
  have h_floor_comp :
      Filter.Tendsto (fun t : ℝ => μ (Ioi ((Nat.floor t : ℕ) : ℝ)))
        atTop (𝓝 0) := by
    change Filter.Tendsto
      ((fun n : ℕ => μ (Ioi (n : ℝ))) ∘ Nat.floor) atTop (𝓝 0)
    exact h_floor.comp tendsto_nat_floor_atTop
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds h_floor_comp
  · exact Filter.Eventually.of_forall fun t => bot_le
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    apply measure_mono
    exact Ioi_subset_Ioi (Nat.floor_le ht)

end ProSto.Poisson.SurvivalTailTendsToZero
