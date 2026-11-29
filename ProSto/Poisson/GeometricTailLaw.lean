import Mathlib

/-!
# Identifying a geometric law from its tails

Source: `ch-poisson.tex`, Lemma `geomem`, proof lines 82–83. The course
concludes that a waiting-time tail `G n = q^n` gives the geometric law with
success parameter `1 - q`. After shifting waiting times `X : ℕ+` by one,
the tail `P(X > n)` is the `Ici n` tail of a measure on `ℕ`.

This module formalizes that tail-to-law inference. It derives `0 < q < 1` from
the probability-measure and positive-tail assumptions; its input is the tail
formula established by the preceding steps of the source proof.
-/

namespace ProSto.Poisson.GeometricTailLaw

open MeasureTheory Set ProbabilityTheory
open Filter Topology
open scoped ENNReal

/-- Strict positivity of all conditioning tails rules out a zero success
parameter. -/
private theorem parameter_positive_of_positive_tails
    (μ : Measure ℕ) (q : ℝ)
    (tail_formula : ∀ n : ℕ, μ (Ici n) = ENNReal.ofReal (q ^ n))
    (tail_ne_zero : μ (Ici 1) ≠ 0) : 0 < q := by
  have htail_pos : 0 < μ (Ici 1) := by
    exact lt_of_le_of_ne (bot_le : (0 : ℝ≥0∞) ≤ μ (Ici 1))
      (Ne.symm tail_ne_zero)
  rw [tail_formula 1, pow_one, ENNReal.ofReal_pos] at htail_pos
  exact htail_pos

/-- A probability measure on `ℕ` cannot have every tail equal to one. This is
the finiteness of the waiting time used to show that the failure probability
`q` is strictly below one. -/
private theorem parameter_lt_one_of_probability_tails
    (μ : Measure ℕ) [IsProbabilityMeasure μ] (q : ℝ)
    (tail_formula : ∀ n : ℕ, μ (Ici n) = ENNReal.ofReal (q ^ n)) : q < 1 := by
  have q_le_one : q ≤ 1 := by
    have hsubset : Ici 1 ⊆ (Set.univ : Set ℕ) := Set.subset_univ _
    have hle : μ (Ici 1) ≤ 1 := by
      have hle_univ := measure_mono (μ := μ) hsubset
      simpa using hle_univ
    rw [tail_formula 1, pow_one] at hle
    exact (ENNReal.ofReal_le_one).mp hle

  by_contra q_not_lt_one
  have q_eq_one : q = 1 := le_antisymm q_le_one (le_of_not_gt q_not_lt_one)

  have tails_tend_to_zero : Tendsto (μ ∘ fun n : ℕ => (Ici n : Set ℕ)) atTop (𝓝 0) := by
    have antitone_tails : Antitone (fun n : ℕ => (Ici n : Set ℕ)) :=
      fun _ _ h => Ici_subset_Ici.mpr h
    have finite_tail : ∃ n : ℕ, μ (Ici n) ≠ ⊤ :=
      ⟨0, measure_ne_top μ (Ici 0)⟩
    have h := tendsto_measure_iInter_atTop
      (μ := μ) (s := fun n : ℕ => (Ici n : Set ℕ))
      (fun _ => (measurableSet_Ici : MeasurableSet (Ici _)).nullMeasurableSet)
      antitone_tails finite_tail
    have tails_intersection_empty : (⋂ n : ℕ, (Ici n : Set ℕ)) = ∅ := by
      ext k
      simp only [mem_iInter, mem_Ici, mem_empty_iff_false]
      constructor
      · intro hall
        exact Nat.not_succ_le_self k (hall (k + 1))
      · intro h
        exact False.elim h
    simpa [tails_intersection_empty] using h

  have tails_constant_one : (fun n : ℕ => μ (Ici n)) = fun _ => (1 : ℝ≥0∞) := by
    funext n
    rw [tail_formula n, q_eq_one]
    simp
  have tails_tend_to_one : Tendsto (fun n : ℕ => μ (Ici n)) atTop (𝓝 1) := by
    rw [tails_constant_one]
    exact tendsto_const_nhds
  have zero_eq_one : (0 : ℝ≥0∞) = 1 := tendsto_nhds_unique tails_tend_to_zero tails_tend_to_one
  norm_num at zero_eq_one

/-- If every conditioning tail is positive, then the success parameter
`1 - G(1)` belongs to `(0,1)`. The hypotheses state precisely that the
conditional laws in the source are defined for every `n`. -/
theorem parameter_bounds_from_probability_tails
    (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (q : ℝ)
    (tail_formula : ∀ n : ℕ, μ (Ici n) = ENNReal.ofReal (q ^ n))
    (all_conditioning_tails_positive : ∀ n : ℕ, μ (Ici n) ≠ 0) :
    0 < q ∧ q < 1 := by
  constructor
  · exact parameter_positive_of_positive_tails μ q tail_formula
      (all_conditioning_tails_positive 1)
  · exact parameter_lt_one_of_probability_tails μ q tail_formula

/-- If the tails of a probability measure on failure counts are `q^n`, then
the measure is the geometric measure with success parameter `1 - q`.

This is the tail-to-law inference in `ch-poisson.tex:82–83`, with waiting
times shifted from `ℕ+` to failure counts in `ℕ`. -/
theorem probability_measure_eq_geometric_of_Ici_tails
    (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (q : ℝ)
    (tail_formula : ∀ n : ℕ, μ (Ici n) = ENNReal.ofReal (q ^ n))
    (all_conditioning_tails_positive : ∀ n : ℕ, μ (Ici n) ≠ 0) :
    ∃ success_probability : unitInterval,
      (success_probability : ℝ) = 1 - q ∧ μ = geometricMeasure success_probability := by
  have ⟨q_positive, q_lt_one⟩ :=
    parameter_bounds_from_probability_tails μ q tail_formula all_conditioning_tails_positive
  let success_probability : unitInterval := ⟨1 - q, ⟨by linarith, by linarith⟩⟩
  refine ⟨success_probability, rfl, ?_⟩
  have success_probability_ne_zero : success_probability ≠ 0 := by
    intro h
    have hval := congrArg Subtype.val h
    dsimp [success_probability] at hval
    linarith
  apply Measure.ext_of_singleton
  intro n

  have singleton_and_later_tail_disjoint : Disjoint ({n} : Set ℕ) (Ici (n + 1)) := by
    simp

  have singleton_and_later_tail_cover :
      ({n} : Set ℕ) ∪ Ici (n + 1) = Ici n := by
    ext k
    simp only [mem_union, mem_singleton_iff, mem_Ici]
    omega

  have μ_tail_partition :
      μ {n} + μ (Ici (n + 1)) = ENNReal.ofReal (q ^ n) := by
    calc
      μ {n} + μ (Ici (n + 1)) = μ ({n} ∪ Ici (n + 1)) := by
        symm
        exact measure_union singleton_and_later_tail_disjoint measurableSet_Ici
      _ = μ (Ici n) := by rw [singleton_and_later_tail_cover]
      _ = ENNReal.ofReal (q ^ n) := tail_formula n

  have geometric_tail_partition :
      geometricMeasure success_probability {n} + ENNReal.ofReal (q ^ (n + 1)) =
        ENNReal.ofReal (q ^ n) := by
    rw [geometricMeasure_singleton success_probability_ne_zero]
    rw [show (success_probability : ℝ) = 1 - q by rfl]
    rw [show 1 - (1 - q) = q by ring]
    rw [← ENNReal.ofReal_add
      (mul_nonneg (pow_nonneg (le_of_lt q_positive) n) (by linarith))
      (pow_nonneg (le_of_lt q_positive) (n + 1))]
    rw [pow_succ]
    ring_nf

  have equal_sums_with_same_tail :
      μ {n} + μ (Ici (n + 1)) =
        geometricMeasure success_probability {n} + μ (Ici (n + 1)) := by
    calc
      μ {n} + μ (Ici (n + 1)) = ENNReal.ofReal (q ^ n) := μ_tail_partition
      _ = geometricMeasure success_probability {n} + ENNReal.ofReal (q ^ (n + 1)) :=
        geometric_tail_partition.symm
      _ = geometricMeasure success_probability {n} + μ (Ici (n + 1)) := by
        rw [tail_formula (n + 1)]

  exact (ENNReal.add_left_inj (measure_ne_top μ (Ici (n + 1)))).mp
    equal_sums_with_same_tail

end ProSto.Poisson.GeometricTailLaw
