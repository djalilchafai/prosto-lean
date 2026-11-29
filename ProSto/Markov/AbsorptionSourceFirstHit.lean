import ProSto.Markov.AbsorptionMeanHittingPathSpaceAssembly
import ProSto.Markov.AbsorptionUltimateHarmonicity
import ProSto.Martingales.DoobStoppingSourceVariation

/-!
# Genuine first entrance and the source hitting-time expectation

The tail-count variable of the finite-substitution proof is identified
pointwise, including paths that never enter the target, with the least
entrance index (and infinity when there is none).
-/
open MeasureTheory Classical
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*}

/-- First entrance, including time zero; never entering has value infinity. -/
def sourcePathFirstHit (F : Set E) (ω : ℕ → E) : WithTop ℕ :=
  if h : ∃ n, ω n ∈ F then (Nat.find h : WithTop ℕ) else ⊤

theorem sourcePathFirstHit_survival (F : Set E) (ω : ℕ → E) (k : ℕ) :
    (k : WithTop ℕ) < sourcePathFirstHit F ω ↔
      ¬ ∃ j, j ≤ k ∧ ω j ∈ F := by
  classical
  unfold sourcePathFirstHit
  split_ifs with h
  · simp only [Nat.cast_withTop, WithTop.coe_lt_coe]
    constructor
    · intro hk ⟨j, hj, hjF⟩
      exact (not_lt_of_ge (Nat.find_min' h hjF)) (lt_of_le_of_lt hj hk)
    · intro hk
      by_contra hn
      exact hk ⟨Nat.find h, Nat.le_of_not_gt hn, Nat.find_spec h⟩
  · simp only [Nat.cast_withTop, WithTop.coe_lt_top, true_iff]
    rintro ⟨j, _, hj⟩
    exact h ⟨j, hj⟩

/-- The finite value is exactly a first visit, rather than any visit. -/
theorem sourcePathFirstHit_eq_coe_iff (F : Set E) (ω : ℕ → E) (t : ℕ) :
    sourcePathFirstHit F ω = (t : WithTop ℕ) ↔
      ω t ∈ F ∧ ∀ k < t, ω k ∉ F := by
  classical
  unfold sourcePathFirstHit
  split_ifs with h
  · simpa only [Nat.cast_withTop, WithTop.coe_inj] using Nat.find_eq_iff h
  · simp only [Nat.cast_withTop, WithTop.top_ne_coe, false_iff, not_and]
    intro ht
    exact (h ⟨t, ht⟩).elim

theorem sourcePathFirstHit_eq_top_iff (F : Set E) (ω : ℕ → E) :
    sourcePathFirstHit F ω = ⊤ ↔ ¬ ∃ n, ω n ∈ F := by
  classical
  unfold sourcePathFirstHit
  split_ifs with h <;> simp [h]

variable [MeasurableSpace E] [MeasurableSingletonClass E] [Countable E]

omit [MeasurableSpace E] [MeasurableSingletonClass E] [Countable E] in
/-- The old tail-count supremum is the literal first entrance time, with
infinity preserved rather than converted to a default natural number. -/
theorem pathHittingTime_eq_sourcePathFirstHit (F : Set E) (ω : ℕ → E) :
    pathHittingTime F ω = ENat.toENNReal (sourcePathFirstHit F ω) := by
  classical
  rw [← ProSto.Martingales.sourceStoppingTimeValue,
    ProSto.Martingales.sourceStoppingTimeValue_eq_survival_sum]
  simp_rw [sourcePathFirstHit_survival]
  unfold pathHittingTime pathHittingTimeTruncated pathAvoidSet pathHitSet
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]
  change (⨆ n, ∑ k ∈ Finset.range n,
    if ¬ ∃ j, j ≤ k ∧ ω j ∈ F then (1 : ℝ≥0∞) else 0) = _
  exact ENNReal.tsum_eq_iSup_nat.symm

/-- Measurability follows from the explicit finite survival sums. -/
theorem measurable_sourcePathFirstHit_value (F : Set E) (hF : MeasurableSet F) :
    Measurable (fun ω : ℕ → E => ENat.toENNReal (sourcePathFirstHit F ω)) := by
  simpa only [← pathHittingTime_eq_sourcePathFirstHit] using
    measurable_pathHittingTime F hF

omit [MeasurableSpace E] [MeasurableSingletonClass E] [Countable E] in
/-- No-hit probability is tested using the genuine extended entrance time. -/
theorem everHitSet_eq_firstHit_finite (F : Set E) :
    everHitSet F = {ω | sourcePathFirstHit F ω < ⊤} := by
  ext ω
  change (∃ k, ω k ∈ F) ↔ sourcePathFirstHit F ω < ⊤
  rw [lt_top_iff_ne_top, ne_eq, sourcePathFirstHit_eq_top_iff, not_not]

end ProSto.Markov
