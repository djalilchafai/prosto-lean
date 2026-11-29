import ProSto.Markov.ErgoretFullSourceTheorem
import ProSto.Markov.SourcePositiveAndNullExamples

/-! The visit-frequency lemma and its transient proof step in the original chain. -/
open MeasureTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Markov
variable {E Ω : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E]
  [DecidableEq E] [MeasurableSpace Ω]

/-- The count uses the half-open time interval [0,n), including its initial time. -/
theorem ergodic_pre_time_visit_count (w : ℕ → E) (x : E) (n : ℕ) :
    singletonVisitCount x w n = ∑ j ∈ Finset.range n, if w j = x then 1 else 0 := rfl

theorem ergodic_visit_frequency_and_recurrence (S : SourceMarkovProcess Ω E)
    (hi : ∀ a b : E, sourceKernelLeads S.transition a b) (x : E) :
    let m := canonicalMeanReturnTime S.transition S.transition_row_sum x
    let l := (m⁻¹).toReal
    l ∈ Icc (0 : ℝ) 1 ∧
    (∀ᵐ ω ∂S.measure, Tendsto (fun n =>
      (singletonVisitCount x (S.trajectory ω) n : ℝ) / n) atTop (𝓝 l)) ∧
    (chapterNullRecurrent S.transition S.transition_row_sum x → l = 0) ∧
    (chapterPositiveRecurrent S.transition S.transition_row_sum x → 0 < l) := by
  intro m l
  obtain ⟨hr,hf⟩ := sourceMarkov_ergoret_full_source_theorem S hi x
  refine ⟨hr,hf,?_,?_⟩
  · intro h
    simp [l,m,h.2]
  · intro h
    have hm : 0 < m := lt_of_lt_of_le zero_lt_one (one_le_canonicalMeanReturnTime _ _ x)
    rw [show l = (m⁻¹).toReal from rfl,ENNReal.toReal_inv]
    exact inv_pos.mpr (ENNReal.toReal_pos hm.ne' h.2.ne)

/-- Any starting law, including one supported outside the target's class,
has finite total visits to a transient state and zero frequency. -/
theorem ergodic_transient_frequency_proof (S : SourceMarkovProcess Ω E) (x : E)
    (ht : sourceStateTransient S.transition S.transition_row_sum x) :
    canonicalReturnProbability S.transition S.transition_row_sum x x < 1 ∧
    canonicalMeanReturnTime S.transition S.transition_row_sum x = ⊤ ∧
    ∀ᵐ ω ∂S.measure, pathVisitCount x (S.trajectory ω) < ⊤ ∧
      Tendsto (fun n => (singletonVisitCount x (S.trajectory ω) n : ℝ)/n) atTop (𝓝 0) := by
  refine ⟨ht,canonicalMeanReturnTime_eq_top_of_transient _ _ x ht,?_⟩
  apply sourceMarkov_ae_of_canonical_all_starts S x
    (fun w => pathVisitCount x w < ⊤ ∧
      Tendsto (fun n => (singletonVisitCount x w n : ℝ)/n) atTop (𝓝 0))
  intro y
  let K := S.transition
  have hr := S.transition_row_sum
  have hz : (canonicalSourceLawFrom K hr y).measure (pathInfiniteVisitsSet x) = 0 := by
    rw [(canonical_markovGH_source_theorem K hr).1 y x,
      (canonical_markovGH_source_theorem K hr).2.1 x ht,mul_zero]
  have hf : ∀ᵐ w ∂(canonicalSourceLawFrom K hr y).measure, pathVisitCount x w < ⊤ := by
    rw [ae_iff]
    simpa only [not_lt_top_iff,pathInfiniteVisitsSet] using hz
  exact hf.mono fun w hw => ⟨hw,singletonVisitFrequency_zero_of_total_finite x w hw⟩

end ProSto.Markov
