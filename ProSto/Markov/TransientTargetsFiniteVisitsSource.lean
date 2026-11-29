import ProSto.Markov.SourceCommunicationRecurrence
import ProSto.Markov.SourceMarkovInitialEventMixture

/-! Refined parenthetical assertion ch-markov.tex:920–921: each transient
state is visited only finitely many times almost surely. This holds together
for all transient targets, on the original sample space with arbitrary
initial law. Capture by recurrence classes is outside this isolated child. -/
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Markov

private theorem finite_visitTimes_of_count_ne_top
    {E : Type*} [DecidableEq E] (y : E) (ω : ℕ → E)
    (h : pathVisitCount y ω≠∞) : {n : ℕ | ω n=y}.Finite := by
  classical
  let A : Set ℕ := {n | ω n=y}
  have hcard : pathVisitCount y ω=A.encard := by
    change (∑' n : ℕ,if ω n=y then (1:ℝ≥0∞) else 0)=_
    have he : (fun n : ℕ => if ω n=y then (1:ℝ≥0∞) else 0)=
        A.indicator (fun _ => (1:ℝ≥0∞)) := by
      funext n
      simp [A,Set.indicator]
    rw [he,← tsum_subtype A (fun _ : ℕ => (1:ℝ≥0∞)),ENNReal.tsum_set_one]
  by_contra hf
  have hi : A.Infinite := hf
  apply h
  rw [hcard,hi.encard_eq]
  simp

variable {E : Type*} [Countable E] [MeasurableSpace E]
  [MeasurableSingletonClass E] [DecidableEq E]

/-- The actual infinite-visit event for a transient target has probability0
under every original initial law. The initial-event mixture and first-hit
factorization are derived source results, not caller interfaces. -/
theorem sourceMarkov_transientTarget_infiniteVisits_zero_source
    {Ω : Type*} [MeasurableSpace Ω] (S : SourceMarkovProcess Ω E) (y : E)
    (hy : sourceStateTransient S.transition S.transition_row_sum y) :
    S.measure {ω | pathVisitCount y (S.trajectory ω)=∞}=0 := by
  have hz (x : E) : (canonicalSourceLawFrom S.transition S.transition_row_sum x).measure
      (pathInfiniteVisitsSet y)=0 := by
    rw [(canonical_markovGH_source_theorem S.transition S.transition_row_sum).1 x y,
      (canonical_markovGH_source_theorem S.transition S.transition_row_sum).2.1 y hy,mul_zero]
  change S.measure (S.trajectory ⁻¹' pathInfiniteVisitsSet y)=0
  rw [sourceMarkov_initial_event_mixture S y _ (pathInfiniteVisitsSet_measurable y)]
  simp_rw [hz,mul_zero]
  simp

/-- All transient targets simultaneously have finite actual visit-time sets
and finite actual total occupation on the canonical chain, from every start.
No transience hypothesis on the starting state is needed. -/
theorem canonical_transientTargets_finiteVisits_source
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' w, K z w=1) (start : E) :
    ∀ᵐ ω ∂(canonicalSourceLawFrom K hK start).measure,∀ y : E,
      sourceStateTransient K hK y →
      {n : ℕ | ω n=y}.Finite ∧ pathVisitCount y ω<∞ := by
  apply ae_all_iff.mpr
  intro y
  by_cases hy : sourceStateTransient K hK y
  · have hz : (canonicalSourceLawFrom K hK start).measure (pathInfiniteVisitsSet y)=0 := by
      rw [(canonical_markovGH_source_theorem K hK).1 start y,
        (canonical_markovGH_source_theorem K hK).2.1 y hy,mul_zero]
    have ha : ∀ᵐ ω ∂(canonicalSourceLawFrom K hK start).measure,pathVisitCount y ω≠∞ := by
      rw [ae_iff]
      simpa only [not_not,pathInfiniteVisitsSet] using hz
    filter_upwards [ha] with ω hω _
    exact ⟨finite_visitTimes_of_count_ne_top y ω hω,lt_top_iff_ne_top.mpr hω⟩
  · exact ae_of_all _ (fun _ h => (hy h).elim)

/-- Literal original-space finite-visits assertion for every transient state,
on one common probability-one set. The given source chain may have any
initial law, including mass on recurrent states. No finite-state assumption. -/
theorem sourceMarkov_transientTargets_finiteVisits_source
    {Ω : Type*} [MeasurableSpace Ω] (S : SourceMarkovProcess Ω E) :
    ∀ᵐ ω ∂S.measure,∀ y : E,
      sourceStateTransient S.transition S.transition_row_sum y →
      {n : ℕ | S.trajectory ω n=y}.Finite ∧ pathVisitCount y (S.trajectory ω)<∞ := by
  apply ae_all_iff.mpr
  intro y
  by_cases hy : sourceStateTransient S.transition S.transition_row_sum y
  · have hz := sourceMarkov_transientTarget_infiniteVisits_zero_source S y hy
    have ha : ∀ᵐ ω ∂S.measure,pathVisitCount y (S.trajectory ω)≠∞ := by
      rw [ae_iff]
      simpa only [not_not] using hz
    filter_upwards [ha] with ω hω _
    exact ⟨finite_visitTimes_of_count_ne_top y (S.trajectory ω) hω,lt_top_iff_ne_top.mpr hω⟩
  · exact ae_of_all _ (fun _ h => (hy h).elim)

end ProSto.Markov
