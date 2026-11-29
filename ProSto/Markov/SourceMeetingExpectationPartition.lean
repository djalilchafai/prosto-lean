import ProSto.Markov.SourceGeneralMarkovCoupling
import ProSto.Markov.SourceKernelLawMeasures

/-! The finite decomposition of each coordinate expectation at the first meeting. -/
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {Ω E : Type*} [MeasurableSpace Ω] [Countable E] [MeasurableSpace E]
  [MeasurableSingletonClass E] [DecidableEq E]

private lemma firstMeetingPartition {P : Measure Ω} (T : Ω → WithTop ℕ) (ht : Measurable T)
    (n : ℕ) (g : Ω → ℝ) (hg : Integrable g P) :
    (∫ ω, g ω ∂P) = (∫ ω in {ω | (n : WithTop ℕ) < T ω}, g ω ∂P) +
      ∑ k ∈ Finset.range (n+1), ∫ ω in {ω | T ω = (k : WithTop ℕ)}, g ω ∂P := by
  classical
  let A := {ω | (n : WithTop ℕ) < T ω}
  let B := fun k : ℕ => {ω | T ω = (k : WithTop ℕ)}
  have ha : MeasurableSet A := measurableSet_lt measurable_const ht
  have hb (k : ℕ) : MeasurableSet (B k) := ht (measurableSet_singleton _)
  have path (ω : Ω) : g ω = A.indicator g ω + ∑ k ∈ Finset.range (n+1), (B k).indicator g ω := by
    by_cases high : (n : WithTop ℕ) < T ω
    · have notB (k : ℕ) (hk : k ∈ Finset.range (n+1)) : ω ∉ B k := by
        intro eq; change T ω = (k : WithTop ℕ) at eq
        rw [eq] at high
        have hn : n < k := WithTop.coe_lt_coe.mp high
        simp only [Finset.mem_range] at hk; omega
      rw [Finset.sum_eq_zero (fun k hk => indicator_of_notMem (notB k hk) _)]
      simp [indicator_of_mem (show ω ∈ A from high)]
    · obtain ⟨k,eq⟩ := WithTop.ne_top_iff_exists.mp (show T ω ≠ ⊤ by intro eq; simp [eq] at high)
      have low : k ≤ n := by
        have := le_of_not_gt high
        rw [← eq] at this
        exact WithTop.coe_le_coe.mp this
      have atK : ω ∈ B k := eq.symm
      rw [Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr (by omega)) (by
        intro j _ hj
        apply indicator_of_notMem
        intro hj'
        change T ω = (j : WithTop ℕ) at hj'
        exact hj ((WithTop.coe_inj.mp (eq.trans hj')).symm))]
      simp [indicator_of_notMem (show ω ∉ A from high),indicator_of_mem atK]
  calc
    _ = ∫ ω, A.indicator g ω + ∑ k ∈ Finset.range (n+1), (B k).indicator g ω ∂P :=
      integral_congr_ae (ae_of_all _ path)
    _ = _ := by
      rw [integral_add (hg.indicator ha) (integrable_finsetSum _ (fun k _ => hg.indicator (hb k))),
        integral_finsetSum _ (fun k _ => hg.indicator (hb k)),integral_indicator ha]
      simp only [integral_indicator (hb _),A,B]

theorem source_meeting_both_expectations (S R : SourceMarkovProcess Ω E)
    (hm : R.measure = S.measure) (hk : R.transition = S.transition)
    (n : ℕ) (f : E → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    let T := sourceCouplingMeetingTime (fun ω t => (S.trajectory ω t,R.trajectory ω t))
    ∀ U ∈ ({S,R} : Set (SourceMarkovProcess Ω E)),
      let ν := U.measure.map (fun ω => U.trajectory ω 0)
      (∫ x, f x ∂sourceKernelLawMeasure U.transition ν n) = (∫ ω, f (U.trajectory ω n) ∂S.measure) ∧
      (∫ ω, f (U.trajectory ω n) ∂S.measure) =
        (∫ ω in {ω | (n : WithTop ℕ) < T ω}, f (U.trajectory ω n) ∂S.measure) +
        ∑ k ∈ Finset.range (n+1), ∫ ω in {ω | T ω = (k : WithTop ℕ)}, f (U.trajectory ω n) ∂S.measure := by
  let := S.probability
  let Z := fun ω t => (S.trajectory ω t,R.trajectory ω t)
  have hz : IsSourceKernelCoupling S.measure S.transition Z := ⟨S,R,rfl,hm,rfl,hk,rfl⟩
  have mt := (source_coupling_meeting_time hz).1
  dsimp only
  intro U hu
  have mu : U.measure = S.measure := by
    rcases (Set.mem_insert_iff.mp hu) with hS | hR
    · rw [hS]
    · rw [Set.mem_singleton_iff.mp hR,hm]
  let obs := fun ω => U.trajectory ω n
  have mo := sourceMarkovProcess_coordinate_measurable U n
  have mf := measurable_of_countable f
  have ig : Integrable (fun ω => f (obs ω)) S.measure :=
    (integrable_const (1:ℝ)).mono' (mf.comp mo).aestronglyMeasurable (ae_of_all _ fun ω => by simpa using hf (obs ω))
  constructor
  · rw [← sourceMarkov_timeLaw_eq_initialAction, integral_map mo.aemeasurable mf.aestronglyMeasurable,mu]
  · exact firstMeetingPartition _ mt n _ ig

end ProSto.Markov
