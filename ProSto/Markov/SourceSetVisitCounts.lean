import ProSto.Markov.SourceFirstPassageAndReturn
import ProSto.Markov.InfiniteVisitsStrongMarkov
import Mathlib.Topology.Instances.ENNReal.ENatENNReal

/-! Visit counts in `ch-markov.tex`, lines 688–698, as extended-natural
random variables, including paths with infinitely many visits. -/

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Markov

variable {Ω E : Type*}

/-- Number of visits at times a,a+1,…, as the extended cardinality of
the set of observation indices giving a visit. -/
def setVisitCountFrom (F : Set E) (a : ℕ) (w : ℕ → E) : ℕ∞ :=
  {n : ℕ | w (n + a) ∈ F}.encard

/-- The same visit count as an extended nonnegative real indicator sum, for integration. -/
theorem setVisitCount_realSum (F : Set E) (a : ℕ) (w : ℕ → E) :
    (setVisitCountFrom F a w : ℝ≥0∞) =
      ∑' n : ℕ, F.indicator (fun _ => (1 : ℝ≥0∞)) (w (n+a)) := by
  classical
  let V := {n : ℕ | w (n+a) ∈ F}
  calc
    (setVisitCountFrom F a w : ℝ≥0∞) = ∑' _ : V, (1 : ℝ≥0∞) := (ENNReal.tsum_set_one V).symm
    _ = ∑' n : ℕ, V.indicator (fun _ => (1 : ℝ≥0∞)) n := tsum_subtype V (fun _ => (1 : ℝ≥0∞))
    _ = _ := by
      apply tsum_congr
      intro n
      by_cases h : w (n+a) ∈ F <;> simp [V, h, Set.indicator]

/-- The sum of indicators converges to the count in the extended natural
numbers themselves. -/
theorem setVisitCount_hasSum (F : Set E) (a : ℕ) (w : ℕ → E) :
    HasSum (fun n : ℕ => F.indicator (fun _ => (1 : ℕ∞)) (w (n+a))) (setVisitCountFrom F a w) := by
  classical
  let f := fun n : ℕ => F.indicator (fun _ => (1 : ℕ∞)) (w (n+a))
  let g := fun n : ℕ => F.indicator (fun _ => (1 : ℝ≥0∞)) (w (n+a))
  have hw (n : ℕ) : ENat.toENNRealRingHom (f n) = g n := by
    by_cases h : w (n+a) ∈ F <;> simp [f, g, h, Set.indicator]
  have hh : HasSum g ((setVisitCountFrom F a w : ℕ∞) : ℝ≥0∞) :=
    (setVisitCount_realSum F a w).symm ▸ CompleteLattice.summable.hasSum
  apply ENat.isClosedEmbedding_toENNReal.isInducing.tendsto_nhds_iff.mpr
  change Filter.Tendsto (fun s : Finset ℕ => ENat.toENNRealRingHom (∑ i ∈ s, f i)) _ _
  change Filter.Tendsto (fun s : Finset ℕ => ∑ i ∈ s, g i) _ _ at hh
  simpa only [map_sum, hw] using hh

/-- Both displayed sums and the split into time zero plus positive visits. -/
theorem setVisitCount_display (F : Set E) (w : ℕ → E) :
    setVisitCountFrom F 1 w = ∑' n : ℕ, F.indicator (fun _ => (1 : ℕ∞)) (w (n+1)) ∧
    setVisitCountFrom F 0 w = ∑' n : ℕ, F.indicator (fun _ => (1 : ℕ∞)) (w n) ∧
    setVisitCountFrom F 0 w = F.indicator (fun _ => (1 : ℕ∞)) (w 0) + setVisitCountFrom F 1 w := by
  have h1 := (setVisitCount_hasSum F 1 w).tsum_eq.symm
  have h0 := (setVisitCount_hasSum F 0 w).tsum_eq.symm
  refine ⟨h1, h0, ?_⟩
  rw [h0, h1]
  exact tsum_eq_zero_add' (setVisitCount_hasSum F 1 w).summable

/-- No ordinary or strictly positive visit is equivalent to a zero count, as
equalities of events on the original sample space. -/
theorem setVisitCount_no_hit_events (X : Ω → ℕ → E) (F : Set E) :
    {ω | actualPositiveSetHitTime F (X ω) = ⊤} = {ω | setVisitCountFrom F 1 (X ω) = 0} ∧
    {ω | sourcePathFirstHit F (X ω) = ⊤} = {ω | setVisitCountFrom F 0 (X ω) = 0} := by
  constructor <;> ext ω
  · have h := (firstPassage_order_and_infinity (X ω) F).2.2.2
    simp only [Set.mem_ofPred_eq, h, setVisitCountFrom, Set.encard_eq_zero, Set.eq_empty_iff_forall_notMem]
    constructor
    · exact fun ha n => ha (n+1) (by omega)
    · intro ha n hn
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      exact ha j
  · simp [sourcePathFirstHit_eq_top_iff, setVisitCountFrom, Set.eq_empty_iff_forall_notMem]

/-- Adding a single initial visit preserves infinitude of the count. -/
theorem setVisitCount_infinite_iff (w : ℕ → E) (F : Set E) :
    setVisitCountFrom F 0 w = ⊤ ↔ setVisitCountFrom F 1 w = ⊤ := by
  classical
  rw [(setVisitCount_display F w).2.2, ENat.add_eq_top]
  by_cases h : w 0 ∈ F <;> simp [Set.indicator, h]

/-- The two time variables and both counts reduce to their point-state
forms. The inclusive time is zero on an initial hit, and otherwise equals the
strictly positive time. -/
theorem setVisitCount_singleton [DecidableEq E] (w : ℕ → E) (x : E) :
    actualPositiveSetHitTime {x} w = actualPositiveHitTime x w ∧
    sourcePathFirstHit {x} w = (if w 0 = x then 0 else actualPositiveHitTime x w) ∧
    (setVisitCountFrom {x} 1 w : ℝ≥0∞) = pathVisitCountAfterZero x w ∧
    (setVisitCountFrom {x} 0 w : ℝ≥0∞) = pathVisitCount x w := by
  have h : actualPositiveSetHitTime {x} w = actualPositiveHitTime x w := by
    unfold actualPositiveSetHitTime
    rw [actualFirstPositiveSetHit_singleton]
    rfl
  refine ⟨h, ?_, ?_, ?_⟩
  · split_ifs with h0
    · exact (firstPassage_return_inside w {x} h0).1
    · exact (firstPassage_eq_outside w {x} h0).trans h
  · rw [setVisitCount_realSum, pathVisitCountAfterZero]
    apply tsum_congr
    intro n
    by_cases h : w (n+1) = x <;> simp [Set.indicator, h]
  · rw [setVisitCount_realSum, pathVisitCount]
    apply tsum_congr
    intro n
    by_cases h : w n = x <;> simp [Set.indicator, h]

/-- Both counts are measurable extended-natural random variables on the
original process space for every subset of the countable state space. -/
theorem source_setVisitCount_measurable [MeasurableSpace Ω] [MeasurableSpace E] [Countable E]
    [MeasurableSingletonClass E] (S : SourceMarkovProcess Ω E) (F : Set E) (a : ℕ) :
    Measurable (fun ω => setVisitCountFrom F a (S.trajectory ω)) := by
  have hm : Measurable (fun ω => (setVisitCountFrom F a (S.trajectory ω) : ℝ≥0∞)) := by
    simp_rw [setVisitCount_realSum]
    exact Measurable.tsum (fun n => (measurable_const.indicator (Set.to_countable F).measurableSet).comp
      (sourceMarkovProcess_coordinate_measurable S (n+a)))
  apply measurable_to_countable'
  intro y
  have he : (fun ω => setVisitCountFrom F a (S.trajectory ω)) ⁻¹' {y} =
      (fun ω => (setVisitCountFrom F a (S.trajectory ω) : ℝ≥0∞)) ⁻¹' {(y : ℝ≥0∞)} := by
    ext ω
    simp
  rw [he]
  exact hm (measurableSet_singleton _)

end ProSto.Markov
