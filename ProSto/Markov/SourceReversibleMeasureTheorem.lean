import ProSto.Markov.SourceReversibleFiniteWordCriterion
import ProSto.Markov.ReversibleSourceTrajectoryLaws
import ProSto.Markov.ReversibleWeightAlgebra
import ProSto.Markov.SourceInvariantMeasureEquilibrium

/-! Reversibility of the chapter's actual measures, including arbitrary
probability initializations, normalization, counting and the strict
distinction between invariance and reversibility. -/
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
universe u
variable {E : Type u} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E]

theorem reversible_initial_law_iff_reversed_trajectories (K : E → E → ℝ≥0∞)
    (rows : ∀ x, ∑' y, K x y = 1) (μ : Measure E) [IsProbabilityMeasure μ] :
    SourceReversibleMeasure K μ ↔
      ∀ (Ω : Type u) [MeasurableSpace Ω] (S : SourceMarkovProcess Ω E),
        S.transition = K → S.measure.map (fun ω => S.trajectory ω 0) = μ →
          ∀ n, sourceFiniteTrajectoryLaw S n = sourceReversedTrajectoryLaw S n := by
  classical
  have equ (Ω : Type u) [MeasurableSpace Ω] (S : SourceMarkovProcess Ω E) :
      S.initialLaw = (fun x => μ {x}) ↔ S.measure.map (fun ω => S.trajectory ω 0) = μ := by
    have atom (x : E) : S.measure.map (fun ω => S.trajectory ω 0) {x} = S.initialLaw x := by
      rw [Measure.map_apply (sourceMarkovProcess_coordinate_measurable S 0) (measurableSet_singleton x)]
      exact S.initial_atom x
    constructor
    · intro h
      exact Measure.ext_of_singleton (fun x => (atom x).trans (congrFun h x))
    · intro h
      funext x
      rw [←atom,h]
  rw [reversible_measure_pair_balance K μ (fun _ => measure_ne_top _ _) (NeZero.ne μ)]
  change SourceDetailedBalance _ K ↔ _
  rw [source_reversible_iff_every_chain_time_reversal _ (probabilityMeasure_atom_sum μ inferInstance) K rows]
  exact ⟨fun h Ω _ S kt init => h Ω S ((equ Ω S).mpr init) kt,
    fun h Ω _ S init kt => h Ω S kt ((equ Ω S).mp init)⟩

theorem finite_reversible_measure_normalization (K : E → E → ℝ≥0∞) (μ : Measure E)
    (rev : SourceReversibleMeasure K μ) (fin : μ univ ≠ ⊤) :
    let ν := (μ univ)⁻¹ • μ
    IsProbabilityMeasure ν ∧ SourceReversibleMeasure K ν := by
  intro ν
  have nz : μ univ ≠ 0 := by simpa using rev.2.1
  have prob : IsProbabilityMeasure ν := ⟨ENNReal.inv_mul_cancel nz fin⟩
  let := prob
  exact ⟨prob,fun _ => measure_ne_top _ _,NeZero.ne ν,sourceDetailedBalance_scale _ _ rev.2.2 _⟩

theorem count_measure_invariant_reversible_criteria [Nonempty E] (K : E → E → ℝ≥0∞) :
    (chapterInvariantMeasure K Measure.count ↔ ∀ y,∑' x,K x y=1) ∧
    (SourceReversibleMeasure K Measure.count ↔ ∀ x y,K x y=K y x) := by
  have nz : (Measure.count : Measure E)≠0 := by
    obtain ⟨x⟩ := ‹Nonempty E›
    intro h
    have eq := Measure.count_singleton x
    rw [h] at eq
    simp at eq
  have finiteAtoms (x : E) : (Measure.count : Measure E) {x} ≠ ⊤ := by simp
  have one : (fun x : E => (Measure.count : Measure E) {x}) = fun _ => (1:ℝ≥0∞) := funext Measure.count_singleton
  constructor
  · constructor
    · intro h
      exact (source_counting_invariant_iff_transpose_stochastic K).mp (one ▸ h.2.2)
    · intro h
      exact ⟨nz,finiteAtoms,one ▸ (source_counting_invariant_iff_transpose_stochastic K).mpr h⟩
  · constructor
    · intro h
      exact (source_counting_reversible_iff_symmetric K).mp (one ▸ h.2.2)
    · intro h
      exact ⟨finiteAtoms,nz,one ▸ (source_counting_reversible_iff_symmetric K).mpr h⟩

theorem reversible_incoming_balance (K : E → E → ℝ≥0∞) (rows : ∀ x,∑' y,K x y=1)
    (μ : Measure E) (rev : SourceReversibleMeasure K μ) :
    chapterInvariantMeasure K μ ∧ ∀ y,
      (∑' x,μ {x} * K x y) = μ {y} * (∑' x,K y x) ∧ μ {y} * (∑' x,K y x)=μ {y} := by
  refine ⟨⟨rev.2.1,rev.1,source_reversible_implies_invariant _ _ rows rev.2.2⟩,?_⟩
  intro y
  constructor
  · rw [←ENNReal.tsum_mul_left]
    exact tsum_congr fun x => rev.2.2 x y
  · rw [rows,mul_one]

theorem actual_invariant_not_reversible :
    (∀ x,∑' y,sourceThreeCycleKernel x y=1) ∧
    chapterInvariantMeasure sourceThreeCycleKernel Measure.count ∧
    ¬SourceReversibleMeasure sourceThreeCycleKernel Measure.count := by
  obtain ⟨row,inv,fail⟩ := source_invariant_not_reversible_counterexample
  have c := count_measure_invariant_reversible_criteria sourceThreeCycleKernel
  exact ⟨row,c.1.mpr ((source_counting_invariant_iff_transpose_stochastic _).mp inv),
    fun h => fail ((source_counting_reversible_iff_symmetric _).mpr (c.2.mp h))⟩

end ProSto.Markov
