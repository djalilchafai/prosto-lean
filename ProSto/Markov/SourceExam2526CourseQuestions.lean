import ProSto.Markov.SourceIrreducibleInvariantMeasureStructure
import ProSto.Markov.SourceDermanInvariantMeasures
import ProSto.Markov.KolmogorovSourceWeightCriterion
import ProSto.Markov.KolmogorovFullSourceTheorem
import ProSto.Markov.InvariantProbabilityPositiveRecurrence

/-!
# Course questions on Markov chains (exam 2025–2026, problem, part 1)

Source: `examen-prosto-2025-2026.tex`, lines 232–240 (questions) and 536–549
(solutions).
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section
namespace ProSto.Markov

section general

variable {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] [DecidableEq E]

/-- Question 1(a) (lines 234–237) and solution (lines 538–540): an irreducible chain
with an invariant law is positive recurrent, the invariant law is unique, and it
charges every state. -/
theorem source_exam2526_q1a_invariant_law (K : E → E → ℝ≥0∞) (hr : ∀ x, ∑' y, K x y = 1)
    (hirr : SourceCycleIrreducible K) (μ : E → ℝ≥0∞) (hμ : InvariantENNWeight K μ)
    (hsum : ∑' y, μ y = 1) :
    (∀ x, chapterPositiveRecurrent K hr x) ∧
      (∀ ν : E → ℝ≥0∞, InvariantENNWeight K ν → ∑' y, ν y = 1 → ν = μ) ∧
      (∀ y, 0 < μ y) := by
  have h := irreducible_invariantProbability_positiveRecurrent K hr μ hμ hsum hirr.2
  refine ⟨fun x => ⟨(sourceStateRecurrent_iff_actual_return K hr x).mpr (h.1 x), (h.2 x).1⟩,
    fun ν hν hνs => ?_, fun y => ?_⟩
  · have h' := irreducible_invariantProbability_positiveRecurrent K hr ν hν hνs hirr.2
    funext x
    rw [(h'.2 x).2, (h.2 x).2]
  · refine invariantENNWeight_pos_of_irreducible K μ hμ ?_ hirr.2 y
    by_contra hne
    simp only [not_exists, not_lt] at hne
    have : ∑' y, μ y = 0 := ENNReal.tsum_eq_zero.mpr (fun z => le_antisymm (hne z) bot_le)
    rw [hsum] at this; exact one_ne_zero this

/-- Solution of question 1(b) (lines 541–543): an irreducible null recurrent chain
has invariant measures, all proportional, but no invariant law. -/
theorem source_exam2526_q1b_null_recurrent (K : E → E → ℝ≥0∞) (hr : ∀ x, ∑' y, K x y = 1)
    (hirr : SourceCycleIrreducible K) (hnull : ∀ x, chapterNullRecurrent K hr x) :
    (∃ μ : Measure E, chapterInvariantMeasure K μ) ∧
      (∀ μ ν : Measure E, chapterInvariantMeasure K μ → chapterInvariantMeasure K ν →
        ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ ν = c • μ) ∧
      ¬ ∃ π : Measure E, IsProbabilityMeasure π ∧ chapterInvariantMeasure K π := by
  obtain ⟨x0⟩ := hirr.1
  have hc : CanonicalKernelRecurrent K hr := fun x =>
    (sourceStateRecurrent_iff_actual_return K hr x).mp (hnull x).1
  have hray := irreducible_recurrent_invariant_ray K hr hirr.2 hc x0
  refine ⟨⟨_, hray.1⟩, fun μ ν hμ hν => ?_, ?_⟩
  · have hμpos := (irreducible_measure_positive_and_dominates K hr hirr.2 μ hμ).1 x0
    have hνpos := (irreducible_measure_positive_and_dominates K hr hirr.2 ν hν).1 x0
    refine ⟨ν {x0} / μ {x0}, (ENNReal.div_pos hνpos.ne' (hμ.2.1 x0)).ne',
      ENNReal.div_ne_top (hν.2.1 x0) hμpos.ne', ?_⟩
    have e1 := (hray.2.1 ν hν).1
    have e2 := (hray.2.1 μ hμ).1
    calc ν = ν {x0} • returnOccupationMeasure K hr x0 := e1
      _ = (ν {x0} / μ {x0} * μ {x0}) • returnOccupationMeasure K hr x0 := by
          rw [ENNReal.div_mul_cancel hμpos.ne' (hμ.2.1 x0)]
      _ = (ν {x0} / μ {x0}) • (μ {x0} • returnOccupationMeasure K hr x0) := by rw [smul_smul]
      _ = (ν {x0} / μ {x0}) • μ := congrArg _ e2.symm
  · rintro ⟨π, hπ, hπinv⟩
    have hq := source_exam2526_q1a_invariant_law K hr hirr (fun x => π {x}) hπinv.2.2
      (probabilityMeasure_atom_sum π hπ)
    have h1 := (hq.1 x0).2
    rw [(hnull x0).2] at h1
    exact lt_irrefl _ h1

end general

/-- Counting measure is invariant for the simple symmetric walk on `ℤ`. -/
theorem exam2526_integer_walk_column (y z : ℤ) :
    symmetricIntegerWalkKernel z y =
      (if z = y - 1 then (2 : ℝ≥0∞)⁻¹ else 0) + (if z = y + 1 then (2 : ℝ≥0∞)⁻¹ else 0) := by
  rw [symmetricIntegerWalkKernel, integerWalkStepKernel_diagonals, ENNReal.one_sub_inv_two]
  split_ifs <;> first | omega | simp_all

theorem exam2526_integer_walk_symm (x y : ℤ) :
    symmetricIntegerWalkKernel x y = symmetricIntegerWalkKernel y x := by
  rw [exam2526_integer_walk_column, exam2526_integer_walk_column]
  split_ifs <;> first | omega | simp

theorem exam2526_integer_walk_count_invariant :
    chapterInvariantMeasure symmetricIntegerWalkKernel (Measure.count : Measure ℤ) := by
  refine ⟨fun h => by simpa using congrArg (fun m : Measure ℤ => m {0}) h, fun x => by simp, ?_⟩
  intro y
  simp only [Measure.count_singleton, mul_one]
  simp_rw [exam2526_integer_walk_column]
  rw [ENNReal.tsum_add]; simp [ENNReal.inv_two_add_inv_two]

/-- Solution of question 1(b) (lines 541–545): the simple random walk on `ℤ` is
irreducible and null recurrent; its invariant measures are exactly the (nonzero,
finite) multiples of counting measure, they are reversible, and there is no
invariant law. -/
theorem source_exam2526_q1b_integer_walk :
    SourceCycleIrreducible symmetricIntegerWalkKernel ∧
      (∀ x, chapterNullRecurrent symmetricIntegerWalkKernel symmetric_integer_walk_row_sum x) ∧
      (∀ μ : Measure ℤ, chapterInvariantMeasure symmetricIntegerWalkKernel μ ↔
        ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ μ = c • Measure.count) ∧
      (∀ μ : Measure ℤ, chapterInvariantMeasure symmetricIntegerWalkKernel μ →
        SourceReversibleMeasure symmetricIntegerWalkKernel μ) ∧
      ¬ ∃ π : Measure ℤ, IsProbabilityMeasure π ∧
        chapterInvariantMeasure symmetricIntegerWalkKernel π := by
  have hnull := symmetric_integer_walk_null_recurrent
  have hgen := source_exam2526_q1b_null_recurrent symmetricIntegerWalkKernel
    symmetric_integer_walk_row_sum symmetric_integer_walk_irreducible hnull
  have hcount := exam2526_integer_walk_count_invariant
  have hiff : ∀ μ : Measure ℤ, chapterInvariantMeasure symmetricIntegerWalkKernel μ ↔
      ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ μ = c • Measure.count := by
    intro μ
    constructor
    · intro hμ
      exact hgen.2.1 _ _ hcount hμ
    · rintro ⟨c, hc0, hct, rfl⟩
      refine ⟨by simp [hc0], fun x => by simp [hct], ?_⟩
      intro y
      have := hcount.2.2 y
      simp only [Measure.smul_apply, smul_eq_mul, Measure.count_singleton, mul_one] at this ⊢
      rw [ENNReal.tsum_mul_right, this, one_mul]
  refine ⟨symmetric_integer_walk_irreducible, hnull, hiff, fun μ hμ => ?_, hgen.2.2⟩
  obtain ⟨c, hc0, hct, rfl⟩ := (hiff μ).1 hμ
  refine ⟨hμ.2.1, hμ.1, fun x y => ?_⟩
  simp only [Measure.smul_apply, smul_eq_mul, Measure.count_singleton, mul_one]
  rw [exam2526_integer_walk_symm]

/-- Question 1(c) (line 240) and solution (lines 546–549): the Derman chain on `ℕ`,
`P(0,1)=1`, `P(x,x+1)=pₓ`, `P(x,0)=1-pₓ` (`x ≥ 1`, `0<pₓ<1`, `∏ pₓ > 0`), is
irreducible and admits no invariant measure. The index `n` of `p` labels `p_{n+1}`. -/
theorem source_exam2526_q1c_derman (p : ℕ → ℝ) (hp : ∀ n, p n ∈ Ioo 0 1)
    (L : ℝ) (hL : Tendsto (fun n => ∏ j ∈ Finset.range n, p j) atTop (𝓝 L)) (hpos : 0 < L) :
    sourceDermanKernel p 0 1 = 1 ∧
      (∀ n, sourceDermanKernel p (n + 1) (n + 2) = ENNReal.ofReal (p n) ∧
        sourceDermanKernel p (n + 1) 0 = ENNReal.ofReal (1 - p n)) ∧
      (∀ x, ∑' y, sourceDermanKernel p x y = 1) ∧
      SourceCycleIrreducible (sourceDermanKernel p) ∧
      ¬ ∃ μ : Measure ℕ, chapterInvariantMeasure (sourceDermanKernel p) μ := by
  obtain ⟨h1, h2, h3, h4⟩ := derman_transition_and_irreducibility p hp
  exact ⟨h1, h2, h3, ⟨⟨0⟩, h4⟩, derman_no_invariant_measure p hp L hL hpos⟩

end ProSto.Markov
