import ProSto.Markov.SourceKernelLawMeasures
import ProSto.Markov.SourceMarkovProcessLawTransfer

/-! Nonzero invariant measures, invariant laws and all-time equilibrium
in the French chapter at lines 1625–1647. -/

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Markov

universe u
variable {E : Type u} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] [DecidableEq E]

/-- Nonzero and finite singleton masses are part of the chapter's convention
for a measure; the transition itself acts on a countable-space measure. -/
def chapterInvariantMeasure (K : E → E → ℝ≥0∞) (μ : Measure E) : Prop :=
  μ ≠ 0 ∧ (∀ x : E, μ {x} ≠ ⊤) ∧ InvariantENNWeight K (fun x => μ {x})

theorem invariant_measure_balance_and_fixed_point (K : E → E → ℝ≥0∞) (μ : Measure E)
    (hne : μ ≠ 0) (hf : ∀ x : E, μ {x} ≠ ⊤) :
    (chapterInvariantMeasure K μ ↔ ∀ y, μ {y} = ∑' x, μ {x} * K x y) ∧
    (chapterInvariantMeasure K μ ↔ sourceKernelLawMeasure K μ 1 = μ) ∧
    (chapterInvariantMeasure K μ → ∀ n, chapterInvariantMeasure (countableKernelPower K n) μ) := by
  have balance : chapterInvariantMeasure K μ ↔ ∀ y, μ {y} = ∑' x, μ {x} * K x y := by
    constructor
    · intro h y
      simpa only [mul_comm] using (h.2.2 y).symm
    · intro h
      exact ⟨hne,hf,fun y => by simpa only [mul_comm] using (h y).symm⟩
  refine ⟨balance,⟨fun h => sourceKernelLawMeasure_invariant K μ h.2.2 1,?_⟩,?_⟩
  · intro h
    apply balance.mpr
    intro y
    have he := congrArg (fun m : Measure E => m {y}) h
    simpa only [sourceKernelLawMeasure_singleton,countableKernelPower_one] using he.symm
  · intro h n
    exact ⟨hne,hf,invariantENNWeight_kernelPower K (fun x => μ {x}) h.2.2 n⟩

/-- Invariance of a probability is equivalent to marginal equilibrium at
every time for every chain started from that law. The reverse implication
uses an actual chain with the given initial law and examines time one. -/
theorem invariant_law_iff_all_chains_equilibrium (K : E → E → ℝ≥0∞)
    (hr : ∀ x, ∑' y, K x y = 1) (μ : Measure E) [IsProbabilityMeasure μ] :
    chapterInvariantMeasure K μ ↔ ∀ (Ω : Type u) [MeasurableSpace Ω] (S : SourceMarkovProcess Ω E),
      S.transition = K → S.measure.map (fun ω => S.trajectory ω 0) = μ →
      ∀ n, S.measure.map (fun ω => S.trajectory ω n) = μ := by
  constructor
  · intro hi Ω _ S hK hμ n
    rw [sourceMarkov_timeLaw_eq_initialAction S n,hK,hμ]
    exact sourceKernelLawMeasure_invariant K μ hi.2.2 n
  · intro h
    obtain ⟨S,hν,hK,_⟩ := sourceMarkov_initial_kernel_exists_unique_law (Ω := ℕ → E)
      (fun x => μ {x}) (probabilityMeasure_atom_sum μ inferInstance) K hr
    have hμ : S.measure.map (fun ω => S.trajectory ω 0) = μ := by
      apply Measure.ext_of_singleton
      intro y
      rw [Measure.map_apply (sourceMarkovProcess_coordinate_measurable S 0) (measurableSet_singleton y)]
      exact (S.initial_atom y).trans (congrFun hν y)
    have he := h _ S hK hμ 1
    rw [sourceMarkov_timeLaw_eq_initialAction S 1,hK,hμ] at he
    exact (invariant_measure_balance_and_fixed_point K μ (NeZero.ne μ) (fun _ => measure_ne_top _ _)).2.1.mpr he

/-- The normalized finite invariant measure is a genuine invariant
probability, with no irreducibility or prior probability assumption. -/
theorem finite_invariant_measure_normalization (K : E → E → ℝ≥0∞) (μ : Measure E)
    (h : chapterInvariantMeasure K μ) (hfin : μ univ ≠ ⊤) :
    let ν := (μ univ)⁻¹ • μ
    IsProbabilityMeasure ν ∧ chapterInvariantMeasure K ν := by
  intro ν
  have hpos : μ univ ≠ 0 := by simpa using h.1
  have hprob : IsProbabilityMeasure ν := by
    constructor
    change (μ univ)⁻¹ * μ univ = 1
    exact ENNReal.inv_mul_cancel hpos hfin
  let := hprob
  refine ⟨hprob,NeZero.ne ν,fun _ => measure_ne_top _ _,?_⟩
  intro y
  change (∑' x, K x y * ((μ univ)⁻¹ * μ {x})) = (μ univ)⁻¹ * μ {y}
  calc
    _ = ∑' x, (μ univ)⁻¹ * (K x y * μ {x}) := tsum_congr fun x => mul_left_comm _ _ _
    _ = _ := by rw [ENNReal.tsum_mul_left,h.2.2 y]

/-- A nonzero finite invariant measure need not already be a probability. -/
theorem invariant_measure_not_probability :
    ∃ (K : Unit → Unit → ℝ≥0∞) (μ : Measure Unit),
      (∀ x, ∑' y, K x y = 1) ∧ chapterInvariantMeasure K μ ∧ ¬ IsProbabilityMeasure μ := by
  let K : Unit → Unit → ℝ≥0∞ := fun _ _ => 1
  let μ := (2 : ℝ≥0∞) • Measure.dirac ()
  have hmass : μ univ = 2 := by simp [μ]
  have hne : μ ≠ 0 := by intro e; simp [e] at hmass
  refine ⟨K,μ,fun _ => by simp [K],⟨hne,fun x => by simp [μ],fun y => ?_⟩,?_⟩
  · cases y; simp [K]
  · intro hp
    have := hp.measure_univ
    rw [hmass] at this
    norm_num at this

end ProSto.Markov
