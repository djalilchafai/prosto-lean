import ProSto.Markov.MetropolisFullSourceTheorem
import ProSto.Markov.SourceLongTimeReplicaSampling

/-! The MH support, return-time and ergodic consequences on the original state space. -/
open Filter MeasureTheory ProSto.Appendices
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Markov
variable {E Ω : Type*} [Countable E] [DecidableEq E] [MeasurableSpace E]
  [MeasurableSingletonClass E] [MeasurableSpace Ω]

theorem metropolis_reverse_support_and_period (m : E → ℝ) (R : E → E → ℝ)
    (positive : ∀ x, 0 < m x) (nr : ∀ x y, 0 ≤ R x y) (rows : ∀ x, ∑' y, R x y = 1)
    (symm : ∀ x y, R x y = 0 ↔ R y x = 0) :
    let K := mhHastingsEntry m R
    (∀ x y, x ≠ y → (0 < K x y ↔ 0 < R y x)) ∧ (∀ x, R x x ≤ K x x) ∧
    (RealKernelIrreducible R → RealKernelIrreducible K) ∧
    ((∀ x, sourceKernelPeriod R x = 1) → ∀ x, sourceKernelPeriod K x = 1) := by
  intro K
  refine ⟨?_,metropolis_diagonal_ge_proposal m R positive nr rows,?_,
    metropolis_source_aperiodic_of_proposal m R positive nr rows symm⟩
  · intro x y hxy
    rw [metropolis_off_diagonal_support_iff m R positive nr symm x y hxy]
    constructor
    · intro h
      exact lt_of_le_of_ne (nr y x) (fun z => h.ne' ((symm x y).mpr z.symm))
    · intro h
      exact lt_of_le_of_ne (nr x y) (fun z => h.ne' ((symm x y).mp z.symm))
  · intro h x y
    obtain ⟨n,hn,hp⟩ := h x y
    exact ⟨n,hn,metropolis_source_power_positive_of_proposal m R positive nr rows symm n x y hp⟩

theorem metropolis_original_ergodic_limits (S : SourceMarkovProcess Ω E) (μ : Measure E)
    [IsProbabilityMeasure μ] (positive : ∀ x, 0 < μ.real {x}) (R : E → E → ℝ)
    (nr : ∀ x y, 0 ≤ R x y) (rows : ∀ x, ∑' y, R x y = 1)
    (symm : ∀ x y, R x y = 0 ↔ R y x = 0) (irr : RealKernelIrreducible R)
    (original : S.transition = realKernelENN (mhHastingsEntry (fun x => μ.real {x}) R)) :
    (∀ x y, sourceKernelLeads S.transition x y) ∧
    CanonicalKernelRecurrent S.transition S.transition_row_sum ∧
    (∀ x, canonicalMeanReturnTime S.transition S.transition_row_sum x < ⊤) ∧
    (∀ f : E → ℝ, Integrable f μ → ∀ᵐ ω ∂S.measure,
      Tendsto (fun n : ℕ => pathRewardSum f n (S.trajectory ω) / (n : ℝ)) atTop (𝓝 (∫ y, f y ∂μ))) ∧
    ((∀ x, sourceKernelPeriod R x = 1) →
      Tendsto (fun n => sourceTotalVariation (S.measure.map fun ω => S.trajectory ω n) μ) atTop (𝓝 0)) := by
  let K := mhHastingsEntry (fun x => μ.real {x}) R
  have row := mhHastingsEntry_stochastic_row _ R positive nr rows
  have kn (x) := (row x).1
  have kr (x) := (row x).2.2
  have skeleton := metropolis_reverse_support_and_period _ R positive nr rows symm
  have ki : RealKernelIrreducible K := skeleton.2.2.1 irr
  have leads (x y : E) : sourceKernelLeads S.transition x y := by
    obtain ⟨n,hn,hp⟩ := ki x y
    exact ⟨n,hn,original ▸ (realKernelPower_pos_iff_countableKernelPower_pos K kn
      (realKernelPower_bounds_and_convolution_summable K kn kr).2 n x y).mp hp⟩
  have bal : SourceDetailedBalance (fun x => μ {x}) S.transition := by
    intro x y
    have h := metropolis_hastings_detailed_balance _ R positive nr rows symm x y
    rw [original]
    simpa only [Measure.real,ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (measure_ne_top μ _),realKernelENN] using congrArg ENNReal.ofReal h
  have inv := source_reversible_implies_invariant _ _ S.transition_row_sum bal
  have pr := irreducible_invariantProbability_positiveRecurrent S.transition S.transition_row_sum _
    inv (probabilityMeasure_atom_sum μ inferInstance) leads
  refine ⟨leads,pr.1,fun x => (pr.2 x).1,?_,?_⟩
  · intro f hf
    exact (sourceMarkov_probability_invariant_time_strongLaw S leads
      (fun x => (sourceStateRecurrent_iff_actual_return _ _ x).mpr (pr.1 x)) μ inferInstance inv f hf).1
  · intro aper
    let := S.probability
    let ν := S.measure.map fun ω => S.trajectory ω 0
    let : IsProbabilityMeasure ν :=
      (Measure.isProbabilityMeasure_map_iff (sourceMarkovProcess_coordinate_measurable S 0).aemeasurable).mpr inferInstance
    have z : Nonempty E := by
      by_contra! h
      have zero := S.initialLaw_sum
      simp at zero
    have lim := (doblin_two_law_stationary_substitution K kn kr ki (Classical.choice z)
      (skeleton.2.2.2 aper _) μ (original ▸ inv)).2.2 ν inferInstance
    have eq (n) : (S.measure.map fun ω => S.trajectory ω n) = sourceKernelLawMeasure (realKernelENN K) ν n := by
      rw [← original]
      exact sourceMarkov_timeLaw_eq_initialAction S n
    simpa only [eq] using lim

end ProSto.Markov
