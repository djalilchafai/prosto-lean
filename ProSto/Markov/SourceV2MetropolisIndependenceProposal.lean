import ProSto.Markov.SourceScatteredExamplesK2
import ProSto.Markov.SourceReversibleProposalAcceptance

/-! Corrected source v2, `ch-markov.tex` lines 3238–3239: the
Metropolis–Hastings construction "peut même fournir une chaîne irréductible
récurrente positive apériodique explicite qui admet μ comme mesure
réversible", for every law μ charging every state of a countable space E.

The explicit proposal is the independence proposal `R x y = μ y`. It
satisfies every hypothesis of the companion endpoint
`source_metropolis_explicit_ergodic_reversible_chain` (stochastic, symmetric
support, irreducible in one step, period one through self-loops), and since μ
is `R`-reversible the Metropolis–Hastings kernel equals `R` itself
(`metropolis_reversible_proposal_fixed`). -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section
namespace ProSto.Markov

section
variable {E : Type*} [Countable E] [DecidableEq E] [MeasurableSpace E] [MeasurableSingletonClass E]

omit [MeasurableSpace E] [MeasurableSingletonClass E] in
/-- The independence proposal `R x y = μ y` satisfies all hypotheses of the
Metropolis–Hastings companion endpoint, and its Metropolis–Hastings kernel is
`R` itself. -/
theorem metropolis_independence_proposal_hypotheses
    (μ : E → ℝ) (hμ : ∀ x, 0 < μ x) (hμlaw : HasSum μ 1) :
    let R : E → E → ℝ := fun _ y => μ y
    (∀ x y, 0 ≤ R x y) ∧ (∀ x, ∑' y, R x y = 1) ∧ (∀ x y, R x y = 0 ↔ R y x = 0) ∧
      RealKernelIrreducible R ∧ (∀ x, sourceKernelPeriod R x = 1) ∧
      mhHastingsEntry μ R = R := by
  intro R
  have hnn : ∀ x y, 0 ≤ R x y := fun _ y => (hμ y).le
  have hrow : ∀ x, ∑' y, R x y = 1 := fun _ => hμlaw.tsum_eq
  have hsupp : ∀ x y, R x y = 0 ↔ R y x = 0 := fun x y =>
    ⟨fun h => absurd h (hμ y).ne', fun h => absurd h (hμ x).ne'⟩
  have hirr : RealKernelIrreducible R := fun x y =>
    ⟨1, le_rfl, by simpa [realKernelPower, realKernelComp, R] using hμ y⟩
  have haper : ∀ x, sourceKernelPeriod R x = 1 := fun z =>
    sourceKernelPeriod_one_of_self_loop R hnn hrow hirr (x := z) (hμ z) z
  have hbal : ∀ x y, μ x * R x y = μ y * R y x := fun x y => by simp only [R]; ring
  exact ⟨hnn, hrow, hsupp, hirr, haper,
    (metropolis_reversible_proposal_fixed μ R hμ hnn hrow hbal).2⟩

/-- Corrected source v2, `ch-markov.tex` lines 3238–3239: for every law μ > 0
on a countable space there is an explicit proposal (namely `R x y = μ y`)
satisfying all hypotheses of `source_metropolis_explicit_ergodic_reversible_chain`,
whose Metropolis–Hastings kernel `P` is stochastic, μ-reversible,
irreducible, recurrent, positive recurrent (finite mean return times) and
aperiodic. -/
theorem metropolis_exists_ergodic_reversible_proposal
    (μ : E → ℝ) (hμ : ∀ x, 0 < μ x) (hμlaw : HasSum μ 1) :
    ∃ R : E → E → ℝ, (∀ x y, R x y = μ y) ∧
      (∀ x y, 0 ≤ R x y) ∧ (∀ x, ∑' y, R x y = 1) ∧ (∀ x y, R x y = 0 ↔ R y x = 0) ∧
      RealKernelIrreducible R ∧ (∀ x, sourceKernelPeriod R x = 1) ∧
      mhHastingsEntry μ R = R ∧
      let P := mhHastingsEntry μ R
      (∀ x, HasSum (P x) 1 ∧ ∀ y, 0 ≤ P x y) ∧
      (∀ x y, μ x * P x y = μ y * P y x) ∧
      ∃ hK : ∀ x, ∑' y, realKernelENN P x y = 1,
        (∀ x y, sourceKernelLeads (realKernelENN P) x y) ∧
        CanonicalKernelRecurrent (realKernelENN P) hK ∧
        (∀ x, canonicalMeanReturnTime (realKernelENN P) hK x < ⊤) ∧
        ∀ x, sourceKernelPeriod P x = 1 := by
  obtain ⟨hnn, hrow, hsupp, hirr, haper, hfix⟩ :=
    metropolis_independence_proposal_hypotheses μ hμ hμlaw
  exact ⟨fun _ y => μ y, fun _ _ => rfl, hnn, hrow, hsupp, hirr, haper, hfix,
    source_metropolis_explicit_ergodic_reversible_chain μ _ hμ hμlaw hnn hrow hsupp hirr haper⟩

end

end ProSto.Markov
