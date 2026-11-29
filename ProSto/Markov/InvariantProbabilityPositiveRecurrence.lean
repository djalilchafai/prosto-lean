import ProSto.Markov.CanonicalReturnProbabilityGreen
import ProSto.Markov.InvariantTransientDominatedLimit
import ProSto.Markov.IrreducibleRecurrentInvariantDichotomy

/-!
# An irreducible invariant probability forces positive recurrence

Sources: `ch-markov.tex:inv-fin` (1895–1910), the transient proof of `inv-irr`
(1881–1888), and the final assertion of `inv-irr-pos` (1937–1950). First, a
transient target has finite incoming Green potentials on the genuine chain;
finite invariant mass then vanishes there by the source dominated-convergence
argument. Irreducibility makes all invariant-probability masses positive, so
no state can be transient. The already proved recurrent representation then
gives finite mean return at every state and the reciprocal return formula.
No recurrence, Green finiteness, or model identity is an input here.
-/
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E]

/-- Source `inv-fin`, singleton form: a finite invariant measure gives zero
mass to every actual transient state, without irreducibility. -/
theorem finiteInvariantWeight_zero_at_transient [DecidableEq E]
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1)
    (μ : E → ℝ≥0∞) (hμ : InvariantENNWeight K μ) (hfinite : (∑' z, μ z) ≠ ⊤)
    (y : E) (htransient : canonicalReturnProbability K hK y y < 1) : μ y = 0 := by
  exact invariantWeight_zero_of_finite_total_and_incoming_green_finite K hK μ hμ hfinite y
    (canonicalGreen_incoming_finite_of_returnProbability_lt_one K hK y htransient)

/-- Source `inv-fin`, set form: the measure of the entire set of actual
transient states is zero. -/
theorem finiteInvariantMeasure_transientSet_zero [DecidableEq E]
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1)
    (μ : E → ℝ≥0∞) (hμ : InvariantENNWeight K μ) (hfinite : (∑' z, μ z) ≠ ⊤) :
    (Measure.sum (fun z => μ z • Measure.dirac z))
      {y | canonicalReturnProbability K hK y y < 1} = 0 := by
  rw [Measure.sum_apply _ (Set.to_countable _).measurableSet]
  apply ENNReal.tsum_eq_zero.mpr
  intro z
  by_cases hz : canonicalReturnProbability K hK z z < 1
  · rw [finiteInvariantWeight_zero_at_transient K hK μ hμ hfinite z hz]
    simp
  · simp [Measure.smul_apply, Measure.dirac_apply, hz]

/-- Recurrence in the final source assertion is derived from invariance,
finite total mass and irreducibility, using the transient DCT argument. -/
theorem irreducible_invariantProbability_recurrent [DecidableEq E]
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1)
    (μ : E → ℝ≥0∞) (hμ : InvariantENNWeight K μ) (hsum : ∑' y, μ y = 1)
    (hirr : ∀ u v : E, ∃ n : ℕ, 0 < n ∧ 0 < countableKernelPower K n u v) :
    CanonicalKernelRecurrent K hK := by
  obtain ⟨_, hnonzero⟩ := probabilityENNWeight_finite_nonzero μ hsum
  intro y
  apply (canonical_recurrentAt_iff_returnProbability_eq_one K hK y).mpr
  by_contra hne
  have htransient : canonicalReturnProbability K hK y y < 1 :=
    lt_of_le_of_ne (canonicalReturnProbability_le_one K hK y y) hne
  have hfinite : (∑' z, μ z) ≠ ⊤ := by rw [hsum]; norm_num
  have hzero := finiteInvariantWeight_zero_at_transient K hK μ hμ hfinite y htransient
  exact (ne_of_gt (invariantENNWeight_pos_of_irreducible K μ hμ hnonzero hirr y)) hzero

/-- The final assertion of `inv-irr-pos`, from the original irreducible
invariant-probability hypotheses alone, with the source return-time formula. -/
theorem irreducible_invariantProbability_positiveRecurrent [DecidableEq E]
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1)
    (μ : E → ℝ≥0∞) (hμ : InvariantENNWeight K μ) (hsum : ∑' y, μ y = 1)
    (hirr : ∀ u v : E, ∃ n : ℕ, 0 < n ∧ 0 < countableKernelPower K n u v) :
    CanonicalKernelRecurrent K hK ∧ ∀ x : E,
      canonicalMeanReturnTime K hK x < ⊤ ∧ μ x = (canonicalMeanReturnTime K hK x)⁻¹ := by
  have hrec := irreducible_invariantProbability_recurrent K hK μ hμ hsum hirr
  exact ⟨hrec, fun x => invariantProbability_eq_inv_meanReturnTime K hK μ hμ hsum hirr x (hrec x)⟩

/-- Finite mean actual return implies AE return directly from the meaning of
its ENNReal expectation. This uses measurable survival counts, not a desired
return-probability identity. -/
theorem canonical_recurrentAt_of_meanReturnTime_lt_top
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1) (x : E)
    (hmean : canonicalMeanReturnTime K hK x < ⊤) :
    ∀ᵐ ω ∂(canonicalSourceLawFrom K hK x).measure,
      ∃ n : ℕ, 0 < n ∧ ω n = x := by
  classical
  have hmeas : Measurable (returnTimeCount (actualFirstReturn x)) := by
    unfold returnTimeCount
    exact Measurable.tsum (fun n => Measurable.ite
      (measurableSet_before_actualFirstReturn x n) measurable_const measurable_const)
  have hInt : (∫⁻ ω, returnTimeCount (actualFirstReturn x) ω
      ∂(canonicalSourceLawFrom K hK x).measure) = canonicalMeanReturnTime K hK x :=
    expectedReturnDuration_eq_lintegral_optionNatToENNReal _ _
  have hfinite := ae_lt_top hmeas (hInt ▸ ne_of_lt hmean)
  filter_upwards [hfinite] with ω hω
  cases ht : actualFirstReturn x ω with
  | none =>
    have htop : returnTimeCount (actualFirstReturn x) ω = ⊤ := by
      simp [returnTimeCount, beforeReturnTime, ht]
    exact ((ne_of_lt hω) htop).elim
  | some t => exact (actualFirstReturn_isSome_iff x ω).mp ⟨t, ht⟩

/-- Full existence equivalence without an assumed recurrence hypothesis:
an irreducible kernel has an invariant probability exactly when a state has
finite mean actual return. -/
theorem irreducible_exists_invariantProbability_iff_finite_meanReturn [DecidableEq E]
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1)
    (hirr : ∀ u v : E, ∃ n : ℕ, 0 < n ∧ 0 < countableKernelPower K n u v) :
    (∃ μ : E → ℝ≥0∞, InvariantENNWeight K μ ∧ (∑' y, μ y) = 1) ↔
      ∃ x : E, canonicalMeanReturnTime K hK x < ⊤ := by
  constructor
  · rintro ⟨μ, hμ, hsum⟩
    obtain ⟨_, x, hx⟩ := probabilityENNWeight_finite_nonzero μ hsum
    exact ⟨x, (irreducible_invariantProbability_positiveRecurrent K hK μ hμ hsum hirr).2 x |>.1⟩
  · rintro ⟨x, hmean⟩
    exact ⟨normalizedReturnOccupation K hK x,
      normalizedReturnOccupation_invariant_probability K hK x
        (canonical_recurrentAt_of_meanReturnTime_lt_top K hK x hmean) hmean⟩

end ProSto.Markov
