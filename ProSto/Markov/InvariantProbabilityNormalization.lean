import ProSto.Markov.InvariantProbabilityReturnFormula

/-!
# Normalization and uniqueness of the recurrent invariant probability

Source: `ch-markov.tex:inv-irr-pos`, lines 1914–1950. Normalizing the actual
occupation by its finite total mass constructs an invariant probability.
Conversely, the source representation gives the reciprocal mean-return
formula and uniqueness. Recurrence is kept as its original source hypothesis.
-/
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E]

/-- The probability obtained by normalizing actual return occupation. -/
def normalizedReturnOccupation (K : E → E → ℝ≥0∞)
    (hK : ∀ z, ∑' y, K z y = 1) (x y : E) : ℝ≥0∞ :=
  canonicalReturnOccupationWeight K hK x y / canonicalMeanReturnTime K hK x

/-- Finite mean return normalizes occupation into an invariant probability
under the recurrent source hypotheses. -/
theorem normalizedReturnOccupation_invariant_probability
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1) (x : E)
    (hrec : ∀ᵐ ω ∂(canonicalSourceLawFrom K hK x).measure,
      ∃ n : ℕ, 0 < n ∧ ω n = x)
    (hmean : canonicalMeanReturnTime K hK x < ⊤) :
    InvariantENNWeight K (normalizedReturnOccupation K hK x) ∧
      (∑' y, normalizedReturnOccupation K hK x y) = 1 := by
  have hR : InvariantENNWeight K (canonicalReturnOccupationWeight K hK x) :=
    sourceChain_meanVisits_invariant_of_recurrent (canonicalSourceLawFrom K hK x) x
      (canonicalSourceLawFrom_initial_self K hK x) hrec
  have hDpos : canonicalMeanReturnTime K hK x ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (by norm_num) (one_le_canonicalMeanReturnTime K hK x))
  constructor
  · intro y
    unfold normalizedReturnOccupation
    simp only [div_eq_mul_inv, ← mul_assoc]
    rw [ENNReal.tsum_mul_right, hR y]
  · unfold normalizedReturnOccupation
    simp only [div_eq_mul_inv]
    rw [ENNReal.tsum_mul_right, ← canonicalMeanReturnTime_eq_tsum]
    exact ENNReal.mul_inv_cancel hDpos (ne_of_lt hmean)

/-- Any invariant probability equals the constructed normalized occupation;
this is uniqueness, with the desired identity derived rather than assumed. -/
theorem invariantProbability_eq_normalizedReturnOccupation [DecidableEq E]
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1)
    (μ : E → ℝ≥0∞) (hμ : InvariantENNWeight K μ) (hsum : ∑' y, μ y = 1)
    (hirr : ∀ u v : E, ∃ n : ℕ, 0 < n ∧ 0 < countableKernelPower K n u v)
    (x : E)
    (hrec : ∀ᵐ ω ∂(canonicalSourceLawFrom K hK x).measure,
      ∃ n : ℕ, 0 < n ∧ ω n = x) :
    μ = normalizedReturnOccupation K hK x := by
  obtain ⟨hfinite, hnonzero⟩ := probabilityENNWeight_finite_nonzero μ hsum
  have hKac := invariantProbability_eq_inv_meanReturnTime K hK μ hμ hsum hirr x hrec
  funext y
  rw [invariantWeight_eq_scaled_canonicalReturnOccupation K hK μ hμ
    hfinite hnonzero hirr x hrec y, hKac.2]
  exact mul_comm _ _

/-- Under the source's irreducible recurrent hypotheses, finite mean return
is equivalent to existence of a unique invariant probability. -/
theorem existsUnique_invariantProbability_iff_meanReturnTime_lt_top [DecidableEq E]
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1)
    (hirr : ∀ u v : E, ∃ n : ℕ, 0 < n ∧ 0 < countableKernelPower K n u v)
    (x : E)
    (hrec : ∀ᵐ ω ∂(canonicalSourceLawFrom K hK x).measure,
      ∃ n : ℕ, 0 < n ∧ ω n = x) :
    (∃! μ : E → ℝ≥0∞, InvariantENNWeight K μ ∧ (∑' y, μ y) = 1) ↔
      canonicalMeanReturnTime K hK x < ⊤ := by
  constructor
  · rintro ⟨μ, hμ, _⟩
    exact (invariantProbability_eq_inv_meanReturnTime K hK μ hμ.1 hμ.2 hirr x hrec).1
  · intro hmean
    refine ⟨normalizedReturnOccupation K hK x,
      normalizedReturnOccupation_invariant_probability K hK x hrec hmean, ?_⟩
    intro μ hμ
    exact invariantProbability_eq_normalizedReturnOccupation K hK μ hμ.1 hμ.2 hirr x hrec

end ProSto.Markov
