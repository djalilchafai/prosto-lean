import ProSto.Markov.RecurrentMeanReturnClasses

/-!
# The positive/null invariant-measure dichotomy

Source: `ch-markov.tex:inv-irr-pos`, lines 1914–1950, under the displayed
irreducible recurrent hypotheses. Source proof order: proportional occupation
measures imply proportional mean return times; the finite case normalizes to
a unique probability, whose atoms are the reciprocal mean return times; the
infinite case forces every source invariant measure to have infinite mass.
The final source assertion *without* recurrence is deliberately outside this
endpoint and remains dependent on the transient branch of `inv-irr`.
-/
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E]

/-- All states recurrent, in the source positive-return probability-one
sense, on the actual chain constructed from the stochastic kernel. -/
def CanonicalKernelRecurrent (K : E → E → ℝ≥0∞)
    (hK : ∀ z, ∑' y, K z y = 1) : Prop :=
  ∀ x : E, ∀ᵐ ω ∂(canonicalSourceLawFrom K hK x).measure,
    ∃ n : ℕ, 0 < n ∧ ω n = x

/-- The two alternatives of `inv-irr-pos` under the source's original
irreducible recurrent hypotheses. The initial state witnesses nonemptiness of
the source state space. Singleton finiteness and nonzero mass are precisely
the chapter's measure convention, not extra invariant-measure assumptions. -/
theorem irreducible_recurrent_invariant_dichotomy [DecidableEq E]
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1)
    (hirr : ∀ u v : E, ∃ n : ℕ, 0 < n ∧ 0 < countableKernelPower K n u v)
    (hrec : CanonicalKernelRecurrent K hK) (x₀ : E) :
    ((∀ x, canonicalMeanReturnTime K hK x < ⊤) ∧
      (∃! π : E → ℝ≥0∞, InvariantENNWeight K π ∧ (∑' y, π y) = 1) ∧
      (∀ μ : E → ℝ≥0∞, InvariantENNWeight K μ → (∀ y, μ y ≠ ⊤) →
        (∃ z, 0 < μ z) → (∑' y, μ y) < ⊤) ∧
      (∀ π : E → ℝ≥0∞, InvariantENNWeight K π → (∑' y, π y) = 1 →
        ∀ x, π x = (canonicalMeanReturnTime K hK x)⁻¹)) ∨
    ((∀ x, canonicalMeanReturnTime K hK x = ⊤) ∧
      (¬ ∃ π : E → ℝ≥0∞, InvariantENNWeight K π ∧ (∑' y, π y) = 1) ∧
      (∀ μ : E → ℝ≥0∞, InvariantENNWeight K μ → (∀ y, μ y ≠ ⊤) →
        (∃ z, 0 < μ z) → (∑' y, μ y) = ⊤) ∧ Infinite E) := by
  classical
  by_cases hmean : canonicalMeanReturnTime K hK x₀ < ⊤
  · left
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x
      exact (canonicalMeanReturnTime_lt_top_iff K hK hirr x₀ x (hrec x₀) (hrec x)).mp hmean
    · exact (existsUnique_invariantProbability_iff_meanReturnTime_lt_top K hK hirr
        x₀ (hrec x₀)).mpr hmean
    · intro μ hμ hfinite hnonzero
      rw [invariantWeight_total_eq_mass_mul_meanReturnTime K hK μ hμ hfinite hnonzero
        hirr x₀ (hrec x₀)]
      exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr (hfinite x₀)) hmean
    · intro π hπ hsum x
      exact (invariantProbability_eq_inv_meanReturnTime K hK π hπ hsum hirr x (hrec x)).2
  · right
    have htop : canonicalMeanReturnTime K hK x₀ = ⊤ :=
      eq_top_iff.mpr (le_of_not_gt hmean)
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x
      exact (canonicalMeanReturnTime_eq_top_iff K hK hirr x₀ x (hrec x₀) (hrec x)).mp htop
    · rintro ⟨π, hπ, hsum⟩
      have hfinite := (invariantProbability_eq_inv_meanReturnTime K hK π hπ hsum hirr
        x₀ (hrec x₀)).1
      exact (ne_of_lt hfinite) htop
    · intro μ hμ hfinite hnonzero
      have hpos := invariantENNWeight_pos_of_irreducible K μ hμ hnonzero hirr x₀
      rw [invariantWeight_total_eq_mass_mul_meanReturnTime K hK μ hμ hfinite hnonzero
        hirr x₀ (hrec x₀), htop, ENNReal.mul_top (ne_of_gt hpos)]
    · apply not_finite_iff_infinite.mp
      intro hfinite
      let : Finite E := hfinite
      have hfin := canonicalMeanReturnTime_lt_top_of_finite K hK hirr x₀
      exact (ne_of_lt hfin) htop

end ProSto.Markov
