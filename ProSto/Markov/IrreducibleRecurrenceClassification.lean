import ProSto.Markov.KernelPowerGreenCommunication
import ProSto.Markov.IrreducibleTransientInvariantMeasures

/-!
# Irreducible recurrence/transience alternatives from stochastic K

Source: `ch-markov.tex`, communicating-state decomposition 864–906 and
irreducible alternatives 933–949, used by `inv-irr:1818–1845`. Finite incoming
Green potential at one transient state transfers to the diagonal of every
state communicating with it. The actual first-hit Green formula then makes
all these states transient. If no state is transient, every actual
self-return probability is one. No classification premise is assumed.
-/
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] [DecidableEq E]

/-- Finite diagonal Green potential forces actual self-return probability
below one on the genuine chain. -/
theorem canonicalReturnProbability_lt_one_of_green_diag_finite
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1) (x : E)
    (hgreen : kernelGreenPotential K x x ≠ ⊤) :
    canonicalReturnProbability K hK x x < 1 := by
  have hle : kernelGreenPotentialStar K x x ≤ kernelGreenPotential K x x :=
    ENNReal.tsum_comp_le_tsum_of_injective Nat.succ_injective
      (fun n => countableKernelPower K n x x)
  have hstar : kernelGreenPotentialStar K x x ≠ ⊤ := ne_top_of_le_ne_top hgreen hle
  exact returnProbability_self_lt_one_of_diagonal_ne_top K
    (fun z => (canonicalSourceLawFrom K hK z).measure) (actualFirstReturn (E := E))
    (canonicalSourceLawFrom_marginal K hK) actualFirstReturn_isFirstHitFamily
    (canonicalSourceLawFrom_strongMarkovAtActualFirstHit K hK) x hstar

/-- A state leading to a transient state is transient when it also lies in
the same irreducible communicating class; here the needed positive path is
supplied directly by irreducibility. -/
theorem irreducible_transient_of_transient_state
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1)
    (hirr : ∀ u v : E, ∃ n : ℕ, 0 < n ∧ 0 < countableKernelPower K n u v)
    (y : E) (hy : canonicalReturnProbability K hK y y < 1) :
    CanonicalKernelTransient K hK := by
  intro x
  have hxy := canonicalGreen_incoming_finite_of_returnProbability_lt_one K hK y hy x
  obtain ⟨m, _, hm⟩ := hirr x y
  have hxx := kernelGreenPotential_diag_finite_of_entry_finite_of_accessible K x y hxy ⟨m, hm⟩
  exact canonicalReturnProbability_lt_one_of_green_diag_finite K hK x hxx

/-- The two global alternatives in `inv-irr` are derived from the original
irreducible stochastic-kernel inputs, and are mutually exclusive. -/
theorem irreducible_recurrent_or_transient
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1)
    (hirr : ∀ u v : E, ∃ n : ℕ, 0 < n ∧ 0 < countableKernelPower K n u v)
    (x₀ : E) :
    (CanonicalKernelRecurrent K hK ∨ CanonicalKernelTransient K hK) ∧
      ¬ (CanonicalKernelRecurrent K hK ∧ CanonicalKernelTransient K hK) := by
  constructor
  · by_cases hx : canonicalReturnProbability K hK x₀ x₀ < 1
    · exact Or.inr (irreducible_transient_of_transient_state K hK hirr x₀ hx)
    · left
      intro y
      apply (canonical_recurrentAt_iff_returnProbability_eq_one K hK y).mpr
      have hy : ¬ canonicalReturnProbability K hK y y < 1 := by
        intro hy
        exact hx (irreducible_transient_of_transient_state K hK hirr y hy x₀)
      exact le_antisymm (canonicalReturnProbability_le_one K hK y y) (le_of_not_gt hy)
  · rintro ⟨hrec, htransient⟩
    have hone := (canonical_recurrentAt_iff_returnProbability_eq_one K hK x₀).mp (hrec x₀)
    have hlt := htransient x₀
    rw [hone] at hlt
    exact (lt_irrefl _ hlt)

end ProSto.Markov
