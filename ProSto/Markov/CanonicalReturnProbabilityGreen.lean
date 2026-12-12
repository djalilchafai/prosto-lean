import ProSto.Markov.ConstructCmActualFirstHitStrongMarkov
import ProSto.Markov.GeometricReturnCount

/-!
# Actual return probabilities and transient Green finiteness

Source: `ch-markov.tex:MarkovGH`, diagonal return classification, used in
`inv-irr:1881–1888`. The old geometric-return and first-hit formulas are now
instantiated on the genuine chain: marginals, first hit and strong Markov
have all been derived from stochastic K. No probabilistic model identities
remain assumptions of these endpoints.
-/
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E]

/-- The source `ρ(x,y)` on the actual canonical chain and actual positive hit. -/
def canonicalReturnProbability (K : E → E → ℝ≥0∞)
    (hK : ∀ z, ∑' y, K z y = 1) (x y : E) : ℝ≥0∞ :=
  returnProbability (fun z => (canonicalSourceLawFrom K hK z).measure)
    (actualFirstReturn (E := E)) x y

omit [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] in
/-- The actual positive-hit event is the observable event of a positive visit. -/
theorem actualFirstHitEvent_eq_positiveVisit (x : E) :
    firstHitAtYEvent (actualFirstReturn x) x =
      {ω : ℕ → E | ∃ n : ℕ, 0 < n ∧ ω n = x} := by
  ext ω
  constructor
  · rintro ⟨t, ht, _⟩
    have hfirst := actualFirstReturn_isFirstHitFamily x ω
    simp only [IsFirstHitTime, ht] at hfirst
    exact ⟨t, hfirst.1, hfirst.2.1⟩
  · intro h
    obtain ⟨t, ht⟩ := (actualFirstReturn_isSome_iff x ω).mpr h
    have hfirst := actualFirstReturn_isFirstHitFamily x ω
    simp only [IsFirstHitTime, ht] at hfirst
    exact ⟨t, ht, hfirst.2.1⟩

/-- The probability-one source definition of recurrence equals the AE
positive-return condition used in the occupation theorem. -/
theorem canonical_recurrentAt_iff_returnProbability_eq_one [DecidableEq E]
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1) (x : E) :
    (∀ᵐ ω ∂(canonicalSourceLawFrom K hK x).measure,
      ∃ n : ℕ, 0 < n ∧ ω n = x) ↔ canonicalReturnProbability K hK x x = 1 := by
  let := (canonicalSourceLawFrom K hK x).probability
  rw [ae_iff]
  change (canonicalSourceLawFrom K hK x).measure
    ({ω : ℕ → E | ∃ n : ℕ, 0 < n ∧ ω n = x}ᶜ) = 0 ↔ _
  rw [← actualFirstHitEvent_eq_positiveVisit]
  exact prob_compl_eq_zero_iff (firstHitAtYEvent_measurable (actualFirstReturn (E := E)) x
    actualFirstReturn_isFirstHitFamily)

/-- Actual positive hitting probabilities are at most one. -/
theorem canonicalReturnProbability_le_one [DecidableEq E]
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1) (x y : E) :
    canonicalReturnProbability K hK x y ≤ 1 := by
  exact returnProbability_le_one (fun z => (canonicalSourceLawFrom K hK z).measure)
    (actualFirstReturn (E := E)) (fun z => (canonicalSourceLawFrom K hK z).probability) x y

/-- The geometric-return formula on the actual chain proves diagonal Green
finiteness when the actual self-return probability is below one. -/
theorem canonicalGreenStar_finite_of_returnProbability_lt_one [DecidableEq E]
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1) (x : E)
    (hρ : canonicalReturnProbability K hK x x < 1) :
    kernelGreenPotentialStar K x x < ⊤ := by
  exact (kernelGreenPotentialStar_eq_geometric_return_mean K
    (fun z => (canonicalSourceLawFrom K hK z).measure) (actualFirstReturn (E := E)) x
    (canonicalSourceLawFrom K hK x).probability actualFirstReturn_isFirstHitFamily
    (canonicalSourceLawFrom_strongMarkovAtActualFirstHit K hK)
    (canonicalSourceLawFrom_marginal K hK) hρ).2

/-- A transient target has finite incoming Green potential from every state,
using the source first-hit factorization and probability bound. -/
theorem canonicalGreen_incoming_finite_of_returnProbability_lt_one [DecidableEq E]
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1) (y : E)
    (hρ : canonicalReturnProbability K hK y y < 1) (x : E) :
    kernelGreenPotential K x y ≠ ⊤ := by
  have hdiag := ne_of_lt (canonicalGreenStar_finite_of_returnProbability_lt_one K hK y hρ)
  have hstar := kernelGreenPotentialStar_ne_top_of_diagonal_ne_top K
    (fun z => (canonicalSourceLawFrom K hK z).measure) (actualFirstReturn (E := E))
    (canonicalSourceLawFrom_marginal K hK)
    (fun z => (canonicalSourceLawFrom K hK z).probability) actualFirstReturn_isFirstHitFamily
    (canonicalSourceLawFrom_strongMarkovAtActualFirstHit K hK) y x hdiag
  have hsplit : kernelGreenPotential K x y = countableKernelPower K 0 x y +
      kernelGreenPotentialStar K x y := tsum_eq_zero_add' CompleteLattice.summable
  rw [hsplit]
  apply ENNReal.add_ne_top.mpr
  refine ⟨?_, hstar⟩
  by_cases hxy : x = y <;> simp [countableKernelPower, hxy]

end ProSto.Markov
