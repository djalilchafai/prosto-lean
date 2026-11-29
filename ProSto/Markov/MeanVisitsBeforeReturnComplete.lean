import ProSto.Markov.MeanVisitsCanonicalSourceLaw

/-!
# The four clauses of `rec-mux-inv` for the constructed Markov chain

Source: `ch-markov.tex:rec-mux-inv`, lines 1732–1816. The inputs of the final
endpoint are a countable discrete state space, stochastic transition rows and
an initial state. The law, actual positive first return and mean occupation
measure are constructed. Irreducibility and recurrence are used only in the
clauses where the course uses them. The proof stages are total mass (Tonelli),
shifted-occupation comparison and weak Markov flow, normalization and iterated
subinvariance, then recurrence and irreducibility together.
-/
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E]

/-- The occupation weight as a countable measure, rather than merely a
function of the state. It exists even without irreducibility. -/
def meanReturnOccupationMeasure (L : SourceHomogeneousMarkovPathLaw (E := E))
    (x : E) : Measure E :=
  Measure.sum fun y => meanVisitsBeforeReturn L.measure (fun n ω => ω n)
    (actualFirstReturn x) y • Measure.dirac y

omit [Countable E] in
@[simp] theorem meanReturnOccupationMeasure_singleton
    (L : SourceHomogeneousMarkovPathLaw (E := E)) (x y : E) :
    meanReturnOccupationMeasure L x {y} =
      meanVisitsBeforeReturn L.measure (fun n ω => ω n) (actualFirstReturn x) y := by
  classical
  rw [meanReturnOccupationMeasure, Measure.sum_apply _ (measurableSet_singleton y)]
  rw [tsum_eq_single y]
  · simp
  · intro z hz
    simp [hz]

/-- The total mass of the measure is the expected actual return duration. -/
theorem meanReturnOccupationMeasure_univ
    (L : SourceHomogeneousMarkovPathLaw (E := E)) (x : E) :
    meanReturnOccupationMeasure L x Set.univ =
      ∫⁻ ω, optionNatToENNReal (actualFirstReturn x ω) ∂L.measure := by
  rw [meanReturnOccupationMeasure, Measure.sum_apply _ MeasurableSet.univ]
  simpa using sourceChain_meanVisits_total L x

/-- The four numbered source clauses, assembled from stochastic transition
rows alone. `L` is the actual constructed Markov law; `μ` is its mean
occupation measure before the actual first positive return. Recurrence is
expressed by the source condition of an almost-sure positive return. -/
theorem meanVisits_beforeReturn_complete [DecidableEq E]
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1) (x : E) :
    let L := canonicalSourceLawFrom K hK x
    let μ := meanReturnOccupationMeasure L x
    (μ Set.univ = ∫⁻ ω, optionNatToENNReal (actualFirstReturn x ω) ∂L.measure) ∧
    ((∀ y, (∑' z, K z y * μ {z}) ≤ μ {y}) ∧
      ((∀ᵐ ω ∂L.measure, ∃ n : ℕ, 0 < n ∧ ω n = x) →
        ∀ y, (∑' z, K z y * μ {z}) = μ {y})) ∧
    ((∀ u v : E, ∃ n : ℕ, 0 < n ∧ 0 < countableKernelPower K n u v) →
      ∀ y, 0 < μ {y} ∧ μ {y} < ⊤) ∧
    ((∀ u v : E, ∃ n : ℕ, 0 < n ∧ 0 < countableKernelPower K n u v) →
      (∀ᵐ ω ∂L.measure, ∃ n : ℕ, 0 < n ∧ ω n = x) →
      (∀ y, 0 < μ {y} ∧ μ {y} < ⊤) ∧
      ∀ y, (∑' z, K z y * μ {z}) = μ {y}) := by
  let L := canonicalSourceLawFrom K hK x
  have hx : L.initialLaw x = 1 := canonicalSourceLawFrom_initial_self K hK x
  refine ⟨meanReturnOccupationMeasure_univ L x, ?_, ?_, ?_⟩
  · constructor
    · intro y
      simp only [meanReturnOccupationMeasure_singleton]
      exact sourceChain_meanVisits_subinvariant L x hx y
    · intro hrec y
      simp only [meanReturnOccupationMeasure_singleton]
      exact sourceChain_meanVisits_invariant_of_recurrent L x hx hrec y
  · intro hirr y
    simp only [meanReturnOccupationMeasure_singleton]
    exact sourceChain_meanVisits_pos_finite L x hx hirr y
  · intro hirr hrec
    simp only [meanReturnOccupationMeasure_singleton]
    exact sourceChain_meanVisits_irreducible_recurrent L x hx hirr hrec

end ProSto.Markov
