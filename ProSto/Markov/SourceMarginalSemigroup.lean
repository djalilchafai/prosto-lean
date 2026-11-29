import ProSto.Markov.KernelLawMeasureCompositionContraction

/-! The linear Markov semigroup on measures and the recursion of marginal
laws of the original chain, `ch-markov.tex` lines 353–361. -/

open MeasureTheory
open scoped ENNReal

namespace ProSto.Markov

variable {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E] [Countable E] [DecidableEq E]

/-- The nth transition action as a linear operator on positive measures. -/
noncomputable def markovLawOperator (K : E → E → ℝ≥0∞) (n : ℕ) :
    Measure E →ₗ[ℝ≥0∞] Measure E where
  toFun ν := sourceKernelLawMeasure K ν n
  map_add' μ ν := by
    apply Measure.ext_of_singleton
    intro y
    simp only [sourceKernelLawMeasure_singleton, Measure.add_apply, add_mul, ENNReal.tsum_add]
  map_smul' c μ := by
    apply Measure.ext_of_singleton
    intro y
    simp only [sourceKernelLawMeasure_singleton, Measure.smul_apply, smul_eq_mul,
      mul_assoc, ENNReal.tsum_mul_left, RingHom.id_apply]

/-- The identity at zero, the semigroup law and preservation of probability
hold for the actual countable measure-valued linear maps. -/
theorem markovLawOperator_semigroup (K : E → E → ℝ≥0∞) (hK : ∀ x, ∑' y, K x y = 1) :
    markovLawOperator K 0 = LinearMap.id ∧
    (∀ m n, (markovLawOperator K n).comp (markovLawOperator K m) = markovLawOperator K (m+n)) ∧
    ∀ n (ν : Measure E), IsProbabilityMeasure ν → IsProbabilityMeasure (markovLawOperator K n ν) := by
  constructor
  · apply LinearMap.ext
    intro ν
    apply Measure.ext_of_singleton
    intro y
    change sourceKernelLawMeasure K ν 0 {y} = ν {y}
    simp [sourceKernelLawMeasure_singleton, countableKernelPower, mul_ite]
  constructor
  · intro m n
    apply LinearMap.ext
    intro ν
    exact sourceKernelLawMeasure_compose K ν m n
  · intro n ν hν
    exact sourceKernelLawMeasure_probability K hK ν hν n

/-- The given initial law and one multiplication by the given transition
matrix determine every marginal of the original process. -/
theorem source_marginal_linear_recursion {Ω : Type*} [MeasurableSpace Ω]
    (S : SourceMarkovProcess Ω E) (ν : Measure E) (hν : ∀ x, S.initialLaw x = ν {x}) :
    let laws := fun n : ℕ => S.measure.map (fun ω => S.trajectory ω n)
    laws 0 = ν ∧ (∀ n, laws n = markovLawOperator S.transition n ν) ∧
    (∀ n, laws (n+1) = markovLawOperator S.transition 1 (laws n)) ∧
    ∀ η : ℕ → Measure E, η 0 = ν → (∀ n, η (n+1) = markovLawOperator S.transition 1 (η n)) →
      ∀ n, η n = laws n := by
  let laws := fun n : ℕ => S.measure.map (fun ω => S.trajectory ω n)
  have hn (n : ℕ) : laws n = markovLawOperator S.transition n ν :=
    sourceMarkov_timeLaw_eq_kernelLawMeasure S ν hν n
  obtain ⟨hzero, hcomp, _⟩ := markovLawOperator_semigroup S.transition S.transition_row_sum
  have hinit : laws 0 = ν := by rw [hn, hzero, LinearMap.id_apply]
  have hsucc (n : ℕ) : laws (n+1) = markovLawOperator S.transition 1 (laws n) := by
    rw [hn (n+1), hn n, ← hcomp n 1, LinearMap.comp_apply]
  refine ⟨hinit, hn, hsucc, ?_⟩
  intro η hη₀ hη n
  induction n with
  | zero => exact hη₀.trans hinit.symm
  | succ n ih => exact (hη n).trans ((congrArg (markovLawOperator S.transition 1) ih).trans (hsucc n).symm)

end ProSto.Markov
