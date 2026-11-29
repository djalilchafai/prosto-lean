import ProSto.Markov.SourceWeakMarkovComplete
import Mathlib.Probability.ConditionalProbability

/-! The three deterministic-time conditional identities in `ch-markov.tex`,
lines 620–629. Mathlib's conditional measure is used directly on the state
event. Its zero-measure convention permits the three equalities also at null
states. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section
namespace ProSto.Markov

variable {Ω E : Type*} [MeasurableSpace Ω] [Countable E]
  [MeasurableSpace E] [MeasurableSingletonClass E]

/-- Specializing a stopping time to m identifies the past, endpoint, shifted
path and conditioning measure simultaneously on the original sample space. -/
theorem constantTime_markov_specialization (S : SourceMarkovProcess Ω E) (m : ℕ) (x : E) :
    (isStoppingTime_const (sourceMarkovProcessFiltration S) m).measurableSpace =
        sourceMarkovProcessFiltration S m ∧
    sourceMarkovEndpointEvent S (fun _ => (m : WithTop ℕ)) x = {ω | S.trajectory ω m = x} ∧
    sourceMarkovStoppedShift S (fun _ => (m : WithTop ℕ)) x =
        (fun ω n => S.trajectory ω (m + n)) ∧
    sourceMarkovConditionedMeasure S (fun _ => (m : WithTop ℕ)) x =
        S.measure[|{ω | S.trajectory ω m = x}] := by
  exact ⟨IsStoppingTime.measurableSpace_const _ _, sourceMarkovEndpointEvent_const S m x,
    sourceMarkovStoppedShift_const S m x, sourceMarkovConditionedMeasure_const S m x⟩

/-- The three displayed formulas, with a measurable nonnegative real path
test for the second identity and bounded real path and past tests for the
third. The positive-mass case is ordinary conditional probability. -/
theorem constantTime_markov_conditional_formulas (S : SourceMarkovProcess Ω E) (m : ℕ) (x : E) :
    let Q := S.measure[|{ω | S.trajectory ω m = x}]
    let Px := (canonicalSourceLawFrom S.transition S.transition_row_sum x).measure
    let Y := fun ω n => S.trajectory ω (m + n)
    (∀ A : Set Ω, MeasurableSet[sourceMarkovProcessFiltration S m] A →
      ∀ C : Set (ℕ → E), MeasurableSet C → Q (Y ⁻¹' C ∩ A) = Px C * Q A) ∧
    (∀ A : Set Ω, MeasurableSet[sourceMarkovProcessFiltration S m] A →
      ∀ f : (ℕ → E) → ℝ, Measurable f → (∀ z, 0 ≤ f z) →
        (∫⁻ ω, A.indicator (fun ω => ENNReal.ofReal (f (Y ω))) ω ∂Q) =
          (∫⁻ z, ENNReal.ofReal (f z) ∂Px) * Q A) ∧
    (∀ Z : Ω → ℝ, Measurable[sourceMarkovProcessFiltration S m] Z →
      (∃ M : ℝ, 0 ≤ M ∧ ∀ ω, ‖Z ω‖ ≤ M) →
      ∀ f : (ℕ → E) → ℝ, Measurable f → (∃ M : ℝ, 0 ≤ M ∧ ∀ z, ‖f z‖ ≤ M) →
        (∫ ω, f (Y ω) * Z ω ∂Q) = (∫ z, f z ∂Px) * (∫ ω, Z ω ∂Q)) := by
  dsimp only
  by_cases hzero : S.measure {ω | S.trajectory ω m = x} = 0
  · have hQ : S.measure[|{ω | S.trajectory ω m = x}] = 0 := by
      rw [ProbabilityTheory.cond, Measure.restrict_eq_zero.mpr hzero, smul_zero]
    simp [hQ]
  · have h := sourceMarkov_weakMarkov S m x hzero
    exact ⟨h.2.2.2.2.1, sourceMarkov_weak_nonnegative_real S m x hzero, h.2.2.2.2.2.2⟩

end ProSto.Markov
