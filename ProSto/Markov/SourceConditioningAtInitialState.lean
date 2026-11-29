import ProSto.Markov.GeometricVisitsSourceTheorem
import ProSto.Markov.SourceMarkovProcessLawTransfer

/-! Conditioning the original Markov chain on a positive initial atom,
`ch-markov.tex` lines 416–423. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ProSto.Markov

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
  [MeasurableSingletonClass E] [Countable E] [DecidableEq E]

omit [Countable E] [DecidableEq E] in
/-- Conditional probabilities and expectations on the original space. A
variable is integrable under the conditional law precisely when it is
integrable on the conditioning event under the original law. -/
theorem source_initial_conditional_probability_expectation
    (S : SourceMarkovProcess Ω E) (x : E) (hx : 0 < S.initialLaw x)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] :
    let C := {ω | S.trajectory ω 0 = x}
    IsProbabilityMeasure (sourceInitialCondition S x) ∧
    (∀ A : Set Ω, sourceInitialCondition S x A = S.measure (C ∩ A) / S.initialLaw x) ∧
    (∀ Z : Ω → V, Integrable Z (sourceInitialCondition S x) ↔ IntegrableOn Z C S.measure) ∧
    ∀ Z : Ω → V, (∫ ω, Z ω ∂sourceInitialCondition S x) =
      (S.initialLaw x).toReal⁻¹ • ∫ ω in C, Z ω ∂S.measure := by
  let C := {ω | S.trajectory ω 0 = x}
  have hm : MeasurableSet C := (measurableSet_singleton x).preimage (sourceMarkovProcess_coordinate_measurable S 0)
  have hc : S.measure C = S.initialLaw x := S.initial_atom x
  let := S.probability
  have hf : S.initialLaw x ≠ ∞ := hc ▸ measure_ne_top S.measure C
  have hnorm : sourceInitialCondition S x = (S.initialLaw x)⁻¹ • S.measure.restrict C := by
    unfold sourceInitialCondition ProbabilityTheory.cond
    rw [S.initial_atom]
  have hprob (A : Set Ω) : sourceInitialCondition S x A = S.measure (C ∩ A) / S.initialLaw x := by
    rw [sourceInitialCondition, cond_apply hm, hc, div_eq_mul_inv, mul_comm]
  refine ⟨⟨?_⟩, hprob, ?_, ?_⟩
  · rw [hprob, Set.inter_univ, hc, ENNReal.div_self hx.ne' hf]
  · intro Z
    rw [hnorm, integrable_smul_measure (ENNReal.inv_ne_zero.mpr hf) (ENNReal.inv_ne_top.mpr hx.ne')]
    rfl
  · intro Z
    rw [hnorm, integral_smul_measure, ENNReal.toReal_inv]

/-- Conditioning produces a primitive chain on the same sample space and
with precisely the original trajectory and transitions. The new initial
law is the point mass at x, and the entire path law is the law from x. -/
theorem source_initial_condition_gives_point_start (S : SourceMarkovProcess Ω E)
    (x : E) (hx : 0 < S.initialLaw x) :
    ∃ R : SourceMarkovProcess Ω E,
      R.measure = sourceInitialCondition S x ∧ R.trajectory = S.trajectory ∧ R.transition = S.transition ∧
      R.initialLaw = (fun z => if z = x then 1 else 0) ∧
      R.measure.map R.trajectory = (canonicalSourceLawFrom S.transition S.transition_row_sum x).measure := by
  let L := canonicalSourceLawFrom S.transition S.transition_row_sum x
  have hprob := (source_initial_conditional_probability_expectation (V := ℝ) S x hx).1
  have hmap := sourceInitialCondition_trajectory_law S x hx
  let R := sourceMarkovProcess_of_trajectory_law (sourceInitialCondition S x) hprob
    S.trajectory S.measurable_trajectory L hmap
  refine ⟨R, rfl, rfl, rfl, ?_, hmap⟩
  funext z
  by_cases hz : z = x <;> simp [R, sourceMarkovProcess_of_trajectory_law, L, canonicalSourceLawFrom,
    canonicalSourceLaw, hz]

end ProSto.Markov
