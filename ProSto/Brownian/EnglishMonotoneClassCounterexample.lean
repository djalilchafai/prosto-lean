import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic
import Mathlib.Basic.ENNReal.Real

/-! The English functional-monotone-class footnote incorrectly makes
independence of one fixed event a vector-space condition. Four equiprobable
outcomes give an actual bounded-variable countermodel. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace ProSto.Brownian.EnglishMonotoneClass
noncomputable section
attribute [local instance] Classical.propDecidable

def law : Measure (Fin 4) := ∑ i : Fin 4, (1 / 4 : ℝ≥0∞) • Measure.dirac i

def left (i : Fin 4) : ℝ := if i.val < 2 then 0 else 1
def right (i : Fin 4) : ℝ := if i.val % 2 = 0 then 0 else 1
def parity (i : Fin 4) : ℝ := if left i + right i = 1 then 1 else 0
def event : Set (Fin 4) := {i | parity i = 1}

lemma law_apply (s : Set (Fin 4)) : law s =
    (1 / 4 : ℝ≥0∞) * (if (0 : Fin 4) ∈ s then 1 else 0) +
    (1 / 4 : ℝ≥0∞) * (if (1 : Fin 4) ∈ s then 1 else 0) +
    (1 / 4 : ℝ≥0∞) * (if (2 : Fin 4) ∈ s then 1 else 0) +
    (1 / 4 : ℝ≥0∞) * (if (3 : Fin 4) ∈ s then 1 else 0) := by
  simp [law, Fin.sum_univ_succ, Measure.smul_apply, Measure.dirac_apply,
    MeasurableSet.of_discrete, Set.indicator_apply, add_assoc]

instance : IsProbabilityMeasure law := ⟨by
  simp only [law_apply, Set.mem_univ, ite_true, mul_one]
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  norm_num [ENNReal.toReal_add]⟩

lemma measurable_left : Measurable left := measurable_of_countable _
lemma measurable_right : Measurable right := measurable_of_countable _
lemma measurable_parity : Measurable parity := measurable_of_countable _

lemma left_independent : IndepFun left parity law := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t _ _
  rw [law_apply, law_apply, law_apply]
  norm_num [left, right, parity]
  by_cases h0s : (0 : ℝ) ∈ s <;> by_cases h1s : (1 : ℝ) ∈ s <;>
    by_cases h0t : (0 : ℝ) ∈ t <;> by_cases h1t : (1 : ℝ) ∈ t <;>
    simp only [h0s, h1s, h0t, h1t, ite_true, ite_false, mul_one, mul_zero, add_zero, zero_add, zero_mul] <;>
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp <;>
    norm_num [ENNReal.toReal_add]

lemma right_independent : IndepFun right parity law := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t _ _
  rw [law_apply, law_apply, law_apply]
  norm_num [left, right, parity]
  by_cases h0s : (0 : ℝ) ∈ s <;> by_cases h1s : (1 : ℝ) ∈ s <;>
    by_cases h0t : (0 : ℝ) ∈ t <;> by_cases h1t : (1 : ℝ) ∈ t <;>
    simp only [h0s, h1s, h0t, h1t, ite_true, ite_false, mul_one, mul_zero, add_zero, zero_add, zero_mul] <;>
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp <;>
    norm_num [ENNReal.toReal_add]

lemma sum_not_independent : ¬ IndepFun (fun i => left i + right i) parity law := by
  intro h
  have hh := h.measure_inter_preimage_eq_mul ({1} : Set ℝ) ({1} : Set ℝ)
    (measurableSet_singleton 1) (measurableSet_singleton 1)
  have hr := congrArg ENNReal.toReal hh
  norm_num [law_apply, left, right, parity, ENNReal.toReal_add] at hr

lemma parity_indicator : parity = event.indicator (fun _ => (1 : ℝ)) := by
  funext i
  simp only [event, mem_setOf_eq, Set.indicator_apply, parity]
  split_ifs <;> norm_num at *

/-- All three variables are bounded and measurable; the fixed comparison
variable is literally the indicator of an event of probability 1/2. -/
theorem original_bounded_counterexample :
    IsProbabilityMeasure law ∧ Measurable left ∧ Measurable right ∧
    MeasurableSet event ∧ law event = 1 / 2 ∧
    (∀ i, |left i| ≤ 1 ∧ |right i| ≤ 1) ∧
    IndepFun left (event.indicator (fun _ => (1 : ℝ))) law ∧
    IndepFun right (event.indicator (fun _ => (1 : ℝ))) law ∧
    ¬ IndepFun (fun i => left i + right i) (event.indicator (fun _ => (1 : ℝ))) law := by
  rw [← parity_indicator]
  refine ⟨inferInstance, measurable_left, measurable_right, MeasurableSet.of_discrete, ?_,
    ?_, left_independent, right_independent, sum_not_independent⟩
  · norm_num [law_apply, event, parity, left, right]
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    norm_num [ENNReal.toReal_add]
  · intro i
    simp only [left, right]
    split_ifs <;> norm_num
end
end ProSto.Brownian.EnglishMonotoneClass
