import Mathlib.Probability.ConditionalProbability
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Kernel.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-! Tridiagonal Toeplitz transition matrix of the simple walk on the integers,
`ch-markov.tex`, lines 277–280. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ProSto.Markov

/-- A right step has probability p and a left step has probability 1 − p. -/
noncomputable def integerWalkStepKernel (p : ℝ≥0∞) : Kernel ℤ ℤ :=
  Kernel.ofFunOfCountable fun x => p • Measure.dirac (x + 1) + (1 - p) • Measure.dirac (x - 1)

theorem integerWalkStepKernel_isMarkov (p : ℝ≥0∞) (hp : p ≤ 1) :
    IsMarkovKernel (integerWalkStepKernel p) := by
  constructor
  intro x
  constructor
  change (p • Measure.dirac (x + 1) + (1 - p) • Measure.dirac (x - 1)) univ = 1
  simp [hp]

/-- The row depends only on y − x. Hence only the two nearest-neighbor
diagonals can be nonzero, and both are constant. -/
theorem integerWalkStepKernel_diagonals (p : ℝ≥0∞) (x y : ℤ) :
    integerWalkStepKernel p x {y} =
      if y - x = 1 then p else if y - x = -1 then 1 - p else 0 := by
  change (p • Measure.dirac (x + 1) + (1 - p) • Measure.dirac (x - 1)) {y} = _
  rw [Measure.add_apply]
  simp only [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply,
    Set.indicator_apply, Set.mem_singleton_iff, Pi.one_apply]
  split_ifs <;> first | omega | simp_all

theorem integerWalkStepKernel_toeplitz (p : ℝ≥0∞) (x y k : ℤ) :
    integerWalkStepKernel p (x + k) {y + k} = integerWalkStepKernel p x {y} := by
  simp only [integerWalkStepKernel_diagonals, add_sub_add_right_eq_sub]

/-- If the next position is the present position plus an independent
nearest-neighbor increment, its actual conditional transition probability
at every occupied state equals the corresponding matrix entry. -/
theorem integerWalkStepKernel_conditional_transition {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X D : Ω → ℤ) (hX : Measurable X)
    (hD : Measurable D) (hi : IndepFun X D P) (p : ℝ≥0∞)
    (hLaw : P.map D = integerWalkStepKernel p 0) (x y : ℤ) (hx : 0 < P (X ⁻¹' {x})) :
    P[{ω | X ω + D ω = y} | X ⁻¹' {x}] = integerWalkStepKernel p x {y} := by
  have he : (X ⁻¹' {x}) ∩ {ω | X ω + D ω = y} =
      (X ⁻¹' {x}) ∩ (D ⁻¹' {y - x}) := by
    ext ω
    change (X ω = x ∧ X ω + D ω = y) ↔ (X ω = x ∧ D ω = y - x)
    omega
  have hμ : P (D ⁻¹' {y-x}) = integerWalkStepKernel p 0 {y-x} := by
    rw [← Measure.map_apply hD (measurableSet_singleton _), hLaw]
  rw [cond_apply (hX (measurableSet_singleton x)), he,
    hi.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton _) (measurableSet_singleton _),
    ← mul_assoc, ENNReal.inv_mul_cancel hx.ne' (measure_ne_top _ _), one_mul, hμ]
  simp only [integerWalkStepKernel_diagonals, sub_zero]

end ProSto.Markov
