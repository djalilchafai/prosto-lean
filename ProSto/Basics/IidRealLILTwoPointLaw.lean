import Mathlib

/-! A first primitive for the finite-variance iid LIL required by
`examen-prosto-2025-2026.tex:136–137` (the critical insurance-ruin hint).

The chosen classical proof is the randomized Skorokhod interval embedding:
represent a centered law by centered two-point exit laws, prove the actual
Brownian exit/clock construction, then apply the Brownian LIL and transfer
the resulting countable event to the original iid sequence. This file proves
only the genuine two-point probability law and its moments. It neither assumes
an embedding/LIL contract nor claims the full LIL.

The points are `-a,b`, with nonnegative endpoints. At `a=b=0` the law is
explicitly Dirac zero, so an atom at zero in the target distribution is retained.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

noncomputable section
namespace ProSto.Basics

def iidRealLILTwoPointLaw (a b : ℝ≥0) : Measure ℝ :=
  if a + b = 0 then Measure.dirac 0 else
    ((b / (a + b) : ℝ≥0) : ℝ≥0∞) • Measure.dirac (-(a : ℝ)) +
      ((a / (a + b) : ℝ≥0) : ℝ≥0∞) • Measure.dirac (b : ℝ)

instance iidRealLILTwoPointLaw_probability (a b : ℝ≥0) :
    IsProbabilityMeasure (iidRealLILTwoPointLaw a b) := by
  classical
  by_cases h : a + b = 0
  · simpa only [iidRealLILTwoPointLaw, ite_eq_left h] using
      (inferInstance : IsProbabilityMeasure (Measure.dirac (0 : ℝ)))
  · constructor
    simp only [iidRealLILTwoPointLaw, ite_eq_right h, add_apply,
      smul_apply, measure_univ, smul_eq_mul, mul_one]
    have he : b / (a + b) + a / (a + b) = 1 := by
      rw [← add_div, add_comm b a, div_self h]
    simpa only [ENNReal.coe_add, ENNReal.coe_one] using
      congrArg (fun r : ℝ≥0 => (r : ℝ≥0∞)) he

theorem iidRealLILTwoPointLaw_integrable (a b : ℝ≥0) (f : ℝ → ℝ) :
    Integrable f (iidRealLILTwoPointLaw a b) := by
  classical
  by_cases h : a + b = 0
  · rw [iidRealLILTwoPointLaw, ite_eq_left h]
    exact integrable_dirac (by simp)
  · rw [iidRealLILTwoPointLaw, ite_eq_right h]
    exact ((integrable_dirac (a := -(a : ℝ)) (f := f) (by simp)).smul_measure
      ENNReal.coe_ne_top).add_measure
      ((integrable_dirac (a := (b : ℝ)) (f := f) (by simp)).smul_measure
        ENNReal.coe_ne_top)

theorem iidRealLILTwoPointLaw_integral (a b : ℝ≥0) (f : ℝ → ℝ) :
    (∫ x, f x ∂iidRealLILTwoPointLaw a b) =
      if a + b = 0 then f 0 else
        (b : ℝ) / ((a : ℝ) + b) * f (-(a : ℝ)) +
          (a : ℝ) / ((a : ℝ) + b) * f (b : ℝ) := by
  classical
  by_cases h : a + b = 0
  · simp [iidRealLILTwoPointLaw, h]
  · rw [iidRealLILTwoPointLaw, ite_eq_right h, ite_eq_right h]
    rw [integral_add_measure
      ((integrable_dirac (a := -(a : ℝ)) (f := f) (by simp)).smul_measure
        ENNReal.coe_ne_top)
      ((integrable_dirac (a := (b : ℝ)) (f := f) (by simp)).smul_measure
        ENNReal.coe_ne_top)]
    simp only [integral_smul_measure, integral_dirac, ENNReal.coe_toReal,
      NNReal.coe_div, NNReal.coe_add, smul_eq_mul]

theorem iidRealLILTwoPointLaw_mean (a b : ℝ≥0) :
    (∫ x, x ∂iidRealLILTwoPointLaw a b) = 0 := by
  rw [iidRealLILTwoPointLaw_integral]
  split_ifs
  · rfl
  · ring

theorem iidRealLILTwoPointLaw_second_moment (a b : ℝ≥0) :
    (∫ x, x ^ 2 ∂iidRealLILTwoPointLaw a b) = (a : ℝ) * b := by
  rw [iidRealLILTwoPointLaw_integral]
  split_ifs with h
  · have hz : (a : ℝ) + (b : ℝ) = 0 := by exact_mod_cast h
    have ha : (a : ℝ) = 0 := by linarith [a.property, b.property]
    simp [ha]
  · have hz : (a : ℝ) + (b : ℝ) ≠ 0 := by exact_mod_cast h
    field_simp
    <;> ring

theorem iidRealLILTwoPointLaw_weight_cancel (a b m : ℝ≥0) :
    (((a + b) / m : ℝ≥0) : ℝ≥0∞) • iidRealLILTwoPointLaw a b =
      ((b / m : ℝ≥0) : ℝ≥0∞) • Measure.dirac (-(a : ℝ)) +
        ((a / m : ℝ≥0) : ℝ≥0∞) • Measure.dirac (b : ℝ) := by
  by_cases h : a + b = 0
  · have ha : a = 0 := by simpa using (add_eq_zero.mp h).1
    have hb : b = 0 := by simpa using (add_eq_zero.mp h).2
    simp [ha, hb]
  · rw [iidRealLILTwoPointLaw, ite_eq_right h, smul_add, smul_smul, smul_smul]
    have h1 : (a + b) / m * (b / (a + b)) = b / m := by
      by_cases hm : m = 0
      · simp [hm]
      · field_simp
    have h2 : (a + b) / m * (a / (a + b)) = a / m := by
      by_cases hm : m = 0
      · simp [hm]
      · field_simp
    simp only [← ENNReal.coe_mul, h1, h2]

end ProSto.Basics
