import ProSto.Basics.StableLevyContinuousTruncation
import ProSto.Basics.StableDomainOfAttractionTruncatedCentering

/-! The actual finite drift between discontinuous canonical and continuous
compensation. Its integrability is derived from the Lévy condition. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
noncomputable section
namespace ProSto.Basics

def stableLevyCompensationDifference (x : ℝ) : ℝ :=
  stableDomainTruncate 1 x-stableLevyContinuousTruncation x

theorem stableLevyCompensationDifference_measurable : Measurable stableLevyCompensationDifference :=
  (stableDomainTruncate_measurable 1).sub stableLevyContinuousTruncation_continuous.measurable

theorem stableLevyCompensationDifference_small (x : ℝ) (hx : |x| ≤ 1/2) :
    stableLevyCompensationDifference x = 0 := by
  rw [stableLevyCompensationDifference,stableLevyContinuousTruncation_small x hx,
    stableDomainTruncate,ite_eq_left (by linarith : |x| ≤ 1),sub_self]

theorem stableLevyCompensationDifference_abs_bound (x : ℝ) :
    |stableLevyCompensationDifference x| ≤ 2 := by
  have hh := abs_sub_le (stableDomainTruncate 1 x) 0 (stableLevyContinuousTruncation x)
  simp only [sub_zero,zero_sub,abs_neg] at hh
  have hb := add_le_add
    (stableDomainTruncate_bound 1 (by norm_num) x)
    (stableLevyContinuousTruncation_abs_le_one x)
  change |stableDomainTruncate 1 x-stableLevyContinuousTruncation x| ≤ 2
  linarith

theorem stableLevyCompensationDifference_square_bound (x : ℝ) :
    |stableLevyCompensationDifference x| ≤ 8*min 1 (x^2) := by
  by_cases hx : |x| ≤ 1/2
  · rw [stableLevyCompensationDifference_small x hx,abs_zero]
    exact mul_nonneg (by norm_num) (le_min (by norm_num) (sq_nonneg x))
  · have hs : 1/4 ≤ min (1 : ℝ) (x^2) := by
      apply le_min (by norm_num)
      nlinarith [sq_abs x,abs_nonneg x,lt_of_not_ge hx]
    exact (stableLevyCompensationDifference_abs_bound x).trans (by linarith)

theorem stableLevyCompensationDifference_integrable (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Integrable stableLevyCompensationDifference (stableLevyJumpMeasure α p) := by
  have hi : Integrable (fun x : ℝ => min 1 (x^2)) (stableLevyJumpMeasure α p) := by
    refine ⟨(by fun_prop),?_⟩
    apply (hasFiniteIntegral_iff_ofReal (Eventually.of_forall (fun x =>
      le_min (by norm_num) (sq_nonneg x)))).mpr
    exact stableLevyJumpMeasure_levy_integrability α p hα hα2 hp0 hp1
  exact (hi.const_mul 8).mono' stableLevyCompensationDifference_measurable.aestronglyMeasurable
    (Eventually.of_forall stableLevyCompensationDifference_square_bound)

def stableLevyCompensationDrift (α p : ℝ) : ℝ :=
  ∫ x, stableLevyCompensationDifference x ∂stableLevyJumpMeasure α p

end ProSto.Basics
