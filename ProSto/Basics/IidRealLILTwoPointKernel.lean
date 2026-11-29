import ProSto.Basics.IidRealLILTwoPointLaw

/-! A genuine measurable probability kernel of centered two-point laws,
including the degenerate interval. No Brownian exit-law assertion is assumed.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

noncomputable section
namespace ProSto.Basics

theorem iidRealLILTwoPointLaw_measurable :
    Measurable (fun z : ℝ≥0 × ℝ≥0 => iidRealLILTwoPointLaw z.1 z.2) := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  have he : (fun z : ℝ≥0 × ℝ≥0 => iidRealLILTwoPointLaw z.1 z.2 s) =
      fun z => if z.1 + z.2 = 0 then Measure.dirac (0 : ℝ) s else
        (((z.2 / (z.1 + z.2) : ℝ≥0) : ℝ≥0∞) • Measure.dirac (-(z.1 : ℝ)) +
          ((z.1 / (z.1 + z.2) : ℝ≥0) : ℝ≥0∞) • Measure.dirac (z.2 : ℝ)) s := by
    funext z
    unfold iidRealLILTwoPointLaw
    split_ifs <;> rfl
  rw [he]
  simp only [Measure.add_apply, Measure.smul_apply, Measure.dirac_apply' _ hs, smul_eq_mul]
  apply Measurable.ite
  · exact measurableSet_eq_fun (by fun_prop) measurable_const
  · exact measurable_const
  · apply Measurable.add <;> apply Measurable.mul
    · fun_prop
    · exact (measurable_const.indicator hs).comp (by fun_prop)
    · fun_prop
    · exact (measurable_const.indicator hs).comp (by fun_prop)

def iidRealLILTwoPointKernel : Kernel (ℝ≥0 × ℝ≥0) ℝ where
  toFun z := iidRealLILTwoPointLaw z.1 z.2
  measurable' := iidRealLILTwoPointLaw_measurable

instance iidRealLILTwoPointKernel_markov : IsMarkovKernel iidRealLILTwoPointKernel where
  isProbabilityMeasure z := iidRealLILTwoPointLaw_probability z.1 z.2

end ProSto.Basics
