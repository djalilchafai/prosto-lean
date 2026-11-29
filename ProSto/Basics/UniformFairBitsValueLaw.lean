import ProSto.Basics.UniformFairBitsDyadicKernel
import ProSto.Basics.UniformFairBitsHeadTail

/-! The actual binary series of the actual fair-bit product has the actual
restricted-Lebesgue uniform law. No desired distribution is an input. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Basics

theorem fairBitLaw_binary_product_kernel (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    (fairBitLaw.prod ν).map (fun z : Fin 2 × ℝ => ((z.1:ℕ):ℝ)/2+z.2/2) =
      uniformBinaryTransform ν := by
  let Φ := fun z : Fin 2 × ℝ => ((z.1:ℕ):ℝ)/2+z.2/2
  have hm : Measurable Φ := by fun_prop
  apply Measure.ext
  intro S hS
  rw [Measure.map_apply hm hS,Measure.prod_apply (hS.preimage hm)]
  rw [fairBitLaw,lintegral_add_measure,lintegral_smul_measure,lintegral_smul_measure,
    lintegral_dirac 0 _,lintegral_dirac 1 _]
  rw [uniformBinaryTransform,Measure.add_apply,Measure.smul_apply,Measure.smul_apply,
    Measure.map_apply (by fun_prop) hS,Measure.map_apply (by fun_prop) hS]
  congr 2
  · congr 1
    ext x
    simp [Φ]
  · congr 1
    ext x
    simp only [mem_preimage,Φ,Fin.coe_ofNat_eq_mod,Nat.cast_one]
    congr 1
    ring

theorem fairBitsValue_binary_fixed_point :
    fairBitSequenceLaw.map fairBitsValue =
      uniformBinaryTransform (fairBitSequenceLaw.map fairBitsValue) := by
  let G := fun ω : FairBitSequence => (ω 0,fairBitsValue (fairBitsTail ω))
  let Φ := fun z : Fin 2 × ℝ => ((z.1:ℕ):ℝ)/2+z.2/2
  have hmG : Measurable G :=
    (measurable_pi_apply 0).prodMk (fairBitsValue_measurable.comp fairBitsTail_measurable)
  have hmΦ : Measurable Φ := by fun_prop
  calc
    _ = (fairBitSequenceLaw.map G).map Φ := by
      rw [Measure.map_map hmΦ hmG]
      congr 1
      funext ω
      exact fairBitsValue_head_tail ω
    _ = (fairBitLaw.prod (fairBitSequenceLaw.map fairBitsValue)).map Φ := by
      rw [fairBits_head_value_joint_law]
    _ = _ := fairBitLaw_binary_product_kernel _

theorem fairBitsValue_has_uniform_law :
    HasLaw fairBitsValue uniformUnitLaw fairBitSequenceLaw := by
  refine ⟨fairBitsValue_measurable.aemeasurable,?_⟩
  apply uniformBinaryLaw_unique _ _ fairBitsValue_binary_fixed_point
  apply (ae_map_iff fairBitsValue_measurable.aemeasurable measurableSet_Icc).mpr
  exact Filter.Eventually.of_forall fairBitsValue_mem_unit

end ProSto.Basics
