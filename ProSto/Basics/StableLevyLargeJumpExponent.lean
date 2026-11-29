import ProSto.Basics.StableLevySmallJumpExponent
import ProSto.Basics.StableLevyTruncatedJumpLaw

/-! Actual finite large-jump exponents use bounded canonical compensation,
including when the mark first moment is infinite. The small/large Fourier
partition recovers the original canonical Levy exponent exactly. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
namespace ProSto.Basics

def stableLevyLargeJumpRate (α ε : ℝ) : ℝ := ε^(-α)

def stableLevyLargeJumpDrift (α p ε : ℝ) : ℝ :=
  ∫ x,stableLevyContinuousTruncation x ∂stableLevyTruncatedJumpLaw α p ε

def stableLevyLargeJumpExponent (α p ε θ : ℝ) : ℂ :=
  ∫ x,stableLevyContinuousCharacteristicKernel θ x ∂stableLevyTruncatedJumpMeasure α p ε

theorem stableLevyLargeJumpExponent_normalized (α p ε θ : ℝ)
    (hα : 0 < α) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hε : 0 < ε) :
    ((stableLevyLargeJumpRate α ε : ℝ) : ℂ)*
      (charFun (stableLevyTruncatedJumpLaw α p ε) θ-1-
        (((θ*stableLevyLargeJumpDrift α p ε : ℝ) : ℂ)*Complex.I)) =
      stableLevyLargeJumpExponent α p ε θ := by
  haveI := stableLevyTruncatedJumpLaw_probability α p ε hα hp0 hp1 hε
  have hmass : (stableLevyTruncatedJumpMeasure α p ε univ).toReal = stableLevyLargeJumpRate α ε := by
    rw [stableLevyTruncatedJumpMeasure_mass α p ε hα hp0 hp1 hε,ENNReal.toReal_ofReal (rpow_pos_of_pos hε _).le]
    rfl
  have hr : stableLevyLargeJumpRate α ε ≠ 0 := (rpow_pos_of_pos hε (-α)).ne'
  have hh : ((stableLevyLargeJumpRate α ε : ℝ) : ℂ)*
      (∫ x,stableLevyContinuousCharacteristicKernel θ x ∂stableLevyTruncatedJumpLaw α p ε) =
      stableLevyLargeJumpExponent α p ε θ := by
    rw [stableLevyTruncatedJumpLaw,integral_smul_measure,ENNReal.toReal_inv,hmass,Complex.real_smul,
      Complex.ofReal_inv,← mul_assoc,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hr),MulOneClass.one_mul]
    rfl
  rw [stableDomain_continuous_fourier_identity,integral_complex_ofReal] at hh
  convert hh using 1 <;> unfold stableLevyLargeJumpDrift <;> push_cast <;> ring

theorem stableLevySmallLargeExponent_partition (α p θ : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    stableLevySmallJumpExponent α p θ+stableLevyLargeJumpExponent α p (1/2) θ =
      stableLevyContinuousCharacteristicExponent α p θ := by
  let ν := stableLevyJumpMeasure α p
  let S : Set ℝ := {x | |x| ≤ 1/2}
  have hS : MeasurableSet S := by measurability
  have he : Sᶜ = {x : ℝ | 1/2 < |x|} := by ext x;simp only [S,mem_compl_iff,mem_setOf_eq,not_le]
  have hm : ν.restrict S+stableLevyTruncatedJumpMeasure α p (1/2) = ν := by
    rw [stableLevyTruncatedJumpMeasure,← he,Measure.restrict_add_restrict_compl hS]
  have hi := stableLevyContinuousCharacteristicKernel_integrable α p θ hα hα2 hp0 hp1
  have h1 : Integrable (stableLevyContinuousCharacteristicKernel θ) (ν.restrict S) := hi.mono_measure Measure.restrict_le_self
  have h2 : Integrable (stableLevyContinuousCharacteristicKernel θ) (stableLevyTruncatedJumpMeasure α p (1/2)) := hi.mono_measure Measure.restrict_le_self
  change (∫ x,stableLevyContinuousCharacteristicKernel θ x ∂ν.restrict S)+
    (∫ x,stableLevyContinuousCharacteristicKernel θ x ∂stableLevyTruncatedJumpMeasure α p (1/2)) =
    ∫ x,stableLevyContinuousCharacteristicKernel θ x ∂ν
  rw [← integral_add_measure h1 h2,hm]

end ProSto.Basics
