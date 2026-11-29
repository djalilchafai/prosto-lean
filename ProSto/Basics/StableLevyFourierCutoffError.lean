import ProSto.Basics.StableLevyContinuousCharacteristicKernel
import ProSto.Basics.StableDomainOfAttractionTruncatedSecondMomentReal

/-! Deterministic integral cutoff estimate for the actual Fourier kernel.
The square-integrability input is discharged from actual truncated
moments for both original jump measures and the candidate Lévy measure. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
noncomputable section
namespace ProSto.Basics

def stableLevyFourierQuadraticConstant (t : ℝ) : ℝ := t^2*Real.exp |t|+2+8*|t|

theorem stableLevyFourierQuadraticConstant_pos (t : ℝ) :
    0 < stableLevyFourierQuadraticConstant t := by
  unfold stableLevyFourierQuadraticConstant
  positivity

theorem stableLevy_fourier_cutoff_error (ν : Measure ℝ) (t ε : ℝ)
    (hK : Integrable (stableLevyContinuousCharacteristicKernel t) ν)
    (hS : Integrable (fun x => (stableDomainTruncate ε x)^2) ν) :
    ‖(∫ x, stableLevyContinuousCharacteristicKernel t x ∂ν)-
      (∫ x in {y : ℝ | ε < |y|}, stableLevyContinuousCharacteristicKernel t x ∂ν)‖ ≤
      stableLevyFourierQuadraticConstant t*stableDomainTruncatedSecondMoment ν ε := by
  let A := {x : ℝ | ε < |x|}
  let C := {x : ℝ | |x| ≤ ε}
  have hA : MeasurableSet A := by dsimp [A]; measurability
  have hC : MeasurableSet C := by dsimp [C]; measurability
  have hcomp : Aᶜ = C := by ext x; simp [A,C]
  have he : (∫ x, stableLevyContinuousCharacteristicKernel t x ∂ν)-
      (∫ x in A, stableLevyContinuousCharacteristicKernel t x ∂ν) =
        ∫ x, C.indicator (stableLevyContinuousCharacteristicKernel t) x ∂ν := by
    rw [integral_indicator hC]
    have hh := integral_add_compl hA hK
    rw [hcomp] at hh
    exact sub_eq_iff_eq_add.mpr (by simpa only [add_comm] using hh.symm)
  rw [he]
  have hb : ∀ᵐ x ∂ν, ‖C.indicator (stableLevyContinuousCharacteristicKernel t) x‖ ≤
      stableLevyFourierQuadraticConstant t*(stableDomainTruncate ε x)^2 := by
    filter_upwards [] with x
    by_cases hx : x ∈ C
    · have hx' : |x| ≤ ε := hx
      rw [Set.indicator_of_mem hx,stableDomainTruncate,ite_eq_left hx']
      exact (stableLevyContinuousCharacteristicKernel_square_bound t x).trans
        (mul_le_mul_of_nonneg_left (min_le_right _ _)
          (stableLevyFourierQuadraticConstant_pos t).le)
    · have hx' : ¬|x| ≤ ε := hx
      rw [Set.indicator_of_notMem hx,stableDomainTruncate,ite_eq_right hx',norm_zero,
        zero_pow (by norm_num : (2 : ℕ) ≠ 0),mul_zero]
  have hh := norm_integral_le_of_norm_le (hS.const_mul (stableLevyFourierQuadraticConstant t)) hb
  rw [integral_const_mul] at hh
  exact hh

end ProSto.Basics
