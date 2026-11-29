import ProSto.Basics.StableLevyCharacteristicKernel
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Continuity at zero of the derived Lévy exponent, needed before any
construction of a limiting probability law by Lévy continuity. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology ENNReal
noncomputable section
namespace ProSto.Basics

theorem stableLevyCharacteristicKernel_continuous (x : ℝ) :
    Continuous (fun t : ℝ => stableLevyCharacteristicKernel t x) := by
  unfold stableLevyCharacteristicKernel
  by_cases hx : |x| ≤ 1
  · simp only [ite_eq_left hx]
    fun_prop
  · simp only [ite_eq_right hx]
    fun_prop

theorem stableLevyCharacteristicExponent_tendsto_zero (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Tendsto (stableLevyCharacteristicExponent α p) (𝓝 0) (𝓝 0) := by
  have hi : Integrable (fun x : ℝ => min 1 (x^2)) (stableLevyJumpMeasure α p) := by
    refine ⟨(by fun_prop),?_⟩
    apply (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (fun x =>
      le_min (by norm_num) (sq_nonneg x)))).mpr
    exact stableLevyJumpMeasure_levy_integrability α p hα hα2 hp0 hp1
  have hb : ∀ᶠ t : ℝ in 𝓝 0, ∀ᵐ x ∂stableLevyJumpMeasure α p,
      ‖stableLevyCharacteristicKernel t x‖ ≤ (Real.exp 1+2)*min 1 (x^2) := by
    have ht : ∀ᶠ t : ℝ in 𝓝 0, |t| < 1 :=
      (continuous_abs.tendsto 0).eventually (eventually_lt_nhds (by norm_num))
    filter_upwards [ht] with t ht
    filter_upwards [] with x
    apply (stableLevyCharacteristicKernel_bound t x).trans
    have hs : t^2 ≤ 1 := by nlinarith [sq_abs t,abs_nonneg t]
    apply mul_le_mul_of_nonneg_right _ (le_min (by norm_num) (sq_nonneg x))
    have hex : Real.exp |t| ≤ Real.exp 1 := Real.exp_le_exp.mpr ht.le
    have hm := mul_le_mul_of_nonneg_right hs (Real.exp_pos |t|).le
    nlinarith
  have hh := tendsto_integral_filter_of_dominated_convergence
    (fun x : ℝ => (Real.exp 1+2)*min 1 (x^2))
    (Filter.Eventually.of_forall (fun t =>
      (stableLevyCharacteristicKernel_measurable t).aestronglyMeasurable)) hb
    (hi.const_mul _)
    (Filter.Eventually.of_forall (fun x =>
      (stableLevyCharacteristicKernel_continuous x).tendsto 0))
  have hz : (fun x : ℝ => stableLevyCharacteristicKernel 0 x) = fun _ => (0 : ℂ) := by
    funext x
    simp [stableLevyCharacteristicKernel]
  rw [hz,integral_zero] at hh
  exact hh

end ProSto.Basics
