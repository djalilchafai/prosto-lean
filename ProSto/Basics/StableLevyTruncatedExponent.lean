import ProSto.Basics.StableLevyTruncatedJumpLaw

/-! Removing the actual small-jump cutoff recovers the derived exponent.
This does not assume or conclude convergence of probability laws. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology ENNReal
noncomputable section
namespace ProSto.Basics

def stableLevyTruncatedExponent (α p ε t : ℝ) : ℂ :=
  ∫ x, stableLevyCharacteristicKernel t x ∂stableLevyTruncatedJumpMeasure α p ε

theorem stableLevyTruncatedExponent_limit (α p t : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n => stableLevyTruncatedExponent α p (ε n) t) atTop
      (𝓝 (stableLevyCharacteristicExponent α p t)) := by
  let F : ℕ → ℝ → ℂ := fun n =>
    {x : ℝ | ε n < |x|}.indicator (stableLevyCharacteristicKernel t)
  have hm (n : ℕ) : AEStronglyMeasurable (F n) (stableLevyJumpMeasure α p) := by
    exact ((stableLevyCharacteristicKernel_measurable t).indicator
      (by measurability)).aestronglyMeasurable
  have hb (n : ℕ) : ∀ᵐ x ∂stableLevyJumpMeasure α p,
      ‖F n x‖ ≤ ‖stableLevyCharacteristicKernel t x‖ := by
    filter_upwards [] with x
    exact norm_indicator_le_norm_self _ _
  have hl : ∀ᵐ x ∂stableLevyJumpMeasure α p,
      Tendsto (fun n => F n x) atTop (𝓝 (stableLevyCharacteristicKernel t x)) := by
    filter_upwards [] with x
    by_cases hx : x = 0
    · subst x
      have hz : stableLevyCharacteristicKernel t 0 = 0 := by
        simp [stableLevyCharacteristicKernel]
      simpa only [F,Set.indicator_apply,hz,ite_self] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 0))
    · apply tendsto_const_nhds.congr'
      filter_upwards [hε.eventually (eventually_lt_nhds (abs_pos.mpr hx))] with n hn
      exact (Set.indicator_of_mem (show x ∈ {y : ℝ | ε n < |y|} from hn) _).symm
  have hh := tendsto_integral_of_dominated_convergence
    (fun x => ‖stableLevyCharacteristicKernel t x‖) hm
    (stableLevyCharacteristicKernel_integrable α p t hα hα2 hp0 hp1).norm hb hl
  have he (n : ℕ) : (∫ x, F n x ∂stableLevyJumpMeasure α p) =
      stableLevyTruncatedExponent α p (ε n) t := by
    change (∫ x, {y : ℝ | ε n < |y|}.indicator (stableLevyCharacteristicKernel t) x
      ∂stableLevyJumpMeasure α p) = _
    rw [integral_indicator (by measurability)]
    rfl
  simpa only [he,stableLevyCharacteristicExponent] using hh

end ProSto.Basics
