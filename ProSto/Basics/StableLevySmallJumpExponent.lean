import ProSto.Basics.StableLevyBandMeasurePartition

/-! Removing the lower dyadic cutoff recovers the actual small-jump
Fourier integral. This identifies an exponent, not a path-law limit. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
namespace ProSto.Basics

def stableLevySmallJumpExponent (α p θ : ℝ) : ℂ :=
  ∫ x in {x : ℝ | |x| ≤ 1/2},stableLevyContinuousCharacteristicKernel θ x ∂stableLevyJumpMeasure α p

theorem stableLevySmallJumpExponent_dyadic_limit (α p θ : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Tendsto (fun N => stableLevyBandCharacteristicExponent α p (stableLevyDyadicRadius N) (1/2) θ)
      atTop (𝓝 (stableLevySmallJumpExponent α p θ)) := by
  let ν := stableLevyJumpMeasure α p
  let K := stableLevyContinuousCharacteristicKernel θ
  let F : ℕ → ℝ → ℂ := fun N => (stableLevyJumpBand (stableLevyDyadicRadius N) (1/2)).indicator K
  let G : ℝ → ℂ := {x : ℝ | |x| ≤ 1/2}.indicator K
  have hm (N : ℕ) : AEStronglyMeasurable (F N) ν :=
    ((stableLevyContinuousCharacteristicKernel_continuous θ).measurable.indicator (stableLevyJumpBand_measurable _ _)).aestronglyMeasurable
  have hb (N : ℕ) : ∀ᵐ x ∂ν,‖F N x‖ ≤ ‖K x‖ := Eventually.of_forall (fun x => norm_indicator_le_norm_self _ _)
  have hl : ∀ᵐ x ∂ν,Tendsto (fun N => F N x) atTop (𝓝 (G x)) := by
    filter_upwards [] with x
    by_cases hx : |x| ≤ (1/2 : ℝ)
    · by_cases hz : x = 0
      · subst x
        have hk : K 0 = 0 := by simp [K,stableLevyContinuousCharacteristicKernel,stableLevyContinuousTruncation]
        have he (N : ℕ) : F N 0 = 0 := by
          by_cases hb : (0 : ℝ) ∈ stableLevyJumpBand (stableLevyDyadicRadius N) (1/2)
          · exact (Set.indicator_of_mem hb K).trans hk
          · exact Set.indicator_of_notMem hb K
        have hg : G 0 = 0 := (Set.indicator_of_mem (show (0 : ℝ) ∈ {x : ℝ | |x| ≤ 1/2} by norm_num) K).trans hk
        simp_rw [he,hg]
        exact tendsto_const_nhds
      · apply tendsto_const_nhds.congr'
        filter_upwards [stableLevyDyadicRadius_tendsto_zero.eventually (eventually_lt_nhds (abs_pos.mpr hz))] with N hN
        rw [show F N x = K x from Set.indicator_of_mem (show x ∈ stableLevyJumpBand (stableLevyDyadicRadius N) (1/2) from ⟨hN,not_lt.mpr hx⟩) K,
          show G x = K x from Set.indicator_of_mem (show x ∈ {y : ℝ | |y| ≤ 1/2} from hx) K]
    · have he : (fun N => F N x) = fun _ => (0 : ℂ) := by
        funext N
        exact Set.indicator_of_notMem (fun (hh : x ∈ stableLevyJumpBand (stableLevyDyadicRadius N) (1/2)) => hx (not_lt.mp hh.2)) K
      rw [he,show G x = 0 from Set.indicator_of_notMem (show x ∉ {y : ℝ | |y| ≤ 1/2} from hx) K]
      exact tendsto_const_nhds
  have hInt := tendsto_integral_of_dominated_convergence (fun x => ‖K x‖) hm
    (stableLevyContinuousCharacteristicKernel_integrable α p θ hα hα2 hp0 hp1).norm hb hl
  have he (N : ℕ) : (∫ x,F N x ∂ν) = stableLevyBandCharacteristicExponent α p (stableLevyDyadicRadius N) (1/2) θ := by
    rw [show F N = (stableLevyJumpBand (stableLevyDyadicRadius N) (1/2)).indicator K from rfl,
      integral_indicator (stableLevyJumpBand_measurable _ _)]
    rfl
  have hg : (∫ x,G x ∂ν) = stableLevySmallJumpExponent α p θ := by
    rw [show G = {x : ℝ | |x| ≤ 1/2}.indicator K from rfl,integral_indicator (by measurability)]
    rfl
  simpa only [he,hg] using hInt

end ProSto.Basics
