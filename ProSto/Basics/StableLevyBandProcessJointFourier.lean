import ProSto.Basics.StableLevyCenteredCompoundJointFourier
import ProSto.Basics.StableLevyBandCharacteristicExponent
import ProSto.Basics.StableLevyDyadicBandProductModel

/-! Actual annular-band joint Fourier factors, derived from the original
compound clock and marks and their actual Levy-annulus integral. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace ProSto.Basics

theorem stableLevyBandProcess_joint_fourier (α p ε R : ℝ)
    (hα : 0 < α) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hε : 0 < ε) (hεR : ε < R) (hR : R ≤ 1/2)
    {k : ℕ} (u : Fin (k+1) → ℝ≥0) (hu : Monotone u) (θ : Fin k → ℝ) :
    (∫ ω,∏ j : Fin k,Complex.exp ((((stableLevyCenteredCompoundPath (stableLevyBandJumpLaw α p ε R) (stableLevyBandJumpRate α p ε R) ω (u j.succ)-
      stableLevyCenteredCompoundPath (stableLevyBandJumpLaw α p ε R) (stableLevyBandJumpRate α p ε R) ω (u j.castSucc))*θ j : ℝ) : ℂ)*Complex.I)
      ∂stableLevyCompoundPathInput (stableLevyBandJumpLaw α p ε R) (stableLevyBandJumpRate α p ε R)) =
      ∏ j : Fin k,Complex.exp ((((u j.succ : ℝ)-(u j.castSucc : ℝ) : ℝ) : ℂ)*
        stableLevyBandCharacteristicExponent α p ε R (θ j)) := by
  haveI := stableLevyBandJumpLaw_probability α p ε R hα hp0 hp1 hε hεR
  rw [stableLevyCenteredCompoundPath_joint_fourier (stableLevyBandJumpLaw α p ε R) (stableLevyBandJumpRate α p ε R) (stableLevyBandJumpMeasure_mass_positive α p ε R hα hp0 hp1 hε hεR) u hu θ]
  apply Finset.prod_congr rfl
  intro j hj
  rw [← stableLevyBandCharacteristicExponent_compensated α p ε R (θ j) hα hp0 hp1 hε hεR hR]
  congr 1
  push_cast
  ring

theorem stableLevyDyadicBandProcess_joint_fourier (α p : ℝ)
    (hα : 0 < α) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (l : ℕ)
    {k : ℕ} (u : Fin (k+1) → ℝ≥0) (hu : Monotone u) (θ : Fin k → ℝ) :
    (∫ z : StableLevyBandSeriesSample,∏ j : Fin k,Complex.exp ((((stableLevyDyadicBandProcess α p l z (u j.succ)-
      stableLevyDyadicBandProcess α p l z (u j.castSucc))*θ j : ℝ) : ℂ)*Complex.I) ∂stableLevyBandSeriesInput α p) =
      ∏ j : Fin k,Complex.exp ((((u j.succ : ℝ)-(u j.castSucc : ℝ) : ℝ) : ℂ)*
        stableLevyBandCharacteristicExponent α p (stableLevyDyadicRadius (l+1)) (stableLevyDyadicRadius l) (θ j)) := by
  have hMP := stableLevyBandSeriesInput_eval α p hα hp0 hp1 l
  let H : StableLevyCompoundPathSample → ℂ := fun ω => ∏ j : Fin k,Complex.exp ((((stableLevyCenteredCompoundPath
    (stableLevyDyadicBandLaw α p l) (stableLevyDyadicBandRate α p l) ω (u j.succ)-
    stableLevyCenteredCompoundPath (stableLevyDyadicBandLaw α p l) (stableLevyDyadicBandRate α p l) ω (u j.castSucc))*θ j : ℝ) : ℂ)*Complex.I)
  have hH : Measurable H := by
    apply Finset.measurable_prod
    intro j hj
    have ha := (stableLevyCenteredCompoundPath_measurable (stableLevyDyadicBandLaw α p l) (stableLevyDyadicBandRate α p l) (u j.succ)).sub
      (stableLevyCenteredCompoundPath_measurable (stableLevyDyadicBandLaw α p l) (stableLevyDyadicBandRate α p l) (u j.castSucc))
    exact (Complex.continuous_exp.measurable.comp ((Complex.measurable_ofReal.comp (ha.mul_const (θ j))).mul_const Complex.I))
  change (∫ z,H (z l) ∂stableLevyBandSeriesInput α p) = _
  rw [← integral_map (μ := stableLevyBandSeriesInput α p) (measurable_pi_apply l).aemeasurable hH.aestronglyMeasurable,hMP.map_eq]
  exact stableLevyBandProcess_joint_fourier α p _ _ hα hp0 hp1 (stableLevyDyadicRadius_pos _) (stableLevyDyadicRadius_lt _) (stableLevyDyadicRadius_le_half _) u hu θ

end ProSto.Basics
