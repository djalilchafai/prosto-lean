import ProSto.Basics.StableLevyBandPartialSumJointFourier
import ProSto.Basics.StableLevySmallJumpExponent
import ProSto.Basics.StableLevySmallJumpSeries

/-! The actual constructed small-jump series has the joint increment
Fourier identity obtained by removing its derived dyadic cutoff. No
limiting-process characteristic law is assumed. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace ProSto.Basics

theorem stableLevyBandRawPartialSum_tendsto_ae (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ᵐ z ∂stableLevyBandSeriesInput α p,∀ t : ℝ≥0,
      Tendsto (fun N => stableLevyBandRawPartialSum α p N z t) atTop (𝓝 (stableLevySmallJumpSeries α p z t)) := by
  filter_upwards [stableLevyBandSeriesGood_ae α p hα hα2 hp0 hp1] with z hz
  intro t
  have he (N : ℕ) : stableLevyBandRawPartialSum α p N z t = stableLevySmallJumpPartialSum α p N z t := by
    unfold stableLevyBandRawPartialSum stableLevySmallJumpPartialSum
    rw [ite_eq_left hz,Fin.sum_univ_eq_sum_range (fun l : ℕ => stableLevyDyadicBandProcess α p l z t)]
  simp_rw [he]
  exact stableLevySmallJumpPartialSum_tendsto α p hα2 z t

theorem stableLevySmallJumpSeries_joint_fourier (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {k : ℕ} (u : Fin (k+1) → ℝ≥0) (hu : Monotone u) (θ : Fin k → ℝ) :
    (∫ z : StableLevyBandSeriesSample,∏ j : Fin k,Complex.exp ((((stableLevySmallJumpSeries α p z (u j.succ)-
      stableLevySmallJumpSeries α p z (u j.castSucc))*θ j : ℝ) : ℂ)*Complex.I) ∂stableLevyBandSeriesInput α p) =
      ∏ j : Fin k,Complex.exp ((((u j.succ : ℝ)-(u j.castSucc : ℝ) : ℝ) : ℂ)*stableLevySmallJumpExponent α p (θ j)) := by
  haveI := stableLevyBandSeriesInput_probability α p hα hp0 hp1
  let Q := stableLevyBandSeriesInput α p
  let F : ℕ → StableLevyBandSeriesSample → ℂ := fun N z => ∏ j : Fin k,Complex.exp ((((stableLevyBandRawPartialSum α p N z (u j.succ)-
      stableLevyBandRawPartialSum α p N z (u j.castSucc))*θ j : ℝ) : ℂ)*Complex.I)
  let G : StableLevyBandSeriesSample → ℂ := fun z => ∏ j : Fin k,Complex.exp ((((stableLevySmallJumpSeries α p z (u j.succ)-
      stableLevySmallJumpSeries α p z (u j.castSucc))*θ j : ℝ) : ℂ)*Complex.I)
  have hraw (N : ℕ) (t : ℝ≥0) : Measurable (fun z => stableLevyBandRawPartialSum α p N z t) :=
    Finset.measurable_sum _ (fun l _ => stableLevyDyadicBandProcess_measurable α p l.val t)
  have hm (N : ℕ) : AEStronglyMeasurable (F N) Q := by
    apply Measurable.aestronglyMeasurable
    apply Finset.measurable_prod
    intro j hj
    exact Complex.continuous_exp.measurable.comp ((Complex.measurable_ofReal.comp
      (((hraw N (u j.succ)).sub (hraw N (u j.castSucc))).mul_const (θ j))).mul_const Complex.I)
  have hb (N : ℕ) : ∀ᵐ z ∂Q,‖F N z‖ ≤ (1 : ℝ) := by
    filter_upwards [] with z
    dsimp only [F]
    simp [Complex.norm_prod,Complex.norm_exp]
  have hl : ∀ᵐ z ∂Q,Tendsto (fun N => F N z) atTop (𝓝 (G z)) := by
    filter_upwards [stableLevyBandRawPartialSum_tendsto_ae α p hα hα2 hp0 hp1] with z hz
    apply tendsto_finset_prod
    intro j hj
    have hc := Complex.continuous_ofReal.continuousAt.tendsto.comp (((hz (u j.succ)).sub (hz (u j.castSucc))).mul_const (θ j))
    exact Complex.continuous_exp.continuousAt.tendsto.comp (hc.mul_const Complex.I)
  have hInt := tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) hm (integrable_const _) hb hl
  have hR : Tendsto (fun N => ∏ j : Fin k,Complex.exp ((((u j.succ : ℝ)-(u j.castSucc : ℝ) : ℝ) : ℂ)*
      stableLevyBandCharacteristicExponent α p (stableLevyDyadicRadius N) (1/2) (θ j))) atTop
      (𝓝 (∏ j : Fin k,Complex.exp ((((u j.succ : ℝ)-(u j.castSucc : ℝ) : ℝ) : ℂ)*stableLevySmallJumpExponent α p (θ j)))) := by
    apply tendsto_finset_prod
    intro j hj
    exact Complex.continuous_exp.continuousAt.tendsto.comp
      ((stableLevySmallJumpExponent_dyadic_limit α p (θ j) hα hα2 hp0 hp1).const_mul _)
  have he (N : ℕ) : (∫ z,F N z ∂Q) = ∏ j : Fin k,Complex.exp ((((u j.succ : ℝ)-(u j.castSucc : ℝ) : ℝ) : ℂ)*
      stableLevyBandCharacteristicExponent α p (stableLevyDyadicRadius N) (1/2) (θ j)) :=
    stableLevyBandRawPartialSum_joint_fourier α p hα hα2 hp0 hp1 N u hu θ
  simp_rw [← he] at hR
  exact tendsto_nhds_unique hInt hR

end ProSto.Basics
