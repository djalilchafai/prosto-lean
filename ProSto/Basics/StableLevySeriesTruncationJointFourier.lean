import ProSto.Basics.StableLevySeriesTruncationConvergence
import ProSto.Basics.StableLevyLargeJumpBandPartition

/-! The coupled finite-band approximation has the actual joint Fourier
law of the canonical compensated compound process at the corresponding
cutoff. Good-set changes are transferred on one measurable full event. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace ProSto.Basics

theorem stableLevySmallJumpPartialSum_raw_ae (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ᵐ z ∂stableLevyBandSeriesInput α p,∀ N : ℕ,∀ t : ℝ≥0,
      stableLevySmallJumpPartialSum α p N z t = stableLevyBandRawPartialSum α p N z t := by
  filter_upwards [stableLevyBandSeriesGood_ae α p hα hα2 hp0 hp1] with z hz
  intro N t
  unfold stableLevySmallJumpPartialSum stableLevyBandRawPartialSum
  rw [ite_eq_left hz,Fin.sum_univ_eq_sum_range (fun j : ℕ => stableLevyDyadicBandProcess α p j z t)]

theorem stableLevySeriesTruncation_joint_fourier (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (N : ℕ)
    {k : ℕ} (u : Fin (k+1) → ℝ≥0) (hu : Monotone u) (θ : Fin k → ℝ) :
    (∫ ω,∏ j : Fin k,Complex.exp ((((stableLevySeriesTruncation α p N (u j.succ) ω-
      stableLevySeriesTruncation α p N (u j.castSucc) ω)*θ j : ℝ) : ℂ)*Complex.I)
      ∂stableLevySeriesProcessInput α p) =
      ∏ j : Fin k,Complex.exp ((((u j.succ : ℝ)-(u j.castSucc : ℝ) : ℝ) : ℂ)*
        stableLevyLargeJumpExponent α p (stableLevyDyadicRadius N) (θ j)) := by
  haveI := stableLevyLargeJumpInput_probability α p (1/2) hα hp0 hp1 (by norm_num)
  haveI := stableLevyBandSeriesInput_probability α p hα hp0 hp1
  let L : StableLevyCompoundPathSample → ℂ := fun ω => ∏ j : Fin k,Complex.exp ((((stableLevyLargeJumpProcess α p (1/2) ω (u j.succ)-
    stableLevyLargeJumpProcess α p (1/2) ω (u j.castSucc))*θ j : ℝ) : ℂ)*Complex.I)
  let S : StableLevyBandSeriesSample → ℂ := fun z => ∏ j : Fin k,Complex.exp ((((stableLevyBandRawPartialSum α p N z (u j.succ)-
    stableLevyBandRawPartialSum α p N z (u j.castSucc))*θ j : ℝ) : ℂ)*Complex.I)
  have hMP : MeasurePreserving (Prod.snd : StableLevySeriesProcessSample → StableLevyBandSeriesSample)
      (stableLevySeriesProcessInput α p) (stableLevyBandSeriesInput α p) := measurePreserving_snd
  have hAE := hMP.quasiMeasurePreserving.ae (stableLevySmallJumpPartialSum_raw_ae α p hα hα2 hp0 hp1)
  have hInt : (∫ ω,∏ j : Fin k,Complex.exp ((((stableLevySeriesTruncation α p N (u j.succ) ω-
      stableLevySeriesTruncation α p N (u j.castSucc) ω)*θ j : ℝ) : ℂ)*Complex.I) ∂stableLevySeriesProcessInput α p) =
      ∫ ω,L ω.1*S ω.2 ∂stableLevySeriesProcessInput α p := by
    apply integral_congr_ae
    filter_upwards [hAE] with ω hω
    rw [show L ω.1*S ω.2 = ∏ j : Fin k,Complex.exp ((((stableLevyLargeJumpProcess α p (1/2) ω.1 (u j.succ)-
      stableLevyLargeJumpProcess α p (1/2) ω.1 (u j.castSucc))*θ j : ℝ) : ℂ)*Complex.I)*
      Complex.exp ((((stableLevyBandRawPartialSum α p N ω.2 (u j.succ)-stableLevyBandRawPartialSum α p N ω.2 (u j.castSucc))*θ j : ℝ) : ℂ)*Complex.I) from (Finset.prod_mul_distrib).symm]
    apply Finset.prod_congr rfl
    intro j hj
    dsimp only [stableLevySeriesTruncation]
    rw [hω N (u j.succ),hω N (u j.castSucc),← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hInt]
  change (∫ ω,L ω.1*S ω.2 ∂(stableLevyLargeJumpInput α p (1/2)).prod (stableLevyBandSeriesInput α p)) = _
  rw [integral_prod_mul]
  rw [show (∫ ω,L ω ∂stableLevyLargeJumpInput α p (1/2)) = _ from
      stableLevyLargeJumpProcess_joint_fourier α p (1/2) hα hp0 hp1 (by norm_num) u hu θ,
    show (∫ z,S z ∂stableLevyBandSeriesInput α p) = _ from
      stableLevyBandRawPartialSum_joint_fourier α p hα hα2 hp0 hp1 N u hu θ,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j hj
  rw [← Complex.exp_add,← mul_add,stableLevyLargeJumpExponent_band_add α p _ _ (θ j) hα hα2 hp0 hp1 (stableLevyDyadicRadius_le_half N)]

end ProSto.Basics
