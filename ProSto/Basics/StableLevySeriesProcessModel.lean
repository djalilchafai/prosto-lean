import ProSto.Basics.StableLevyLargeJumpProcess
import ProSto.Basics.StableLevySmallJumpSeriesJointFourier

/-! An actual all-path cadlag process obtained from the independent
large-jump clock and the constructed small-jump series. Its full joint
increment exponent is derived from the actual components. This is a
process construction, not yet a trajectory scaling theorem. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace ProSto.Basics

abbrev StableLevySeriesProcessSample := StableLevyCompoundPathSample × StableLevyBandSeriesSample

def stableLevySeriesProcessInput (α p : ℝ) : Measure StableLevySeriesProcessSample :=
  (stableLevyLargeJumpInput α p (1/2)).prod (stableLevyBandSeriesInput α p)

def stableLevySeriesProcess (α p : ℝ) (t : ℝ≥0) (ω : StableLevySeriesProcessSample) : ℝ :=
  stableLevyLargeJumpProcess α p (1/2) ω.1 t+stableLevySmallJumpSeries α p ω.2 t

theorem stableLevySeriesProcessInput_probability (α p : ℝ)
    (hα : 0 < α) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : IsProbabilityMeasure (stableLevySeriesProcessInput α p) := by
  haveI := stableLevyLargeJumpInput_probability α p (1/2) hα hp0 hp1 (by norm_num)
  haveI := stableLevyBandSeriesInput_probability α p hα hp0 hp1
  change IsProbabilityMeasure ((stableLevyLargeJumpInput α p (1/2)).prod (stableLevyBandSeriesInput α p))
  infer_instance

theorem stableLevySeriesProcess_measurable (α p : ℝ) (hα2 : α < 2) (t : ℝ≥0) :
    Measurable (stableLevySeriesProcess α p t) :=
  ((stableLevyLargeJumpProcess_measurable α p (1/2) t).comp measurable_fst).add
    ((stableLevySmallJumpSeries_measurable α p hα2 t).comp measurable_snd)

theorem stableLevySeriesProcess_isCadlag (α p : ℝ) (hα2 : α < 2) (ω : StableLevySeriesProcessSample) :
    IsCadlag (fun t => stableLevySeriesProcess α p t ω) :=
  (stableLevyLargeJumpProcess_isCadlag α p (1/2) ω.1).continuous_comp₂
    (stableLevySmallJumpSeries_isCadlag α p hα2 ω.2) continuous_add

theorem stableLevySeriesProcess_zero (α p : ℝ) (ω : StableLevySeriesProcessSample) :
    stableLevySeriesProcess α p 0 ω = 0 := by
  simp [stableLevySeriesProcess,stableLevyLargeJumpProcess_zero,stableLevySmallJumpSeries_zero]

theorem stableLevySeriesProcess_joint_fourier (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {k : ℕ} (u : Fin (k+1) → ℝ≥0) (hu : Monotone u) (θ : Fin k → ℝ) :
    (∫ ω,∏ j : Fin k,Complex.exp ((((stableLevySeriesProcess α p (u j.succ) ω-
      stableLevySeriesProcess α p (u j.castSucc) ω)*θ j : ℝ) : ℂ)*Complex.I)
      ∂stableLevySeriesProcessInput α p) =
      ∏ j : Fin k,Complex.exp ((((u j.succ : ℝ)-(u j.castSucc : ℝ) : ℝ) : ℂ)*stableLevyContinuousCharacteristicExponent α p (θ j)) := by
  haveI := stableLevyLargeJumpInput_probability α p (1/2) hα hp0 hp1 (by norm_num)
  haveI := stableLevyBandSeriesInput_probability α p hα hp0 hp1
  let L : StableLevyCompoundPathSample → ℂ := fun ω => ∏ j : Fin k,Complex.exp ((((stableLevyLargeJumpProcess α p (1/2) ω (u j.succ)-
    stableLevyLargeJumpProcess α p (1/2) ω (u j.castSucc))*θ j : ℝ) : ℂ)*Complex.I)
  let S : StableLevyBandSeriesSample → ℂ := fun z => ∏ j : Fin k,Complex.exp ((((stableLevySmallJumpSeries α p z (u j.succ)-
    stableLevySmallJumpSeries α p z (u j.castSucc))*θ j : ℝ) : ℂ)*Complex.I)
  have he (ω : StableLevySeriesProcessSample) :
      (∏ j : Fin k,Complex.exp ((((stableLevySeriesProcess α p (u j.succ) ω-
        stableLevySeriesProcess α p (u j.castSucc) ω)*θ j : ℝ) : ℂ)*Complex.I)) = L ω.1*S ω.2 := by
    rw [show L ω.1*S ω.2 = ∏ j : Fin k,Complex.exp ((((stableLevyLargeJumpProcess α p (1/2) ω.1 (u j.succ)-
      stableLevyLargeJumpProcess α p (1/2) ω.1 (u j.castSucc))*θ j : ℝ) : ℂ)*Complex.I)*
      Complex.exp ((((stableLevySmallJumpSeries α p ω.2 (u j.succ)-stableLevySmallJumpSeries α p ω.2 (u j.castSucc))*θ j : ℝ) : ℂ)*Complex.I) from (Finset.prod_mul_distrib).symm]
    apply Finset.prod_congr rfl
    intro j hj
    rw [← Complex.exp_add]
    congr 1
    dsimp only [stableLevySeriesProcess]
    push_cast
    ring
  simp_rw [he]
  change (∫ ω,L ω.1*S ω.2 ∂(stableLevyLargeJumpInput α p (1/2)).prod (stableLevyBandSeriesInput α p)) = _
  rw [integral_prod_mul]
  rw [show (∫ ω,L ω ∂stableLevyLargeJumpInput α p (1/2)) = _ from
      stableLevyLargeJumpProcess_joint_fourier α p (1/2) hα hp0 hp1 (by norm_num) u hu θ,
    show (∫ z,S z ∂stableLevyBandSeriesInput α p) = _ from
      stableLevySmallJumpSeries_joint_fourier α p hα hα2 hp0 hp1 u hu θ,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j hj
  rw [← Complex.exp_add,← mul_add,add_comm (stableLevyLargeJumpExponent α p (1/2) (θ j)),
    stableLevySmallLargeExponent_partition α p (θ j) hα hα2 hp0 hp1]

end ProSto.Basics
