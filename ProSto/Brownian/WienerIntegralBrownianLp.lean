import ProSto.Brownian.BmcovDirectCharacterization
import Mathlib.MeasureTheory.Function.L2Space

/-! Actual Brownian variables in L² for the source Wiener-integral
construction. Only the original Brownian process is an input. -/
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal InnerProductSpace
set_option autoImplicit false
noncomputable section
namespace ProSto.Brownian
variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ)
    (hB : IsBrownianReal B P)

def sourceWienerBrownianLp (t : ℝ≥0) : Lp ℝ 2 P :=
  (hB.toIsPreBrownianReal.isGaussianProcess.hasGaussianLaw_eval t).memLp_two.toLp (B t)

theorem sourceWienerBrownianLp_ae (t : ℝ≥0) : sourceWienerBrownianLp P B hB t =ᵐ[P] B t :=
  MemLp.coeFn_toLp _

theorem sourceWienerBrownianLp_integral (t : ℝ≥0) :
    (∫ ω,sourceWienerBrownianLp P B hB t ω ∂P) = 0 := by
  rw [integral_congr_ae (sourceWienerBrownianLp_ae P B hB t)]
  exact hB.toIsPreBrownianReal.integral_eval t

theorem sourceWienerBrownianLp_inner (s t : ℝ≥0) :
    inner ℝ (sourceWienerBrownianLp P B hB s) (sourceWienerBrownianLp P B hB t) = min (s : ℝ) t := by
  rw [L2.inner_def]
  have hmoment := (gaussian_centered_min_second_moment_of_isBrownianReal hB).2.2 s t
  rw [← hmoment]
  apply integral_congr_ae
  filter_upwards [sourceWienerBrownianLp_ae P B hB s,sourceWienerBrownianLp_ae P B hB t] with ω hs ht
  simp [hs,ht,mul_comm]

theorem sourceWienerBrownianLp_zero : sourceWienerBrownianLp P B hB 0 = 0 := by
  apply Lp.ext
  filter_upwards [sourceWienerBrownianLp_ae P B hB 0,hB.toIsPreBrownianReal.eval_zero_ae_eq_zero,
    (Lp.coeFn_zero ℝ 2 P : ((0 : Lp ℝ 2 P) : Ω → ℝ) =ᵐ[P] 0)] with ω hω h0 hz
  change sourceWienerBrownianLp P B hB 0 ω = (0 : Lp ℝ 2 P) ω
  rw [hω,hz]
  exact h0

theorem sourceWienerBrownianLp_increment_ae (s t : ℝ≥0) :
    (sourceWienerBrownianLp P B hB t - sourceWienerBrownianLp P B hB s : Lp ℝ 2 P) =ᵐ[P]
      fun ω => B t ω - B s ω := by
  filter_upwards [Lp.coeFn_sub (sourceWienerBrownianLp P B hB t) (sourceWienerBrownianLp P B hB s),
    sourceWienerBrownianLp_ae P B hB t,sourceWienerBrownianLp_ae P B hB s] with ω hsub ht hs
  rw [hsub]
  change sourceWienerBrownianLp P B hB t ω-sourceWienerBrownianLp P B hB s ω = B t ω-B s ω
  rw [ht,hs]

end ProSto.Brownian
