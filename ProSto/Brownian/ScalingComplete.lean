import Mathlib.Probability.BrownianMotion.Basic
import ProSto.Brownian.ScalingCovariance

/-!
# Brownian space-time scaling

Source: `ch-brownien.tex`, Corollary `spacetimeinv`, lines 318–329. The source
checks three properties of `t ↦ c⁻¹ᐟ² B(ct)`: continuity, Gaussianity, and the
Brownian covariance. Here continuity is transferred pathwise; Gaussianity is
checked by scaling the Gaussian process; the covariance uses the direct
calculation of `ScalingCovariance.lean`, with the other time order obtained by
covariance symmetry. The Mathlib characterization of a pre-Brownian process
from centered Gaussianity and covariance assembles these properties into the
finite-dimensional Brownian laws.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace ProSto.Brownian

/-- Space-time scaling preserves Brownian motion, following the three checks
listed in the proof of `ch-brownien.tex`, Corollary `spacetimeinv`.

The input `IsBrownianReal` supplies continuous paths and the centered Gaussian
finite-dimensional laws. The proof separately establishes these properties
for the scaled process and computes its covariance. -/
theorem space_time_scaled_brownian
    {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (brownian : IsBrownianReal B P)
    (c : ℝ≥0) (c_ne_zero : c ≠ 0) :
    IsBrownianReal (fun t ω ↦ (√c)⁻¹ * B (c * t) ω) P := by
  let scaled : ℝ≥0 → Ω → ℝ := fun t ω ↦ (√c)⁻¹ * B (c * t) ω

  have scaled_is_gaussian : IsGaussianProcess scaled P := by
    change IsGaussianProcess
      (fun t ω ↦ (√c)⁻¹ • ((B ∘ (c * ·)) t) ω) P
    exact (brownian.toIsPreBrownianReal.isGaussianProcess.comp_right _).smul _

  have scaled_mean_zero (t : ℝ≥0) : P[scaled t] = 0 := by
    rw [show scaled t = fun ω ↦ (√c)⁻¹ * B (c * t) ω by rfl,
      integral_const_mul, brownian.toIsPreBrownianReal.integral_eval, mul_zero]

  have scaled_covariance (s t : ℝ≥0) : cov[scaled s, scaled t; P] = min s t := by
    by_cases hst : s ≤ t
    · exact scaled_covariance_of_le brownian.toIsPreBrownianReal c c_ne_zero hst
    · have hts : t ≤ s := le_of_not_ge hst
      rw [covariance_comm]
      rw [scaled_covariance_of_le brownian.toIsPreBrownianReal c c_ne_zero hts,
        min_comm]

  have scaled_pre_brownian : IsPreBrownianReal scaled P :=
    IsGaussianProcess.isPreBrownianReal_of_covariance scaled_is_gaussian
      scaled_mean_zero (fun s t hst ↦ by
        rw [scaled_covariance s t, min_eq_left hst])

  refine { toIsPreBrownianReal := scaled_pre_brownian, cont := ?_ }
  filter_upwards [brownian.cont] with ω continuous_path
  have scaled_path_continuous : Continuous (scaled · ω) := by
    fun_prop
  exact scaled_path_continuous

end ProSto.Brownian
