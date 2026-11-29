import ProSto.Poisson.PpsCharacterizationContinuityFromRightQuotient

/-!
# Right continuity at the source initial time from the uniform quotient

Source: `ch-poisson.tex:899–914`. Evaluating the source's uniform right
quotient at base time zero gives the right limit of each marginal at zero.
This theorem keeps the time domain nonnegative and does not assert continuity
from negative times.
-/

open Filter
open scoped Topology

namespace ProSto.Poisson

/-- The source right-quotient estimate at base time zero implies right
continuity at zero. The drift is evaluated at zero and remains an explicit
input; no extension of the process to negative times is used. -/
theorem pps_marginal_tendsto_zero_of_right_quotient
    (p drift : ℝ → ℝ)
    (hRight : ∀ η : ℝ, 0 < η →
      ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
        ∀ s : ℝ, 0 ≤ s →
          |(p (s + ε) - p s) / ε - drift s| < η) :
    Tendsto p (𝓝[>] (0 : ℝ)) (𝓝 (p 0)) := by
  have hQuotient :
      Tendsto (fun ε : ℝ => (p ε - p 0) / ε)
        (𝓝[>] (0 : ℝ)) (𝓝 (drift 0)) := by
    apply (Metric.tendsto_nhds).2
    intro η hη
    filter_upwards [hRight η hη] with ε hε
    have h := hε 0 le_rfl
    simpa [Real.dist_eq] using h
  have hId : Tendsto (fun ε : ℝ => ε)
      (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hProduct := hId.mul hQuotient
  have hDifference : Tendsto (fun ε : ℝ => p ε - p 0)
      (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    have hEq : (fun ε : ℝ => p ε - p 0) =ᶠ[𝓝[>] (0 : ℝ)]
        (fun ε => ε * ((p ε - p 0) / ε)) := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hεpos : 0 < ε := by simpa using hε
      field_simp [ne_of_gt hεpos]
    simpa using hProduct.congr' hEq.symm
  have hConst : Tendsto (fun _ : ℝ => p 0)
      (𝓝[>] (0 : ℝ)) (𝓝 (p 0)) := tendsto_const_nhds
  have hSum := hConst.add hDifference
  have hEq : (fun ε : ℝ => p ε) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun ε => p 0 + (p ε - p 0)) := by
    filter_upwards [] with ε
    ring
  simpa using hSum.congr' hEq.symm

end ProSto.Poisson
