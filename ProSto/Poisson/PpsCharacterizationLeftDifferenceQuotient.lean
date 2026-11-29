import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Reindexing the right quotient and assembling the derivative

Source: `ch-poisson.tex:910–915`, proof of (iv)⇒(iii). The displayed left
quotient is the right-quotient estimate applied at base time `t-ε`. Passing
from its drift at `t-ε` to the drift at `t` requires continuity of the
relevant marginals. The source asserts differentiability without separately
proving that continuity; this file exposes it explicitly. It treats `m≥1`
and `m=0` separately, as in the source's “de même” clause. No ODE solution is
included.
-/

open Filter
open scoped Topology

namespace ProSto.Poisson

/-- Reindex the uniform right-quotient estimate at `t-ε`. Continuity of the
drift at `t` is the explicit condition needed to replace its value at
`t-ε` by its value at `t`. The restriction `ε<t` keeps the shifted time
nonnegative when `t` is a source time. -/
theorem pps_left_difference_quotient_uniform
    (p drift : ℝ → ℝ) (t : ℝ) (ht : 0 < t)
    (hRight : ∀ η : ℝ, 0 < η →
      ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
        ∀ s : ℝ, |(p (s + ε) - p s) / ε - drift s| < η)
    (hDriftContinuous : ContinuousAt drift t) :
    ∀ η : ℝ, 0 < η →
      ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
        ε < t ∧ |(p t - p (t - ε)) / ε - drift t| < η := by
  intro η hη
  have hHalf : 0 < η / 2 := by linarith
  have hRightHalf := hRight (η / 2) hHalf
  have hDriftNear : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      |drift (t - ε) - drift t| < η / 2 := by
    have hId : Tendsto (fun ε : ℝ => ε) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hShift : Tendsto (fun ε : ℝ => t - ε) (𝓝[>] (0 : ℝ)) (𝓝 t) := by
      simpa using tendsto_const_nhds.sub hId
    have hDriftShift : Tendsto (fun ε : ℝ => drift (t - ε))
        (𝓝[>] (0 : ℝ)) (𝓝 (drift t)) := hDriftContinuous.tendsto.comp hShift
    filter_upwards [hDriftShift.eventually
      (Metric.ball_mem_nhds (drift t) hHalf)] with ε hε
    simpa [Real.dist_eq, abs_sub_comm] using hε
  have hTimeNhds : ∀ᶠ ε : ℝ in 𝓝 (0 : ℝ), ε < t := Iio_mem_nhds ht
  have hTime : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε < t :=
    hTimeNhds.filter_mono nhdsWithin_le_nhds
  filter_upwards [hRightHalf, hDriftNear, hTime, self_mem_nhdsWithin]
    with ε hRightε hDriftε hεt hε
  change 0 < ε at hε
  have hBase := hRightε (t - ε)
  have hShiftTime : (t - ε) + ε = t := by ring
  have hApprox : |(p t - p (t - ε)) / ε - drift (t - ε)| < η / 2 := by
    simpa [hShiftTime] using hBase
  have hTriangle :
      (p t - p (t - ε)) / ε - drift t =
        ((p t - p (t - ε)) / ε - drift (t - ε)) +
          (drift (t - ε) - drift t) := by ring
  have hBound : |(p t - p (t - ε)) / ε - drift t| < η := by
   calc
    |(p t - p (t - ε)) / ε - drift t| ≤
        |(p t - p (t - ε)) / ε - drift (t - ε)| +
          |drift (t - ε) - drift t| := by
            rw [hTriangle]
            exact abs_add_le _ _
    _ < η := by linarith [hApprox, hDriftε]
  exact ⟨hεt, hBound⟩

/-- The source right-quotient estimate yields the right-hand slope limit at
`t` without a continuity assumption on the drift. -/
theorem pps_right_slope_tendsto
    (p drift : ℝ → ℝ) (t : ℝ)
    (hRight : ∀ η : ℝ, 0 < η →
      ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
        ∀ s : ℝ, |(p (s + ε) - p s) / ε - drift s| < η) :
    Tendsto (slope p t) (𝓝[>] t) (𝓝 (drift t)) := by
  apply Metric.tendsto_nhds.2
  intro η hη
  have hMap : Tendsto (fun y : ℝ => y - t) (𝓝[>] t) (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have h : Tendsto (fun y : ℝ => y - t) (𝓝 t) (𝓝 0) := by
        simpa using (tendsto_id : Tendsto id (𝓝 t) (𝓝 t)).sub_const t
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y hy
      change t < y at hy
      change 0 < y - t
      linarith
  have hEventually := hMap.eventually (hRight η hη)
  filter_upwards [hEventually, self_mem_nhdsWithin] with y hy hymem
  change t < y at hymem
  have hy' := hy t
  have hsum : t + (y - t) = y := by ring
  have hden : y - t ≠ 0 := ne_of_gt (sub_pos.mpr hymem)
  have hSlope : slope p t y = (p (t + (y - t)) - p t) / (y - t) := by
    dsimp [slope]
    rw [hsum]
    field_simp [hden]
  rw [hSlope]
  simpa [hsum, Real.dist_eq] using hy'

/-- Reindexing the right quotient at `t-ε`, then using continuity of the
drift, yields the left-hand slope limit. -/
theorem pps_left_slope_tendsto
    (p drift : ℝ → ℝ) (t : ℝ) (_ht : 0 < t)
    (hRight : ∀ η : ℝ, 0 < η →
      ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
        ∀ s : ℝ, |(p (s + ε) - p s) / ε - drift s| < η)
    (hDriftContinuous : ContinuousAt drift t) :
    Tendsto (slope p t) (𝓝[<] t) (𝓝 (drift t)) := by
  apply Metric.tendsto_nhds.2
  intro η hη
  have hHalf : 0 < η / 2 := by linarith
  have hRightHalf := hRight (η / 2) hHalf
  have hMap : Tendsto (fun y : ℝ => t - y) (𝓝[<] t) (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have h : Tendsto (fun y : ℝ => t - y) (𝓝 t) (𝓝 0) := by
        have hConst : Tendsto (fun _ : ℝ => t) (𝓝 t) (𝓝 t) := tendsto_const_nhds
        have hId : Tendsto (fun y : ℝ => y) (𝓝 t) (𝓝 t) := tendsto_id
        simpa using hConst.sub hId
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y hy
      change y < t at hy
      change 0 < t - y
      linarith
  have hRightMapped := hMap.eventually hRightHalf
  have hDriftNear : ∀ᶠ y : ℝ in 𝓝[<] t,
      |drift y - drift t| < η / 2 := by
    have hNear : ∀ᶠ y : ℝ in 𝓝 t,
        dist (drift y) (drift t) < η / 2 :=
      hDriftContinuous.tendsto.eventually (Metric.ball_mem_nhds (drift t) hHalf)
    filter_upwards [hNear.filter_mono nhdsWithin_le_nhds] with y hy
    simpa [Real.dist_eq, abs_sub_comm] using hy
  filter_upwards [hRightMapped, hDriftNear, self_mem_nhdsWithin] with y hRightY hDriftY hyMem
  change y < t at hyMem
  have hApprox := hRightY y
  have hShift : y + (t - y) = t := by ring
  have hLeftApprox : |(p t - p y) / (t - y) - drift y| < η / 2 := by
    simpa [hShift] using hApprox
  have hyt : y < t := hyMem
  have hDen : t - y ≠ 0 := ne_of_gt (sub_pos.mpr hyt)
  have hSlope : slope p t y = (p t - p y) / (t - y) := by
    dsimp [slope]
    rw [show y - t = -(t - y) by ring]
    field_simp [hDen]
    ring
  have hTriangle : slope p t y - drift t =
      ((p t - p y) / (t - y) - drift y) + (drift y - drift t) := by
    rw [hSlope]
    ring
  calc
    |slope p t y - drift t| ≤
        |(p t - p y) / (t - y) - drift y| + |drift y - drift t| := by
          rw [hTriangle]
          exact abs_add_le _ _
    _ < η := by linarith [hLeftApprox, hDriftY]

/-- The course's derivative step, assembled from the two one-sided slope
limits. Continuity of the drift is explicit because the source does not prove
the required continuity of `p_m` in this passage. -/
theorem pps_hasDerivAt_from_uniform_right_quotient
    (p drift : ℝ → ℝ) (t : ℝ) (ht : 0 < t)
    (hRight : ∀ η : ℝ, 0 < η →
      ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
        ∀ s : ℝ, |(p (s + ε) - p s) / ε - drift s| < η)
    (hDriftContinuous : ContinuousAt drift t) :
    HasDerivAt p (drift t) t := by
  apply (hasDerivAt_iff_tendsto_slope_left_right).2
  exact ⟨pps_left_slope_tendsto p drift t ht hRight hDriftContinuous,
    pps_right_slope_tendsto p drift t hRight⟩

/-- Source interface for `m≥1`: continuity of both marginal terms implies
continuity of the displayed drift, after which the generic one-sided argument
gives `p'_m=-λp_m+λp_{m-1}`. -/
theorem pps_positive_count_hasDerivAt
    (rate : ℝ) (m : ℕ) (hm : 0 < m) (p : ℝ → ℕ → ℝ) (t : ℝ) (ht : 0 < t)
    (hRight : 1 ≤ m → ∀ η : ℝ, 0 < η →
      ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
        ∀ s : ℝ,
          |(p (s + ε) m - p s m) / ε -
            (-rate * p s m + rate * p s (m - 1))| < η)
    (hCurrentContinuous : ContinuousAt (fun s => p s m) t)
    (hPreviousContinuous : ContinuousAt (fun s => p s (m - 1)) t) :
    HasDerivAt (fun s => p s m)
      (-rate * p t m + rate * p t (m - 1)) t := by
  have hDrift : ContinuousAt (fun s => -rate * p s m + rate * p s (m - 1)) t := by
    have hConstCurrent : ContinuousAt (fun _ : ℝ => (-rate : ℝ)) t := continuousAt_const
    have hConstPrevious : ContinuousAt (fun _ : ℝ => (rate : ℝ)) t := continuousAt_const
    have hCurrent : ContinuousAt (fun s : ℝ => (-rate) * p s m) t :=
      hConstCurrent.mul hCurrentContinuous
    have hPrevious : ContinuousAt (fun s : ℝ => rate * p s (m - 1)) t :=
      hConstPrevious.mul hPreviousContinuous
    exact hCurrent.add hPrevious
  have hmOne : 1 ≤ m := by omega
  exact pps_hasDerivAt_from_uniform_right_quotient
    (fun s => p s m) (fun s => -rate * p s m + rate * p s (m - 1))
    t ht (hRight hmOne) hDrift

/-- The separate `m=0` equation in the source, with its own right-quotient
interface and continuity premise. -/
theorem pps_zero_count_hasDerivAt
    (rate : ℝ) (p : ℝ → ℕ → ℝ) (t : ℝ) (ht : 0 < t)
    (hRightZero : ∀ η : ℝ, 0 < η →
      ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
        ∀ s : ℝ,
          |(p (s + ε) 0 - p s 0) / ε - (-rate * p s 0)| < η)
    (hZeroContinuous : ContinuousAt (fun s => p s 0) t) :
    HasDerivAt (fun s => p s 0) (-rate * p t 0) t := by
  exact pps_hasDerivAt_from_uniform_right_quotient
    (fun s => p s 0) (fun s => -rate * p s 0) t ht hRightZero
    (hZeroContinuous.const_mul (-rate))

end ProSto.Poisson
