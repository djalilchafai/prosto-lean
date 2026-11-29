import ProSto.Poisson.PpsCharacterizationRightDifferenceQuotient
import ProSto.Poisson.PpsCharacterizationLeftDifferenceQuotient

/-!
# Continuity of the Poisson marginals from the uniform quotient

Source: `ch-poisson.tex:910–914`. The source applies the right quotient at
`t-ε` and then uses continuity of the marginals without a separate proof.
Here a uniform right quotient and a bounded drift imply continuity directly:
for sufficiently small positive increments the quotient is bounded, uniformly
in its base point, so the marginal is locally Lipschitz. The probability bounds
and the explicit drift formulas supply the bound in the source application.
-/

open Filter
open scoped Topology

namespace ProSto.Poisson

/-- A uniform right-difference quotient with bounded drift gives continuity.
The same small-increment estimate controls both sides of the point: on the
left, use the point being approached as the base of the right quotient. -/
theorem pps_continuousAt_of_uniform_right_quotient
    (p drift : ℝ → ℝ) (t : ℝ) (ht : 0 < t) (C : ℝ) (hC : 0 ≤ C)
    (hDriftBound : ∀ s, 0 ≤ s → |drift s| ≤ C)
    (hRight : ∀ η : ℝ, 0 < η →
      ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
        ∀ s : ℝ, 0 ≤ s → |(p (s + ε) - p s) / ε - drift s| < η) :
    ContinuousAt p t := by
  apply Metric.continuousAt_iff'.mpr
  intro η hη
  let ρ : ℝ := min (η / (C + 1)) (t / 2)
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hRightOne := hRight 1 (by norm_num)
  have hRightNear : ∀ᶠ ε : ℝ in 𝓝 (0 : ℝ),
      0 < ε → ∀ s : ℝ, 0 ≤ s →
        |(p (s + ε) - p s) / ε - drift s| < 1 :=
    eventually_nhdsWithin_iff.mp hRightOne
  have hDist : Tendsto (fun y : ℝ => |y - t|) (𝓝 t) (𝓝 (0 : ℝ)) := by
    have hSub : Tendsto (fun y : ℝ => y - t) (𝓝 t) (𝓝 (0 : ℝ)) := by
      simpa using (tendsto_id : Tendsto id (𝓝 t) (𝓝 t)).sub_const t
    simpa [Function.comp_def] using (continuous_abs.continuousAt.tendsto.comp hSub)
  have hNearQuot : ∀ᶠ y : ℝ in 𝓝 t,
      0 < |y - t| → ∀ s : ℝ, 0 ≤ s →
        |(p (s + |y - t|) - p s) / |y - t| - drift s| < 1 :=
    hDist.eventually hRightNear
  filter_upwards [hNearQuot, Metric.ball_mem_nhds t hρ] with y hQuot hy
  have hydist : |y - t| < ρ := by
    simpa [Real.dist_eq, abs_sub_comm] using hy
  have hypos : 0 < y := by
    have hybound : |y - t| < t / 2 := hydist.trans_le (min_le_right _ _)
    have hyinterval := (abs_lt.mp hybound).1
    linarith
  by_cases hyt : y = t
  · simpa [hyt] using hη
  · have hdpos : 0 < |y - t| := abs_pos.mpr (sub_ne_zero.mpr hyt)
    have hq := hQuot hdpos
    have hSlopeBound (s : ℝ) (hs : 0 ≤ s) :
        |(p (s + |y - t|) - p s) / (|y - t|)| ≤ C + 1 := by
      have htriangle :
          |(p (s + |y - t|) - p s) / (|y - t|)| ≤
            |(p (s + |y - t|) - p s) / |y - t| - drift s| + |drift s| := by
        let q := (p (s + |y - t|) - p s) / |y - t|
        have hdecomp : q = (q - drift s) + drift s := by dsimp [q]; ring
        calc
          |q| = |(q - drift s) + drift s| := congrArg abs hdecomp
          _ ≤ _ := abs_add_le _ _
      exact htriangle.trans_lt (by linarith [hq s hs, hDriftBound s hs]) |>.le
    have hMarginalBound :
        |p y - p t| ≤ |y - t| * (C + 1) := by
      rcases lt_or_gt_of_ne hyt with hleft | hright
      · have hEq : |y - t| = t - y := by
          rw [abs_of_neg (sub_neg.mpr hleft)]
          ring
        have hSlope := hSlopeBound y hypos.le
        have hArg : y + |y - t| = t := by rw [hEq]; ring
        have hSlope' : |(p t - p y) / (|y - t|)| ≤ C + 1 := by
          simpa [hArg] using hSlope
        have hMul := mul_le_mul_of_nonneg_right hSlope' hdpos.le
        rw [abs_div] at hMul
        rw [abs_of_pos hdpos, div_mul_cancel₀ _ (ne_of_gt hdpos)] at hMul
        simpa [abs_sub_comm, mul_comm] using hMul
      · have hEq : |y - t| = y - t := abs_of_pos (sub_pos.mpr hright)
        have hSlope := hSlopeBound t ht.le
        have hArg : t + |y - t| = y := by rw [hEq]; ring
        have hSlope' : |(p y - p t) / (|y - t|)| ≤ C + 1 := by
          simpa [hArg] using hSlope
        have hMul := mul_le_mul_of_nonneg_right hSlope' hdpos.le
        rw [abs_div] at hMul
        rw [abs_of_pos hdpos, div_mul_cancel₀ _ (ne_of_gt hdpos)] at hMul
        simpa [abs_sub_comm, mul_comm] using hMul
    have hStrict : |p y - p t| < η := by
      calc
        |p y - p t| ≤ |y - t| * (C + 1) := hMarginalBound
        _ < ρ * (C + 1) := mul_lt_mul_of_pos_right hydist (by linarith)
        _ ≤ η := by
          have hρsmall : ρ ≤ η / (C + 1) := min_le_left _ _
          calc
            ρ * (C + 1) ≤ (η / (C + 1)) * (C + 1) :=
              mul_le_mul_of_nonneg_right hρsmall (by linarith)
            _ = η := by field_simp [ne_of_gt (by linarith : C + 1 > 0)]
    simpa [Real.dist_eq] using hStrict

/-- The source right-quotient estimates and probability bounds imply
continuity of each marginal. The zero-count drift is handled separately. -/
theorem pps_marginal_continuousAt
    (rate : ℝ) (k : ℕ) (p : ℝ → ℕ → ℝ) (t : ℝ) (ht : 0 < t)
    (hProbability : ∀ s, 0 ≤ s → ∀ j, 0 ≤ p s j ∧ p s j ≤ 1)
    (hRightZero : ∀ η : ℝ, 0 < η →
      ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
        ∀ s : ℝ, 0 ≤ s →
          |(p (s + ε) 0 - p s 0) / ε - (-rate * p s 0)| < η)
    (hRightPositive : ∀ j : ℕ, 0 < j → ∀ η : ℝ, 0 < η →
      ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
        ∀ s : ℝ, 0 ≤ s →
          |(p (s + ε) j - p s j) / ε -
            (-rate * p s j + rate * p s (j - 1))| < η) :
    ContinuousAt (fun s => p s k) t := by
  cases k with
  | zero =>
      apply pps_continuousAt_of_uniform_right_quotient
        (fun s => p s 0) (fun s => -rate * p s 0) t ht |rate| (abs_nonneg _)
      · intro s hs
        calc
          |-rate * p s 0| = |rate| * |p s 0| := by rw [abs_mul, abs_neg]
          _ ≤ |rate| := by
            rw [abs_of_nonneg (hProbability s hs 0).1]
            exact mul_le_of_le_one_right (abs_nonneg _) (hProbability s hs 0).2
      · exact hRightZero
  | succ j =>
      apply pps_continuousAt_of_uniform_right_quotient
        (fun s => p s (j + 1))
        (fun s => -rate * p s (j + 1) + rate * p s j) t
        ht (2 * |rate|) (by positivity)
      · intro s hs
        calc
          |-rate * p s (j + 1) + rate * p s j|
              ≤ |-rate * p s (j + 1)| + |rate * p s j| := abs_add_le _ _
          _ = |rate| * |p s (j + 1)| + |rate| * |p s j| := by
                rw [abs_mul, abs_mul, abs_neg]
          _ ≤ |rate| * 1 + |rate| * 1 := by
                apply add_le_add
                · exact mul_le_mul_of_nonneg_left
                    (by rw [abs_of_nonneg (hProbability s hs (j + 1)).1]; exact (hProbability s hs (j + 1)).2)
                    (abs_nonneg rate)
                · exact mul_le_mul_of_nonneg_left
                    (by rw [abs_of_nonneg (hProbability s hs j).1]; exact (hProbability s hs j).2)
                    (abs_nonneg rate)
          _ = |rate| + |rate| := by ring
          _ = 2 * |rate| := by ring
      · exact hRightPositive (j + 1) (by omega)

/-- The right slope limit using quotient estimates only at nonnegative base
times. -/
theorem pps_right_slope_tendsto_nonneg
    (p drift : ℝ → ℝ) (t : ℝ) (ht : 0 < t)
    (hRight : ∀ η : ℝ, 0 < η →
      ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
        ∀ s : ℝ, 0 ≤ s → |(p (s + ε) - p s) / ε - drift s| < η) :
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
  have hy' := hy t ht.le
  have hsum : t + (y - t) = y := by ring
  have hden : y - t ≠ 0 := ne_of_gt (sub_pos.mpr hymem)
  have hSlope : slope p t y = (p (t + (y - t)) - p t) / (y - t) := by
    dsimp [slope]
    rw [hsum]
    field_simp [hden]
  rw [hSlope]
  simpa [hsum, Real.dist_eq] using hy'

/-- The left slope limit requires quotient estimates only at nonnegative
base times; positivity of the limiting time ensures nearby left bases remain
in the source domain. -/
theorem pps_left_slope_tendsto_nonneg
    (p drift : ℝ → ℝ) (t : ℝ) (ht : 0 < t)
    (hRight : ∀ η : ℝ, 0 < η →
      ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
        ∀ s : ℝ, 0 ≤ s → |(p (s + ε) - p s) / ε - drift s| < η)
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
  have hPositiveBase : ∀ᶠ y : ℝ in 𝓝[<] t, 0 ≤ y := by
    have hPos : ∀ᶠ y : ℝ in 𝓝[<] t, y ∈ Set.Ioi (0 : ℝ) :=
      (eventually_mem_set.mpr (Ioi_mem_nhds ht)).filter_mono nhdsWithin_le_nhds
    filter_upwards [hPos] with y hy
    exact hy.le
  filter_upwards [hRightMapped, hDriftNear, hPositiveBase,
      self_mem_nhdsWithin] with y hRightY hDriftY hBase hyMem
  change y < t at hyMem
  have hApprox := hRightY y hBase
  have hShift : y + (t - y) = t := by ring
  have hLeftApprox : |(p t - p y) / (t - y) - drift y| < η / 2 := by
    simpa [hShift] using hApprox
  have hDen : t - y ≠ 0 := ne_of_gt (sub_pos.mpr hyMem)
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

/-- Source-domain quotient estimates, plus probability bounds, now give the
two-sided derivative on positive times. -/
theorem pps_hasDerivAt_from_nonneg_right_quotient
    (p drift : ℝ → ℝ) (t : ℝ) (ht : 0 < t)
    (hRight : ∀ η : ℝ, 0 < η →
      ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
        ∀ s : ℝ, 0 ≤ s → |(p (s + ε) - p s) / ε - drift s| < η)
    (hDriftContinuous : ContinuousAt drift t) :
    HasDerivAt p (drift t) t := by
  apply (hasDerivAt_iff_tendsto_slope_left_right).2
  exact ⟨pps_left_slope_tendsto_nonneg p drift t ht hRight hDriftContinuous,
    pps_right_slope_tendsto_nonneg p drift t ht hRight⟩

/-- Reinsert the continuity just derived into the source derivative step for
`m≥1`. -/
theorem pps_positive_count_hasDerivAt_from_probability
    (rate : ℝ) (m : ℕ) (hm : 0 < m) (p : ℝ → ℕ → ℝ) (t : ℝ) (ht : 0 < t)
    (hProbability : ∀ s, 0 ≤ s → ∀ j, 0 ≤ p s j ∧ p s j ≤ 1)
    (hRightZero : ∀ η : ℝ, 0 < η →
      ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
        ∀ s : ℝ, 0 ≤ s →
          |(p (s + ε) 0 - p s 0) / ε - (-rate * p s 0)| < η)
    (hRightPositive : ∀ j : ℕ, 0 < j → ∀ η : ℝ, 0 < η →
      ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
        ∀ s : ℝ, 0 ≤ s →
          |(p (s + ε) j - p s j) / ε -
            (-rate * p s j + rate * p s (j - 1))| < η) :
    HasDerivAt (fun s => p s m)
      (-rate * p t m + rate * p t (m - 1)) t := by
  have hmOne : 1 ≤ m := by omega
  have hCurrent := pps_marginal_continuousAt rate m p t ht
    hProbability hRightZero hRightPositive
  have hPrevious := pps_marginal_continuousAt rate (m - 1) p t ht
    hProbability hRightZero hRightPositive
  have hDrift : ContinuousAt
      (fun s => -rate * p s m + rate * p s (m - 1)) t := by
    have hC₁ : ContinuousAt (fun s : ℝ => (-rate) * p s m) t :=
      continuousAt_const.mul hCurrent
    have hC₂ : ContinuousAt (fun s : ℝ => rate * p s (m - 1)) t :=
      continuousAt_const.mul hPrevious
    exact hC₁.add hC₂
  exact pps_hasDerivAt_from_nonneg_right_quotient
    (fun s => p s m) (fun s => -rate * p s m + rate * p s (m - 1)) t ht
    (fun η hη => hRightPositive m hm η hη) hDrift

/-- The same continuity argument closes the separate zero-count derivative. -/
theorem pps_zero_count_hasDerivAt_from_probability
    (rate : ℝ) (p : ℝ → ℕ → ℝ) (t : ℝ) (ht : 0 < t)
    (hProbability : ∀ s, 0 ≤ s → ∀ j, 0 ≤ p s j ∧ p s j ≤ 1)
    (hRightZero : ∀ η : ℝ, 0 < η →
      ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
        ∀ s : ℝ, 0 ≤ s →
          |(p (s + ε) 0 - p s 0) / ε - (-rate * p s 0)| < η)
    (hRightPositive : ∀ j : ℕ, 0 < j → ∀ η : ℝ, 0 < η →
      ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
        ∀ s : ℝ, 0 ≤ s →
          |(p (s + ε) j - p s j) / ε -
            (-rate * p s j + rate * p s (j - 1))| < η) :
    HasDerivAt (fun s => p s 0) (-rate * p t 0) t := by
  have hCont := pps_marginal_continuousAt rate 0 p t ht
    hProbability hRightZero hRightPositive
  have hDrift : ContinuousAt (fun s => -rate * p s 0) t :=
    continuousAt_const.mul hCont
  exact pps_hasDerivAt_from_nonneg_right_quotient
    (fun s => p s 0) (fun s => -rate * p s 0) t ht hRightZero hDrift

end ProSto.Poisson
