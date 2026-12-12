import ProSto.Martingales.L2MartingaleBoundedMomentsBridge
import ProSto.Martingales.L2MartingaleDoobMaxReindex

/-!
# Control of the shifted tail moments by the remaining increment energy

Source: `ch-martingales.tex`, theorem `martborL2`, lines 1633–1648. The
orthogonality identity gives every finite tail variance as a partial sum of
increment energies. This module bounds the supremum of those variances by the
remaining sum of the convergent energy series, in the source's `j ≥ n`
indexing.
-/

open Filter MeasureTheory
open scoped BigOperators MeasureTheory ProbabilityTheory Topology ENNReal

namespace ProSto.Martingales

/-- Norm of a difference of two `L²` classes, expressed by the second moment
of the pointwise difference. -/
theorem martingaleL2Class_sub_norm_sq_eq_integral_sq
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    (M : ℕ → Ω → ℝ) (hL2 : ∀ n, MemLp (M n) 2 μ) (i j : ℕ) :
    ‖martingaleL2Class M hL2 i - martingaleL2Class M hL2 j‖ ^ 2 =
      ∫ ω, (M i ω - M j ω) ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [martingaleL2Class, L2.inner_def, RCLike.inner_apply, conj_trivial]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (martingaleL2Class M hL2 i)
      (martingaleL2Class M hL2 j), (hL2 i).coeFn_toLp, (hL2 j).coeFn_toLp]
    with ω hsub hi hj
  simp only [martingaleL2Class] at hsub hi hj
  simp only [Pi.sub_apply] at hsub
  rw [hsub, hi, hj]
  ring

/-- The supremum of all tail variances is bounded by the remaining energy of a
summable series. The energy index `k` represents the source increment
`ΔM_{k+1}`. -/
theorem martingaleTailMomentSup_le_remainingEnergy
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ)
    (hM : Martingale M ℱ μ) (hL2 : ∀ k, MemLp (M k) 2 μ)
    (hEnergy : Summable (martingaleIncrementEnergy
      (martingaleL2Class M hL2)))
    (n : ℕ) :
    martingaleTailMomentSup (μ := μ) M n ≤
      ENNReal.ofReal (∑' k, martingaleIncrementEnergy
        (martingaleL2Class M hL2) (k + n)) := by
  let e : ℕ → ℝ := martingaleIncrementEnergy (martingaleL2Class M hL2)
  have heNonneg (k : ℕ) : 0 ≤ e k := by
    simp only [e, martingaleIncrementEnergy]
    exact real_inner_self_nonneg
  have hTailVariance (a m : ℕ) :
      ∫ ω, (M (a + m) ω - M a ω) ^ 2 ∂μ =
        ∑ k ∈ Finset.Ico a (a + m), e k := by
    have hHilbert := martingaleL2_tailVariance ℱ M hM hL2 a m
    have hMoment := martingaleL2Class_sub_norm_sq_eq_integral_sq
      M hL2 (a + m) a
    rw [← real_inner_self_eq_norm_sq] at hMoment
    calc
      ∫ ω, (M (a + m) ω - M a ω) ^ 2 ∂μ =
          @inner ℝ (Lp ℝ 2 μ) _
            (martingaleL2Class M hL2 (a + m) - martingaleL2Class M hL2 a)
            (martingaleL2Class M hL2 (a + m) - martingaleL2Class M hL2 a) := hMoment.symm
      _ = ∑ k ∈ Finset.Ico a (a + m), e k := hHilbert
  have hShiftSummable : Summable (fun k => e (k + n)) := by
    simpa [e, Nat.add_comm] using (summable_nat_add_iff n).2 hEnergy
  have hfinite_le (m : ℕ) :
      (∑ k ∈ Finset.Ico n (n + m), e k) ≤ ∑' k, e (k + n) := by
    have hindex :
        (∑ k ∈ Finset.Ico n (n + m), e k) =
          ∑ k ∈ Finset.range m, e (n + k) := by
      rw [Finset.sum_Ico_eq_sum_range]
      simp
    rw [hindex]
    simpa [Nat.add_comm] using
      (hShiftSummable.sum_le_tsum (Finset.range m) (by
        intro k hk
        exact heNonneg (k + n)))
  unfold martingaleTailMomentSup
  apply iSup_le
  intro j
  by_cases hj : n ≤ j
  · rw [ite_eq_left hj]
    let m := j - n
    have hgap : n + m = j := by simp [m, Nat.add_sub_of_le hj]
    have hVar := hTailVariance n m
    rw [hgap] at hVar
    have hbound :
        ∫ ω, (M j ω - M n ω) ^ 2 ∂μ ≤ ∑' k, e (k + n) := by
      rw [hVar]
      rw [← hgap]
      exact hfinite_le m
    have hAbsEq :
        ∫ ω, |M j ω - M n ω| ^ (2 : ℝ) ∂μ =
          ∫ ω, (M j ω - M n ω) ^ 2 ∂μ := by
      apply integral_congr_ae
      filter_upwards with ω
      simp
    rw [hAbsEq]
    exact ENNReal.ofReal_le_ofReal hbound
  · rw [ite_eq_right hj]
    exact bot_le

/-- The Fatou oscillation used by the source tends to zero under the original
uniform second-moment hypothesis. This assembles the source's algebraic
comparison `Xₙ² ≤ 4Yₙ²`, the shifted Doob estimate, and the summable energy
tail. -/
theorem martingaleTailOscillation_lintegral_le_energyTail
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ)
    (hM : Martingale M ℱ μ) (hL2 : ∀ k, MemLp (M k) 2 μ)
    (C : ℝ) (hMoment : ∀ k, ∫ ω, M k ω ^ 2 ∂μ ≤ C)
    (n : ℕ) :
    ∫⁻ ω, martingaleTailOscillationSq M n ω ∂μ ≤
      16 * ENNReal.ofReal (∑' k, martingaleIncrementEnergy
        (martingaleL2Class M hL2) (k + n)) := by
  have hClassMoment := martingaleL2Class_uniform_norm_sq_of_uniform_second_moment
    M hL2 C hMoment
  have hVariance := martingaleL2_tailVariance ℱ M hM hL2
  have hEnergy := summable_martingaleIncrementEnergy_of_uniform_secondMoment
    (martingaleL2Class M hL2) C hClassMoment hVariance
  have hMaxDoob := martingaleTailRawMaxSq_lintegral_le_four_tailMomentSup
    ℱ M hM hL2 n
  have hTailEnergy := martingaleTailMomentSup_le_remainingEnergy
    ℱ M hM hL2 hEnergy n
  have hMeas : ∀ k, Measurable (M k) := by
    intro k
    exact (hM.stronglyMeasurable k).mono (ℱ.le k) |>.measurable
  have hOscMax := lintegral_martingaleTailOscillationSq_le μ M hMeas n
  have hMaxEq :
      ∫⁻ ω, martingaleTailMaxSq M n ω ∂μ =
        ∫⁻ ω, shiftedTailRawMaxSq M n ω ∂μ := by
    apply lintegral_congr_ae
    filter_upwards with ω
    exact martingaleTailMaxSq_eq_shiftedRaw M n ω
  calc
    ∫⁻ ω, martingaleTailOscillationSq M n ω ∂μ ≤
        4 * ∫⁻ ω, martingaleTailMaxSq M n ω ∂μ := hOscMax
    _ = 4 * ∫⁻ ω, shiftedTailRawMaxSq M n ω ∂μ := by rw [hMaxEq]
    _ ≤ 4 * (4 * martingaleTailMomentSup (μ := μ) M n) := by
      gcongr
    _ = 16 * martingaleTailMomentSup (μ := μ) M n := by ring
    _ ≤ 16 * ENNReal.ofReal
        (∑' k, martingaleIncrementEnergy (martingaleL2Class M hL2) (k + n)) := by
      gcongr

/-- Under the source's uniform second-moment bound, the squared tail
oscillation integrals tend to zero, supplying the exact hypothesis for the
Fatou-to-a.s.-Cauchy lemma. -/
theorem martingaleTailOscillation_lintegral_tendsto_zero
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ)
    (hM : Martingale M ℱ μ) (hL2 : ∀ k, MemLp (M k) 2 μ)
    (C : ℝ) (hMoment : ∀ k, ∫ ω, M k ω ^ 2 ∂μ ≤ C) :
    Tendsto (fun n => ∫⁻ ω, martingaleTailOscillationSq M n ω ∂μ)
      atTop (𝓝 0) := by
  let e : ℕ → ℝ := martingaleIncrementEnergy (martingaleL2Class M hL2)
  have hClassMoment := martingaleL2Class_uniform_norm_sq_of_uniform_second_moment
    M hL2 C hMoment
  have hVariance := martingaleL2_tailVariance ℱ M hM hL2
  have hEnergy := summable_martingaleIncrementEnergy_of_uniform_secondMoment
    (martingaleL2Class M hL2) C hClassMoment hVariance
  have hTail : Tendsto (fun n => ∑' k, e (k + n)) atTop (𝓝 0) := by
    simpa [e, Nat.add_comm] using tendsto_sum_nat_add e
  have hRealUpper : Tendsto (fun n => 16 * ∑' k, e (k + n))
      atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul hTail)
  have hENNUpper : Tendsto
      (fun n => ENNReal.ofReal (16 * ∑' k, e (k + n))) atTop (𝓝 0) := by
    have hcomp := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hRealUpper
    have hEq : (ENNReal.ofReal ∘ (fun n => 16 * ∑' k, e (k + n))) =
        fun n => ENNReal.ofReal (16 * ∑' k, e (k + n)) := by
      funext n
      rfl
    rw [← hEq]
    simpa using hcomp
  have hUpper : Tendsto (fun n => 16 * ENNReal.ofReal (∑' k, e (k + n)))
      atTop (𝓝 0) := by
    convert hENNUpper using 1
    ext n
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 16)]
    norm_num
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds hUpper
  · intro n
    exact bot_le
  · intro n
    exact martingaleTailOscillation_lintegral_le_energyTail
      ℱ M hM hL2 C hMoment n

end ProSto.Martingales
