import ProSto.Brownian.MBSLLNDyadicTimeCover
import ProSto.Brownian.MBSLLNDyadicSupSequenceConvergence

/-!
# From dyadic block bounds to the continuous-time path limit

Source: the conclusion of the MBSLLN proof, `ch-brownien.tex:896–901`.
The dyadic cover is proved in `MBSLLNDyadicTimeCover`; the Borel–Cantelli
modules give `S_n → 0` almost surely. This module assembles those facts with
the explicit pathwise block-control interface `|B_t/t| ≤ S_n`. It does not
construct the measurable continuous supremum `S_n` or derive that control from
continuity; those are still the remaining analytic interfaces.
-/

open MeasureTheory Filter
open scoped ENNReal Topology NNReal

namespace ProSto.Brownian

/-- If a path ratio is controlled on each dyadic interval by a nonnegative
sequence tending to zero, then the path ratio tends to zero in continuous
time. -/
theorem tendsto_ratio_of_dyadic_block_control
    (B : ℝ≥0 → ℝ) (S : ℕ → ℝ)
    (hS_nonneg : ∀ n, 0 ≤ S n)
    (hS_tendsto : Tendsto S atTop (𝓝 0))
    (hBlock : ∀ n t, (2 : ℝ≥0) ^ n ≤ t → t ≤ (2 : ℝ≥0) ^ (n + 1) →
      |B t / (t : ℝ)| ≤ S n) :
    Tendsto (fun t : ℝ≥0 => B t / (t : ℝ)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hS_tendsto ε hε
  refine ⟨(2 : ℝ≥0) ^ (N + 1), ?_⟩
  intro t ht
  have ht_ge_one : 1 ≤ t := by
    have hone : (1 : ℝ≥0) ≤ (2 : ℝ≥0) ^ (N + 1) :=
      one_le_pow₀ (by norm_num : (1 : ℝ≥0) ≤ 2)
    exact hone.trans ht
  obtain ⟨n, hlo, hhi⟩ := exists_dyadic_interval_cover t ht_ge_one
  have hn : N ≤ n := by
    by_contra hNn
    have hn' : n + 1 ≤ N := by omega
    have hpow_le : (2 : ℝ≥0) ^ (n + 1) ≤ (2 : ℝ≥0) ^ N :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ≥0) ≤ 2) hn'
    have hpow_lt : (2 : ℝ≥0) ^ N < (2 : ℝ≥0) ^ (N + 1) := by
      rw [pow_succ]
      have hpos : 0 < (2 : ℝ≥0) ^ N := pow_pos (by norm_num) _
      calc
        (2 : ℝ≥0) ^ N = (2 : ℝ≥0) ^ N * 1 := by simp
        _ < (2 : ℝ≥0) ^ N * 2 := mul_lt_mul_of_pos_left (by norm_num) hpos
    exact (not_lt_of_ge ht) (lt_of_le_of_lt (hhi.trans hpow_le) hpow_lt)
  have hS_lt : S n < ε := by
    simpa [Real.dist_eq, abs_of_nonneg (hS_nonneg n)] using hN n hn
  have hRatio : |B t / (t : ℝ)| < ε :=
    (hBlock n t hlo hhi).trans_lt hS_lt
  simpa only [Real.dist_eq, sub_zero] using hRatio

/-- Source-facing almost-sure conclusion from the dyadic Borel–Cantelli block
sequence and its pathwise control on each interval. -/
theorem ae_tendsto_ratio_of_dyadic_block_moments
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (B : ℝ≥0 → Ω → ℝ) (S : ℕ → Ω → ℝ)
    (hS_meas : ∀ n, Measurable (S n))
    (hS_nonneg : ∀ n ω, 0 ≤ S n ω)
    (hMoment : ∀ n, ∫⁻ ω, ENNReal.ofReal ((S n ω) ^ 2) ∂μ ≤
      ENNReal.ofReal (8 / (2 : ℝ) ^ n))
    (hBlock : ∀ ω n t, (2 : ℝ≥0) ^ n ≤ t → t ≤ (2 : ℝ≥0) ^ (n + 1) →
      |B t ω / (t : ℝ)| ≤ S n ω) :
    ∀ᵐ ω ∂μ, Tendsto (fun t : ℝ≥0 => B t ω / (t : ℝ)) atTop (𝓝 0) := by
  have hS_limit := ae_tendsto_dyadicBlockSup_zero S hS_meas hS_nonneg hMoment
  filter_upwards [hS_limit] with ω hω
  exact tendsto_ratio_of_dyadic_block_control (fun t => B t ω) (fun n => S n ω)
    (fun n => hS_nonneg n ω) hω (fun n t hlo hhi => hBlock ω n t hlo hhi)

end ProSto.Brownian
